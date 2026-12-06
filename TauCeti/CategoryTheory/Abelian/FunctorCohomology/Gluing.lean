/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Data.Finset.Lattice.Fold
public import TauCeti.Algebra.Homology.Ext.EquivFor

import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Mayer–Vietoris gluing for `Ext` classes over a distributive lattice

Let `𝒜` be an abelian category with `Ext` groups, `P` a distributive lattice with bottom (such as
`Subfunctor V` for a set-valued functor `V`), and `Q : P ⥤ 𝒜` a functor sending `⊥` to a zero
object and every binary intersection-union square `(A ⊓ B, A, B, A ⊔ B)` to a Mayer–Vietoris short
exact sequence `0 ⟶ Q(A ⊓ B) ⟶ Q(A) ⊞ Q(B) ⟶ Q(A ⊔ B) ⟶ 0`.

Given an `InfClosed` family `S : Set P` whose members satisfy `Extᵐ(Q(A), F) = 0` for all `m < d`,
and finitely many `W : Fin r → P` in `S`, compatible classes `x i : Ext^d(Q(W i), F)` glue uniquely
to a class on `Finset.univ.sup W`, and therefore across any `Ext`-equivalence
`α : Q(Finset.univ.sup W) ⟶ Z` (for instance, relative excision when `⨆ i, W i ⊔ U` is dense).

## Main results

* `CategoryTheory.Abelian.Ext.eq_zero_of_mayerVietoris_shortExact` and
  `CategoryTheory.Abelian.Ext.exists_glued_of_mayerVietoris_shortExact`: single Mayer–Vietoris
  uniqueness (in degrees `≤ d`) and gluing (in degree `d`) for a short exact `CommSq.shortComplex`.
* `CategoryTheory.Abelian.Ext.latticeCommSq`, `CategoryTheory.Abelian.Ext.precomp_map_homOfLE`,
  and `CategoryTheory.Abelian.Ext.eq_zero_of_precomp_map_homOfLE_eq_zero`: lattice commutative
  squares and functoriality/cancellation of `Q.map (homOfLE _)` precomposition on `Ext`.
* `CategoryTheory.Abelian.Ext.eq_zero_and_exists_glued_of_fin_sup`: simultaneous uniqueness in
  degrees `n ≤ d` and gluing in degree `d` over `Finset.univ.sup W`.
* `CategoryTheory.Abelian.Ext.existsUnique_glued_of_fin_sup` and
  `CategoryTheory.Abelian.Ext.existsUnique_glued_of_isExtEquivFor`: unique gluing over
  `Finset.univ.sup W` and across an `Ext`-equivalence `α : Q(Finset.univ.sup W) ⟶ Z`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/Cohomology/Etale/RelativeChains.lean` (`New.Variety.relFreeAb.mayerVietoris_step`,
`New.Variety.relFreeAb.eq_zero_and_exists_glued_of_iSup`,
`New.Variety.relFreeAb.exists_glued_class`).
-/

public section

open CategoryTheory Limits Abelian

universe t u v uP

namespace CategoryTheory.Abelian.Ext

section Step

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasExt.{t} 𝒜]

/-- Uniqueness in degrees `n ≤ d` for a Mayer–Vietoris short exact sequence: if `Ext^m(D, F)`
vanishes for all `m < d`, then a class in `Ext^n(E, F)` restricting to `0` on both `A` and `B` is
zero. -/
theorem eq_zero_of_mayerVietoris_shortExact {D A B E F : 𝒜} {i₁ : D ⟶ A} {i₂ : D ⟶ B}
    {j₁ : A ⟶ E} {j₂ : B ⟶ E} {sq : CommSq i₁ i₂ j₁ j₂} (hS : sq.shortComplex.ShortExact)
    {d : ℕ} (hvanish : ∀ m < d, Subsingleton (Ext.{t} D F m)) {n : ℕ} (hn : n ≤ d)
    {z : Ext.{t} E F n} (hz₁ : (Ext.mk₀ j₁).comp z (zero_add n) = 0)
    (hz₂ : (Ext.mk₀ j₂).comp z (zero_add n) = 0) : z = 0 := by
  have hgz : (Ext.mk₀ sq.shortComplex.g).comp z (zero_add n) = 0 := by
    apply Ext.biprod_ext
    · rw [← Ext.comp_assoc_of_first_deg_zero, Ext.mk₀_comp_mk₀, CommSq.shortComplex_g,
        biprod.inl_desc, hz₁, Ext.comp_zero]
    · rw [← Ext.comp_assoc_of_first_deg_zero, Ext.mk₀_comp_mk₀, CommSq.shortComplex_g,
        biprod.inr_desc, hz₂, Ext.comp_zero]
  cases n with
  | zero =>
    obtain ⟨φ, rfl⟩ := Ext.homEquiv₀.symm.surjective z
    have hφ : sq.shortComplex.g ≫ φ = 0 := Ext.homEquiv₀.symm.injective (by simpa using hgz)
    have := hS.epi_g
    have hφ0 : φ = 0 := (cancel_epi sq.shortComplex.g).mp (by simpa using hφ)
    simp [hφ0]
  | succ m =>
    obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₃ hS F z hgz (add_comm 1 m)
    rw [Subsingleton.elim (α := Ext.{t} D F m) (h := hvanish m hn) w 0, Ext.comp_zero] at hw
    exact hw.symm

/-- Gluing in degree `d` for a Mayer–Vietoris short exact sequence: compatible classes on `A` and
`B` lift to a class on `E`. -/
theorem exists_glued_of_mayerVietoris_shortExact {D A B E F : 𝒜} {i₁ : D ⟶ A} {i₂ : D ⟶ B}
    {j₁ : A ⟶ E} {j₂ : B ⟶ E} {sq : CommSq i₁ i₂ j₁ j₂} (hS : sq.shortComplex.ShortExact)
    {d : ℕ} (x₁ : Ext.{t} A F d) (x₂ : Ext.{t} B F d)
    (hcompat : (Ext.mk₀ i₁).comp x₁ (zero_add d) = (Ext.mk₀ i₂).comp x₂ (zero_add d)) :
    ∃ z : Ext.{t} E F d, (Ext.mk₀ j₁).comp z (zero_add d) = x₁ ∧
      (Ext.mk₀ j₂).comp z (zero_add d) = x₂ := by
  let x : Ext.{t} (A ⊞ B) F d :=
    (Ext.mk₀ biprod.fst).comp x₁ (zero_add d) + (Ext.mk₀ biprod.snd).comp x₂ (zero_add d)
  have hfx : (Ext.mk₀ sq.shortComplex.f).comp x (zero_add d) = 0 := by
    rw [Ext.comp_add, ← Ext.comp_assoc_of_first_deg_zero, ← Ext.comp_assoc_of_first_deg_zero,
      Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, CommSq.shortComplex_f, biprod.lift_fst, biprod.lift_snd,
      Ext.mk₀_neg, Ext.neg_comp, hcompat, add_neg_cancel]
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₂ hS F x hfx
  refine ⟨z, ?_, ?_⟩
  · have h1 := congrArg (fun u ↦ (Ext.mk₀ biprod.inl).comp u (zero_add d)) hz
    simpa [x, Ext.comp_add, ← Ext.comp_assoc_of_first_deg_zero, Ext.mk₀_comp_mk₀,
      CommSq.shortComplex_g, biprod.inl_desc, biprod.inl_fst, biprod.inl_snd] using h1
  · have h2 := congrArg (fun u ↦ (Ext.mk₀ biprod.inr).comp u (zero_add d)) hz
    simpa [x, Ext.comp_add, ← Ext.comp_assoc_of_first_deg_zero, Ext.mk₀_comp_mk₀,
      CommSq.shortComplex_g, biprod.inr_desc, biprod.inr_fst, biprod.inr_snd] using h2

end Step

section Lattice

variable {P : Type uP} [DistribLattice P] {𝒜 : Type u} [Category.{v} 𝒜] (Q : P ⥤ 𝒜)

/-- The commutative square `Q(A ⊓ B) → Q(A), Q(B) → Q(A ⊔ B)` induced by a functor `Q : P ⥤ 𝒜`. -/
theorem latticeCommSq (A B : P) :
    CommSq (Q.map (homOfLE (inf_le_left : A ⊓ B ≤ A)))
      (Q.map (homOfLE (inf_le_right : A ⊓ B ≤ B)))
      (Q.map (homOfLE (le_sup_left : A ≤ A ⊔ B)))
      (Q.map (homOfLE (le_sup_right : B ≤ A ⊔ B))) :=
  ⟨by rw [← Q.map_comp, ← Q.map_comp]; rfl⟩

variable [Abelian 𝒜] [HasExt.{t} 𝒜]

/-- Functoriality of precomposition with `Q.map (homOfLE _)` on `Ext`. -/
theorem precomp_map_homOfLE {A B C : P} (h₁ : A ≤ B) (h₂ : B ≤ C) {F : 𝒜} {n : ℕ}
    (z : Ext.{t} (Q.obj C) F n) :
    (Ext.mk₀ (Q.map (homOfLE h₁))).comp ((Ext.mk₀ (Q.map (homOfLE h₂))).comp z (zero_add n))
      (zero_add n) = (Ext.mk₀ (Q.map (homOfLE (h₁.trans h₂)))).comp z (zero_add n) := by
  rw [← Ext.comp_assoc_of_first_deg_zero, Ext.mk₀_comp_mk₀, ← Q.map_comp]; rfl

/-- If `A = B` in `P` and `z : Extⁿ(Q(B), F)` pulls back to `0` along `A ≤ B`, then `z = 0`. -/
theorem eq_zero_of_precomp_map_homOfLE_eq_zero {A B : P} (h : A = B) {F : 𝒜} {n : ℕ}
    {z : Ext.{t} (Q.obj B) F n}
    (hz : (Ext.mk₀ (Q.map (homOfLE h.le))).comp z (zero_add n) = 0) : z = 0 := by
  have h1 := congrArg (fun u ↦ (Ext.mk₀ (Q.map (homOfLE h.ge))).comp u (zero_add n)) hz
  have hid : homOfLE (h.ge.trans h.le) = 𝟙 B := rfl
  rw [precomp_map_homOfLE, hid, Q.map_id, Ext.mk₀_id_comp, Ext.comp_zero] at h1
  exact h1

variable [OrderBot P]

/-- Simultaneous uniqueness (in degrees `n ≤ d`) and gluing (in degree `d`) over `Finset.univ.sup W`
in a distributive lattice `P`. -/
theorem eq_zero_and_exists_glued_of_fin_sup (hbot : IsZero (Q.obj ⊥))
    (hmv : ∀ A B : P, (latticeCommSq Q A B).shortComplex.ShortExact)
    {F : 𝒜} {d : ℕ} (S : Set P) (hS : ∀ ⦃a b⦄, a ∈ S → b ∈ S → a ⊓ b ∈ S)
    (hvanish : ∀ A ∈ S, ∀ m < d, Subsingleton (Ext.{t} (Q.obj A) F m)) {r : ℕ}
    (W : Fin r → P) (hW : ∀ i, W i ∈ S) (x : ∀ i, Ext.{t} (Q.obj (W i)) F d)
    (hx : ∀ i j,
      (Ext.mk₀ (Q.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)))).comp (x i) (zero_add d) =
      (Ext.mk₀ (Q.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)))).comp (x j) (zero_add d)) :
    (∀ n ≤ d, ∀ {z : Ext.{t} (Q.obj (Finset.univ.sup W)) F n},
      (∀ i, (Ext.mk₀ (Q.map (homOfLE (Finset.le_sup (Finset.mem_univ i))))).comp z
        (zero_add n) = 0) → z = 0) ∧
    ∃ y : Ext.{t} (Q.obj (Finset.univ.sup W)) F d,
      ∀ i, (Ext.mk₀ (Q.map (homOfLE (Finset.le_sup (Finset.mem_univ i))))).comp y
        (zero_add d) = x i := by
  induction r with
  | zero =>
    have hsub : ∀ n, Subsingleton (Ext.{t} (Q.obj (Finset.univ.sup W)) F n) := fun n ↦ by
      simp only [Finset.univ_eq_empty, Finset.sup_empty]
      exact subsingleton_of_forall_eq 0 fun u ↦ by
        rw [← Ext.mk₀_id_comp u, hbot.eq_zero_of_src (𝟙 _), Ext.mk₀_zero, Ext.zero_comp]
    exact ⟨fun n _ z _ ↦ (hsub n).elim z 0, 0, fun i ↦ i.elim0⟩
  | succ r ih =>
    let W' : Fin r → P := fun i ↦ W i.succ
    let A : P := Finset.univ.sup W'
    have hAB : W 0 ⊔ A = Finset.univ.sup W := le_antisymm
      (sup_le (Finset.le_sup (Finset.mem_univ 0))
        (Finset.sup_le fun i _ ↦ Finset.le_sup (Finset.mem_univ i.succ)))
      (Finset.sup_le fun i _ ↦ Fin.cases le_sup_left
        (fun j ↦ (Finset.le_sup (f := W') (Finset.mem_univ j)).trans le_sup_right) i)
    have hD : W 0 ⊓ A = Finset.univ.sup (fun i : Fin r ↦ W 0 ⊓ W' i) :=
      Finset.apply_sup_eq_sup_comp (W 0 ⊓ ·) (fun a b ↦ inf_sup_left (W 0) a b) (inf_bot_eq _)
    have hW_inter : ∀ i : Fin r, W 0 ⊓ W' i ∈ S := fun i ↦ hS (hW 0) (hW i.succ)
    obtain ⟨inj_inter, -⟩ := ih (fun i ↦ W 0 ⊓ W' i) hW_inter (fun _ ↦ 0) (fun _ _ ↦ by simp)
    obtain ⟨inj_A, yA, hyA⟩ := ih W' (fun i ↦ hW i.succ) (fun i ↦ x i.succ)
      (fun i j ↦ hx i.succ j.succ)
    have hD_vanish : ∀ m < d, Subsingleton (Ext.{t} (Q.obj (W 0 ⊓ A)) F m) := fun m hm ↦ by
      rw [hD]; exact subsingleton_of_forall_eq 0 fun z ↦
        inj_inter m hm.le fun i ↦ (hvanish _ (hW_inter i) m hm).elim _ 0
    have hcompat :
        (Ext.mk₀ (Q.map (homOfLE (inf_le_left : W 0 ⊓ A ≤ W 0)))).comp (x 0) (zero_add d) =
        (Ext.mk₀ (Q.map (homOfLE (inf_le_right : W 0 ⊓ A ≤ A)))).comp yA (zero_add d) := by
      refine sub_eq_zero.mp (eq_zero_of_precomp_map_homOfLE_eq_zero Q hD.symm (inj_inter d le_rfl
        fun i ↦ ?_))
      rw [precomp_map_homOfLE, sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, precomp_map_homOfLE,
        precomp_map_homOfLE, ← precomp_map_homOfLE Q (inf_le_right : W 0 ⊓ W' i ≤ W' i)
          (Finset.le_sup (f := W') (Finset.mem_univ i)), hyA i, hx 0 i.succ, add_neg_cancel]
    obtain ⟨z₀, hz₀, hzA⟩ := exists_glued_of_mayerVietoris_shortExact (hmv (W 0) A) (x 0) yA hcompat
    refine ⟨fun n hn z hz ↦ eq_zero_of_precomp_map_homOfLE_eq_zero Q hAB
        (eq_zero_of_mayerVietoris_shortExact (hmv (W 0) A) hD_vanish hn
          (by rw [precomp_map_homOfLE]; exact hz 0)
          (inj_A n hn fun i ↦ by rw [precomp_map_homOfLE, precomp_map_homOfLE]; exact hz i.succ)),
      (Ext.mk₀ (Q.map (homOfLE hAB.ge))).comp z₀ (zero_add d),
      Fin.cases (by rw [precomp_map_homOfLE, hz₀]) fun j ↦ by
        rw [precomp_map_homOfLE, ← precomp_map_homOfLE Q
          (Finset.le_sup (f := W') (Finset.mem_univ j)) (le_sup_right : A ≤ W 0 ⊔ A),
          hzA, hyA j]⟩

/-- Unique gluing in degree `d` over `Finset.univ.sup W`. -/
theorem existsUnique_glued_of_fin_sup (hbot : IsZero (Q.obj ⊥))
    (hmv : ∀ A B : P, (latticeCommSq Q A B).shortComplex.ShortExact)
    {F : 𝒜} {d : ℕ} (S : Set P) (hS : ∀ ⦃a b⦄, a ∈ S → b ∈ S → a ⊓ b ∈ S)
    (hvanish : ∀ A ∈ S, ∀ m < d, Subsingleton (Ext.{t} (Q.obj A) F m)) {r : ℕ}
    (W : Fin r → P) (hW : ∀ i, W i ∈ S) (x : ∀ i, Ext.{t} (Q.obj (W i)) F d)
    (hx : ∀ i j,
      (Ext.mk₀ (Q.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)))).comp (x i) (zero_add d) =
      (Ext.mk₀ (Q.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)))).comp (x j) (zero_add d)) :
    ∃! y : Ext.{t} (Q.obj (Finset.univ.sup W)) F d,
      ∀ i, (Ext.mk₀ (Q.map (homOfLE (Finset.le_sup (Finset.mem_univ i))))).comp y
        (zero_add d) = x i := by
  obtain ⟨huniq, y, hy⟩ := eq_zero_and_exists_glued_of_fin_sup Q hbot hmv S hS hvanish W hW x hx
  refine ⟨y, hy, fun y' hy' ↦ sub_eq_zero.mp (huniq d le_rfl fun i ↦ ?_)⟩
  rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, hy' i, hy i, add_neg_cancel]

/-- Unique gluing in degree `d` transferred along an `Ext`-equivalence
`α : Q(Finset.univ.sup W) ⟶ Z` (for instance, relative excision when `⨆ i, W i ⊔ U` is dense). -/
theorem existsUnique_glued_of_isExtEquivFor (hbot : IsZero (Q.obj ⊥))
    (hmv : ∀ A B : P, (latticeCommSq Q A B).shortComplex.ShortExact)
    {F Z : 𝒜} {d : ℕ} (S : Set P) (hS : ∀ ⦃a b⦄, a ∈ S → b ∈ S → a ⊓ b ∈ S)
    (hvanish : ∀ A ∈ S, ∀ m < d, Subsingleton (Ext.{t} (Q.obj A) F m)) {r : ℕ}
    (W : Fin r → P) (hW : ∀ i, W i ∈ S) {α : Q.obj (Finset.univ.sup W) ⟶ Z}
    (hα : IsExtEquivFor.{t} F α) (x : ∀ i, Ext.{t} (Q.obj (W i)) F d)
    (hx : ∀ i j,
      (Ext.mk₀ (Q.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)))).comp (x i) (zero_add d) =
      (Ext.mk₀ (Q.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)))).comp (x j) (zero_add d)) :
    ∃! y : Ext.{t} Z F d,
      ∀ i, (Ext.mk₀ (Q.map (homOfLE (Finset.le_sup (Finset.mem_univ i))) ≫ α)).comp y
        (zero_add d) = x i := by
  obtain ⟨z, hz, hz_uniq⟩ := existsUnique_glued_of_fin_sup Q hbot hmv S hS hvanish W hW x hx
  obtain ⟨y, hy⟩ := (hα.bijective d).surjective z
  refine ⟨y, fun i ↦ ?_, fun y' hy' ↦ (hα.bijective d).injective ?_⟩
  · rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_first_deg_zero]
    exact (congrArg (fun u ↦ (Ext.mk₀ _).comp u (zero_add d)) hy).trans (hz i)
  · rw [hy]
    refine hz_uniq ((Ext.mk₀ α).precomp F (zero_add d) y') fun i ↦ ?_
    rw [Ext.precomp, Ext.bilinearComp_apply_apply, ← Ext.comp_assoc_of_first_deg_zero,
      Ext.mk₀_comp_mk₀]
    exact hy' i

end Lattice

end CategoryTheory.Abelian.Ext
