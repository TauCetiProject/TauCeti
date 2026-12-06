/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.SupClosed
public import TauCeti.Algebra.Homology.Ext.EquivFor
public import TauCeti.CategoryTheory.Preorder.CommSq

import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Mayer–Vietoris gluing for `Ext` classes over a distributive lattice

Let `𝒜` be an abelian category with `Ext` groups, `P` a distributive lattice with bottom (such as
`Subfunctor V` for a set-valued functor `V`), and `Q : P ⥤ 𝒜` a functor sending `⊥` to a zero
object and every binary intersection-union square `(A ⊓ B, A, B, A ⊔ B)` to a Mayer–Vietoris short
exact sequence `0 ⟶ Q(A ⊓ B) ⟶ Q(A) ⊞ Q(B) ⟶ Q(A ⊔ B) ⟶ 0`.

Given an `InfClosed` family `S : Set P` whose members satisfy `Extᵐ(Q(A), F) = 0` for all `m < d`,
and a finite cover `W : ι → P` indexed by `s : Finset ι` with `W i ∈ S` for all `i ∈ s`, compatible
classes `x i : Ext^d(Q(W i), F)` glue uniquely to a class on `s.sup W`, and therefore across any
`Ext`-equivalence `α : Q(s.sup W) ⟶ Z` (a morphism inducing bijections
`Extⁿ(Z, F) → Extⁿ(Q(s.sup W), F)` in every degree).

## Main results

* `CategoryTheory.Abelian.Ext.eq_zero_of_mayerVietoris_shortExact`,
  `CategoryTheory.Abelian.Ext.eq_of_mayerVietoris_shortExact`, and
  `CategoryTheory.Abelian.Ext.exists_glued_of_mayerVietoris_shortExact`: single Mayer–Vietoris
  uniqueness (in degrees `≤ d`) and gluing (in degree `d`) for a short exact `CommSq.shortComplex`.
* `CategoryTheory.Abelian.Ext.mk₀_map_homOfLE_comp_mk₀_map_homOfLE_comp` and
  `CategoryTheory.Abelian.Ext.eq_of_mk₀_map_homOfLE_comp_eq`: composition and equality reflection
  for `Ext` restrictions along `Q.map (homOfLE _)` on any preorder.
* `CategoryTheory.Abelian.Ext.eq_and_exists_glued_finset_sup`: simultaneous uniqueness in
  degrees `n ≤ d` and gluing in degree `d` over `s.sup W`.
* `CategoryTheory.Abelian.Ext.existsUnique_glued_finset_sup` and
  `CategoryTheory.Abelian.Ext.existsUnique_glued_of_isExtEquivFor`: unique gluing over `s.sup W`
  and across an `Ext`-equivalence `α : Q(s.sup W) ⟶ Z`.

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
    apply Ext.biprod_ext <;> simp [hz₁, hz₂]
  exact hS.precomp_mk₀_g_injective F (fun m hm w ↦ ⟨0, (hvanish m (by lia)).elim _ _⟩)
    (by simpa using hgz)

/-- Two-class uniqueness in degrees `n ≤ d` for a Mayer–Vietoris short exact sequence: if
`Ext^m(D, F)` vanishes for all `m < d`, then two classes in `Ext^n(E, F)` with equal restrictions
to `A` and `B` are equal. -/
theorem eq_of_mayerVietoris_shortExact {D A B E F : 𝒜} {i₁ : D ⟶ A} {i₂ : D ⟶ B}
    {j₁ : A ⟶ E} {j₂ : B ⟶ E} {sq : CommSq i₁ i₂ j₁ j₂} (hS : sq.shortComplex.ShortExact)
    {d : ℕ} (hvanish : ∀ m < d, Subsingleton (Ext.{t} D F m)) {n : ℕ} (hn : n ≤ d)
    {z z' : Ext.{t} E F n}
    (hz₁ : (Ext.mk₀ j₁).comp z (zero_add n) = (Ext.mk₀ j₁).comp z' (zero_add n))
    (hz₂ : (Ext.mk₀ j₂).comp z (zero_add n) = (Ext.mk₀ j₂).comp z' (zero_add n)) : z = z' :=
  sub_eq_zero.mp <| eq_zero_of_mayerVietoris_shortExact hS hvanish hn
    (by rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, hz₁, add_neg_cancel])
    (by rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, hz₂, add_neg_cancel])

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
    simp [x, Ext.comp_add, hcompat]
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₂ hS F x hfx
  refine ⟨z, ?_, ?_⟩
  · have h1 := congrArg (fun u ↦ (Ext.mk₀ biprod.inl).comp u (zero_add d)) hz
    simpa [x, Ext.comp_add, CommSq.shortComplex_g] using h1
  · have h2 := congrArg (fun u ↦ (Ext.mk₀ biprod.inr).comp u (zero_add d)) hz
    simpa [x, Ext.comp_add, CommSq.shortComplex_g] using h2

end Step

section Preorder

variable {P : Type uP} [Preorder P] {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
  [HasExt.{t} 𝒜] (Q : P ⥤ 𝒜)

/-- Composition of `Ext` restrictions along `Q.map (homOfLE _)` for a functor from a preorder. -/
theorem mk₀_map_homOfLE_comp_mk₀_map_homOfLE_comp {X Y Z : P} (h₁ : X ≤ Y) (h₂ : Y ≤ Z)
    {F : 𝒜} {n : ℕ} (z : Ext.{t} (Q.obj Z) F n) :
    (Ext.mk₀ (Q.map (homOfLE h₁))).comp ((Ext.mk₀ (Q.map (homOfLE h₂))).comp z (zero_add n))
      (zero_add n) = (Ext.mk₀ (Q.map (homOfLE (h₁.trans h₂)))).comp z (zero_add n) := by
  rw [Ext.mk₀_comp_mk₀_assoc, ← Q.map_comp, homOfLE_comp]

/-- If `X = Y` in a preorder, restriction along `Q.map (homOfLE h.ge)` is injective on `Ext`. -/
theorem eq_of_mk₀_map_homOfLE_comp_eq {X Y : P} (h : X = Y) {F : 𝒜} {n : ℕ}
    {z z' : Ext.{t} (Q.obj X) F n}
    (hz : (Ext.mk₀ (Q.map (homOfLE h.ge))).comp z (zero_add n) =
      (Ext.mk₀ (Q.map (homOfLE h.ge))).comp z' (zero_add n)) : z = z' := by
  subst h
  simpa [homOfLE_refl] using hz

end Preorder

section Lattice

variable {P : Type uP} [DistribLattice P] [OrderBot P] {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
  [HasExt.{t} 𝒜] (Q : P ⥤ 𝒜)

/-- Simultaneous uniqueness (in degrees `n ≤ d`) and gluing (in degree `d`) over a finite supremum
`s.sup W` in a distributive lattice `P`. -/
theorem eq_and_exists_glued_finset_sup (hbot : IsZero (Q.obj ⊥))
    (hmv : ∀ A B : P, (Q.commSq_map_homOfLE_inf_sup A B).shortComplex.ShortExact)
    {F : 𝒜} {d : ℕ} (S : Set P) (hS : InfClosed S)
    (hvanish : ∀ A ∈ S, ∀ m < d, Subsingleton (Ext.{t} (Q.obj A) F m)) {ι : Type*}
    (s : Finset ι) (W : ι → P) (hW : ∀ i ∈ s, W i ∈ S)
    (x : ∀ i, Ext.{t} (Q.obj (W i)) F d)
    (hx : ∀ i ∈ s, ∀ j ∈ s,
      (Ext.mk₀ (Q.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)))).comp (x i) (zero_add d) =
      (Ext.mk₀ (Q.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)))).comp (x j) (zero_add d)) :
    (∀ n ≤ d, ∀ {z z' : Ext.{t} (Q.obj (s.sup W)) F n},
      (∀ i (hi : i ∈ s), (Ext.mk₀ (Q.map (homOfLE (Finset.le_sup hi)))).comp z (zero_add n) =
        (Ext.mk₀ (Q.map (homOfLE (Finset.le_sup hi)))).comp z' (zero_add n)) → z = z') ∧
    ∃ y : Ext.{t} (Q.obj (s.sup W)) F d,
      ∀ i (hi : i ∈ s), (Ext.mk₀ (Q.map (homOfLE (Finset.le_sup hi)))).comp y
        (zero_add d) = x i := by
  classical
  induction s using Finset.induction_on generalizing W x with
  | empty =>
    refine ⟨fun n _ z z' _ ↦ ?_, 0, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
    exact (Finset.sup_empty (f := W) ▸ TauCeti.subsingleton_ext_of_isZero_left hbot F n).elim z z'
  | @insert a s ha ih =>
    have hD : W a ⊓ s.sup W = s.sup (fun i ↦ W a ⊓ W i) :=
      Finset.sup_inf_distrib_left s W (W a)
    have hW_inter : ∀ i ∈ s, W a ⊓ W i ∈ S :=
      fun i hi ↦ hS (hW a (Finset.mem_insert_self a s)) (hW i (Finset.mem_insert_of_mem hi))
    obtain ⟨inj_inter, -⟩ := ih (fun i ↦ W a ⊓ W i) hW_inter (fun _ ↦ 0) (fun _ _ _ _ ↦ by simp)
    obtain ⟨inj_A, yA, hyA⟩ := ih W (fun i hi ↦ hW i (Finset.mem_insert_of_mem hi)) x
      (fun i hi j hj ↦ hx i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    have hD_vanish : ∀ m < d, Subsingleton (Ext.{t} (Q.obj (W a ⊓ s.sup W)) F m) := fun m hm ↦ by
      rw [hD]; exact subsingleton_of_forall_eq 0 fun z ↦
        inj_inter m hm.le fun i hi ↦ (hvanish _ (hW_inter i hi) m hm).elim _ _
    have hcompat :
        (Ext.mk₀ (Q.map (homOfLE (inf_le_left : W a ⊓ s.sup W ≤ W a)))).comp (x a) (zero_add d) =
        (Ext.mk₀ (Q.map (homOfLE (inf_le_right : W a ⊓ s.sup W ≤ s.sup W)))).comp yA
          (zero_add d) := by
      -- Both sides agree after restricting to each `W a ⊓ W i`, since `yA` restricts to `x i`.
      refine eq_of_mk₀_map_homOfLE_comp_eq Q hD (inj_inter d le_rfl fun i hi ↦ ?_)
      simp only [mk₀_map_homOfLE_comp_mk₀_map_homOfLE_comp]
      rw [← mk₀_map_homOfLE_comp_mk₀_map_homOfLE_comp Q (inf_le_right : W a ⊓ W i ≤ W i)
          (Finset.le_sup hi), hyA i hi,
        hx a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)]
    obtain ⟨z₀, hz₀, hzA⟩ :=
      exists_glued_of_mayerVietoris_shortExact (hmv (W a) (s.sup W)) (x a) yA hcompat
    have hsup : (insert a s).sup W = W a ⊔ s.sup W := Finset.sup_insert
    refine ⟨fun n hn z z' hz ↦ eq_of_mk₀_map_homOfLE_comp_eq Q hsup <|
        eq_of_mayerVietoris_shortExact (hmv (W a) (s.sup W)) hD_vanish hn
          (by simp only [mk₀_map_homOfLE_comp_mk₀_map_homOfLE_comp]
              exact hz a (Finset.mem_insert_self a s))
          (inj_A n hn fun i hi ↦ by
            simp only [mk₀_map_homOfLE_comp_mk₀_map_homOfLE_comp]
            exact hz i (Finset.mem_insert_of_mem hi)),
      (Ext.mk₀ (Q.map (homOfLE hsup.le))).comp z₀ (zero_add d), fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · rw [mk₀_map_homOfLE_comp_mk₀_map_homOfLE_comp, hz₀]
    · rw [mk₀_map_homOfLE_comp_mk₀_map_homOfLE_comp, ← mk₀_map_homOfLE_comp_mk₀_map_homOfLE_comp Q
        (Finset.le_sup his) (le_sup_right : s.sup W ≤ W a ⊔ s.sup W), hzA, hyA i his]

/-- Unique gluing in degree `d` over a finite supremum `s.sup W`. -/
theorem existsUnique_glued_finset_sup (hbot : IsZero (Q.obj ⊥))
    (hmv : ∀ A B : P, (Q.commSq_map_homOfLE_inf_sup A B).shortComplex.ShortExact)
    {F : 𝒜} {d : ℕ} (S : Set P) (hS : InfClosed S)
    (hvanish : ∀ A ∈ S, ∀ m < d, Subsingleton (Ext.{t} (Q.obj A) F m)) {ι : Type*}
    (s : Finset ι) (W : ι → P) (hW : ∀ i ∈ s, W i ∈ S)
    (x : ∀ i, Ext.{t} (Q.obj (W i)) F d)
    (hx : ∀ i ∈ s, ∀ j ∈ s,
      (Ext.mk₀ (Q.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)))).comp (x i) (zero_add d) =
      (Ext.mk₀ (Q.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)))).comp (x j) (zero_add d)) :
    ∃! y : Ext.{t} (Q.obj (s.sup W)) F d,
      ∀ i (hi : i ∈ s), (Ext.mk₀ (Q.map (homOfLE (Finset.le_sup hi)))).comp y
        (zero_add d) = x i := by
  obtain ⟨huniq, y, hy⟩ :=
    eq_and_exists_glued_finset_sup Q hbot hmv S hS hvanish s W hW x hx
  exact ⟨y, hy, fun y' hy' ↦ huniq d le_rfl fun i hi ↦ (hy' i hi).trans (hy i hi).symm⟩

/-- Unique gluing in degree `d` transferred along an `Ext`-equivalence `α : Q(s.sup W) ⟶ Z`. -/
theorem existsUnique_glued_of_isExtEquivFor (hbot : IsZero (Q.obj ⊥))
    (hmv : ∀ A B : P, (Q.commSq_map_homOfLE_inf_sup A B).shortComplex.ShortExact)
    {F Z : 𝒜} {d : ℕ} (S : Set P) (hS : InfClosed S)
    (hvanish : ∀ A ∈ S, ∀ m < d, Subsingleton (Ext.{t} (Q.obj A) F m)) {ι : Type*}
    (s : Finset ι) (W : ι → P) (hW : ∀ i ∈ s, W i ∈ S) {α : Q.obj (s.sup W) ⟶ Z}
    (hα : IsExtEquivFor.{t} F α) (x : ∀ i, Ext.{t} (Q.obj (W i)) F d)
    (hx : ∀ i ∈ s, ∀ j ∈ s,
      (Ext.mk₀ (Q.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)))).comp (x i) (zero_add d) =
      (Ext.mk₀ (Q.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)))).comp (x j) (zero_add d)) :
    ∃! y : Ext.{t} Z F d,
      ∀ i (hi : i ∈ s), (Ext.mk₀ (Q.map (homOfLE (Finset.le_sup hi)) ≫ α)).comp y
        (zero_add d) = x i := by
  obtain ⟨z, hz, hz_uniq⟩ := existsUnique_glued_finset_sup Q hbot hmv S hS hvanish s W hW x hx
  obtain ⟨y, hy⟩ := (hα.bijective d).surjective z
  refine ⟨y, fun i hi ↦ ?_, fun y' hy' ↦ (hα.bijective d).injective ?_⟩
  · rw [← Ext.mk₀_comp_mk₀_assoc]
    exact (congrArg (fun u ↦ (Ext.mk₀ _).comp u (zero_add d)) hy).trans (hz i hi)
  · rw [hy]
    refine hz_uniq ((Ext.mk₀ α).precomp F (zero_add d) y') fun i hi ↦ ?_
    rw [Ext.precomp, Ext.bilinearComp_apply_apply, Ext.mk₀_comp_mk₀_assoc]
    exact hy' i hi

end Lattice

end CategoryTheory.Abelian.Ext
