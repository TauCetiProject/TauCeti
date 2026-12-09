/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Eigenspace.Pairing
import TauCeti.RingTheory.Henselian.Basic

/-!
# Klingen refinements of a split symplectic spectrum

A Klingen refinement of a four-dimensional similitude with distinct eigenvalues labels its
eigenvalues as `α, β, γ, δ`, with pairings `αδ = βγ = ν` for the multiplier `ν`. The first
two eigenlines select one isotropic plane, and the last two select its complementary isotropic
plane. The extra separation `αβ ≠ γδ` distinguishes the chosen product from the opposite
one in the Klingen Hecke polynomial. We prove that a split simple spectrum admits such a
labelling, even with a prescribed first eigenvalue, and lift the ordered roots of the
residual polynomial to henselian coefficient rings.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Proposition 4.10 and Theorem 7.2.
-/

public section

open Module Module.End

namespace TauCeti

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The ordered eigenvalues of a Klingen refinement, indexed as `α, β, γ, δ`.
The product of the first two eigenvalues differs from that of the last two. -/
@[ext]
structure KlingenRefinement (F : End K V) (ν : Kˣ) where
  /-- The endomorphism acts on a four-dimensional space. -/
  finrank_eq_four : finrank K V = 4
  /-- The four ordered eigenvalues. -/
  root : Fin 4 → K
  /-- The residual roots are pairwise distinct. -/
  injective_root : Function.Injective root
  /-- Each labelled root is an eigenvalue of the given endomorphism. -/
  hasEigenvalue : ∀ i, F.HasEigenvalue (root i)
  /-- The first and last roots pair to the multiplier. -/
  mul_eq_multiplier₀₃ : root 0 * root 3 = ν
  /-- The two middle roots pair to the multiplier. -/
  mul_eq_multiplier₁₂ : root 1 * root 2 = ν
  /-- The selected product differs from the opposite product. -/
  product_ne : root 0 * root 1 ≠ root 2 * root 3

namespace KlingenRefinement

variable {F : End K V} {ν : Kˣ}

/-- The plane selected by the first two eigenvalues. -/
def plane (r : KlingenRefinement F ν) : Submodule K V :=
  F.eigenspace (r.root 0) ⊔ F.eigenspace (r.root 1)

/-- The plane selected by the last two eigenvalues. -/
def oppositePlane (r : KlingenRefinement F ν) : Submodule K V :=
  F.eigenspace (r.root 2) ⊔ F.eigenspace (r.root 3)

/-- A vector belongs to the selected plane precisely when it is a sum of vectors from
the first two eigenspaces. -/
theorem mem_plane_iff (r : KlingenRefinement F ν) {x : V} :
    x ∈ r.plane ↔
      ∃ u ∈ F.eigenspace (r.root 0), ∃ v ∈ F.eigenspace (r.root 1), u + v = x :=
  Submodule.mem_sup

/-- A vector belongs to the opposite plane precisely when it is a sum of vectors from
the last two eigenspaces. -/
theorem mem_oppositePlane_iff (r : KlingenRefinement F ν) {x : V} :
    x ∈ r.oppositePlane ↔
      ∃ u ∈ F.eigenspace (r.root 2), ∃ v ∈ F.eigenspace (r.root 3), u + v = x :=
  Submodule.mem_sup

/-- The selected plane is stable under the refined endomorphism. -/
theorem mapsTo_plane (r : KlingenRefinement F ν) : Set.MapsTo F r.plane r.plane := by
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := r.mem_plane_iff.mp hx
  rw [SetLike.mem_coe, map_add]
  exact r.mem_plane_iff.mpr ⟨F u, F.eigenspace_mem_invtSubmodule _ hu, F v,
    F.eigenspace_mem_invtSubmodule _ hv, rfl⟩

/-- Reversing the order exchanges the two planes and keeps the multiplier and separation. -/
def reverse (r : KlingenRefinement F ν) : KlingenRefinement F ν where
  finrank_eq_four := r.finrank_eq_four
  root i := r.root i.rev
  injective_root := r.injective_root.comp Fin.rev_injective
  hasEigenvalue i := r.hasEigenvalue i.rev
  mul_eq_multiplier₀₃ := (mul_comm _ _).trans r.mul_eq_multiplier₀₃
  mul_eq_multiplier₁₂ := (mul_comm _ _).trans r.mul_eq_multiplier₁₂
  product_ne := fun h ↦ r.product_ne ((mul_comm _ _).trans (h.symm.trans (mul_comm _ _)))

@[simp]
theorem reverse_root (r : KlingenRefinement F ν) (i : Fin 4) :
    r.reverse.root i = r.root i.rev :=
  (rfl)

/-- Under reversal the selected plane becomes the opposite plane. -/
@[simp]
theorem reverse_plane (r : KlingenRefinement F ν) : r.reverse.plane = r.oppositePlane := by
  exact sup_comm (F.eigenspace (r.root 3)) (F.eigenspace (r.root 2))

/-- Under reversal the opposite plane becomes the selected plane. -/
@[simp]
theorem reverse_oppositePlane (r : KlingenRefinement F ν) : r.reverse.oppositePlane = r.plane := by
  exact sup_comm (F.eigenspace (r.root 1)) (F.eigenspace (r.root 0))

@[simp]
theorem reverse_reverse (r : KlingenRefinement F ν) : r.reverse.reverse = r := by
  ext i
  simp

/-- In a labelled eigenbasis the sum of two eigenspaces is spanned by the two
corresponding basis vectors. -/
private theorem eigenspaces_sup_eq_span_image (r : KlingenRefinement F ν)
    (b : Basis (Fin 4) K V) (hb : ∀ i, F (b i) = r.root i • b i) (i j : Fin 4) :
    F.eigenspace (r.root i) ⊔ F.eigenspace (r.root j) = Submodule.span K (b '' {i, j}) := by
  have hfiber (i : Fin 4) : {j | r.root j = r.root i} = {i} := by
    ext j
    exact ⟨fun hj ↦ r.injective_root hj, fun hj ↦ congrArg r.root hj⟩
  simp only [b.eigenspace_eq_span_image hb, hfiber, Set.image_insert_eq, Set.image_singleton,
    Submodule.span_insert]

/-- The two Klingen planes are complementary. -/
theorem isCompl_plane_oppositePlane (r : KlingenRefinement F ν) :
    IsCompl r.plane r.oppositePlane := by
  classical
  have hdim := r.finrank_eq_four
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  obtain ⟨b, hb⟩ := F.exists_basis_apply_eq_smul_of_card_eq_finrank r.injective_root
    r.hasEigenvalue (by simpa using hdim.symm)
  have hset : IsCompl ({0, 1} : Set (Fin 4)) {2, 3} := by
    have hc : ({0, 1} : Set (Fin 4))ᶜ = {2, 3} := by
      ext i
      fin_cases i <;> decide
    rw [← hc]
    exact isCompl_compl
  rw [plane, oppositePlane, r.eigenspaces_sup_eq_span_image b hb 0 1,
    r.eigenspaces_sup_eq_span_image b hb 2 3]
  exact b.linearIndependent.isCompl_span_image b.span_eq hset

/-- The selected plane has dimension two. -/
theorem finrank_plane (r : KlingenRefinement F ν) :
    finrank K r.plane = 2 := by
  classical
  have hdim := r.finrank_eq_four
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  obtain ⟨b, hb⟩ := F.exists_basis_apply_eq_smul_of_card_eq_finrank r.injective_root
    r.hasEigenvalue (by simpa using hdim.symm)
  rw [plane, r.eigenspaces_sup_eq_span_image b hb]
  let e : Fin 2 → Fin 4 := Fin.castLE (by decide)
  have hli := b.linearIndependent.comp e (Fin.castLE_injective _)
  have hrange : Set.range e = {0, 1} := by
    rw [Fin.range_castLE]
    ext i
    fin_cases i <;> decide
  rw [← hrange, ← Set.range_comp, finrank_span_eq_card hli, Fintype.card_fin]

/-- The opposite plane has dimension two. -/
theorem finrank_oppositePlane (r : KlingenRefinement F ν) :
    finrank K r.oppositePlane = 2 := by
  rw [← reverse_plane]
  exact r.reverse.finrank_plane

/-- The root paired with a labelled root is at the reversed index. -/
theorem mul_eq_multiplier_iff (r : KlingenRefinement F ν) (i j : Fin 4) :
    r.root i * r.root j = (ν : K) ↔ j = i.rev := by
  have hpair : ∀ k : Fin 4, r.root k * r.root k.rev = (ν : K) := by
    intro k
    fin_cases k
    · exact r.mul_eq_multiplier₀₃
    · exact r.mul_eq_multiplier₁₂
    · exact (mul_comm _ _).trans r.mul_eq_multiplier₁₂
    · exact (mul_comm _ _).trans r.mul_eq_multiplier₀₃
  have h0 : r.root i ≠ 0 := left_ne_zero_of_mul ((hpair i).symm ▸ ν.ne_zero)
  exact ⟨fun h ↦ r.injective_root (mul_left_cancel₀ h0 (h.trans (hpair i).symm)),
    fun h ↦ h ▸ hpair i⟩

/-- The selected plane is isotropic for a form that `F` scales by its multiplier. -/
theorem plane_le_orthogonal (r : KlingenRefinement F ν) {B : LinearMap.BilinForm K V}
    (hF : B.compl₁₂ F F = (ν : K) • B) : r.plane ≤ B.orthogonal r.plane := by
  intro x hx
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro y hy
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := r.mem_plane_iff.mp hx
  obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := r.mem_plane_iff.mp hy
  have hz {i j : Fin 4} {u v : V} (hij : j ≠ i.rev)
      (hu : u ∈ F.eigenspace (r.root i)) (hv : v ∈ F.eigenspace (r.root j)) :
      B u v = 0 :=
    B.apply_eq_zero_of_mem_maxGenEigenspace_of_compl₁₂_eq_smul hF
      (fun h ↦ hij ((r.mul_eq_multiplier_iff i j).mp h))
      (eigenspace_le_maxGenEigenspace hu) (eigenspace_le_maxGenEigenspace hv)
  simp only [map_add, LinearMap.add_apply]
  rw [hz (by decide) hy₀ hx₀, hz (by decide) hy₀ hx₁, hz (by decide) hy₁ hx₀,
    hz (by decide) hy₁ hx₁]
  simp

/-- The opposite plane is isotropic for a form that `F` scales by its multiplier. -/
theorem oppositePlane_le_orthogonal (r : KlingenRefinement F ν) {B : LinearMap.BilinForm K V}
    (hF : B.compl₁₂ F F = (ν : K) • B) : r.oppositePlane ≤ B.orthogonal r.oppositePlane := by
  simpa only [reverse_plane] using r.reverse.plane_le_orthogonal hF

/-- For a nondegenerate form scaled by the given multiplier, the selected plane equals
its orthogonal. -/
theorem orthogonal_plane_eq (r : KlingenRefinement F ν)
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (hF : B.compl₁₂ F F = (ν : K) • B) :
    B.orthogonal r.plane = r.plane := by
  have hdim := r.finrank_eq_four
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  symm
  apply Submodule.eq_of_le_of_finrank_le (r.plane_le_orthogonal hF)
  rw [B.finrank_orthogonal hB, hdim, r.finrank_plane]

/-- A symplectically paired ordering of four distinct eigenvalues can be separated by
exchanging the middle two labels if needed. -/
theorem exists_of_paired_roots {a : Fin 4 → K} (ha : Function.Injective a)
    (he : ∀ i, F.HasEigenvalue (a i)) (hdim : finrank K V = 4)
    (h₀₃ : a 0 * a 3 = (ν : K)) (h₁₂ : a 1 * a 2 = (ν : K)) :
    ∃ r : KlingenRefinement F ν, r.root = a ∨ r.root = a ∘ Equiv.swap 1 2 := by
  classical
  by_cases hs : a 0 * a 1 = a 2 * a 3
  · have ht : a 0 * a 2 ≠ a 1 * a 3 := by
      intro h
      have hsum : (a 0 + a 3) * (a 1 - a 2) = 0 := by linear_combination hs - h
      have hdiff : (a 0 - a 3) * (a 1 + a 2) = 0 := by linear_combination hs + h
      have hδ := (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr (ha.ne (by decide)))
      have hγ := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (ha.ne (by decide)))
      have hsq : a 0 * a 0 = a 1 * a 1 := by linear_combination h₁₂ - h₀₃ + a 0 * hδ - a 1 * hγ
      rcases mul_self_eq_mul_self_iff.mp hsq with h01 | h01
      · exact (by decide : (0 : Fin 4) ≠ 1) (ha h01)
      · exact (by decide : (0 : Fin 4) ≠ 2) (ha (h01.trans (eq_neg_of_add_eq_zero_right hγ).symm))
    let e : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have h0 : e 0 = 0 := by decide
    have h1 : e 1 = 2 := by decide
    have h2 : e 2 = 1 := by decide
    have h3 : e 3 = 3 := by decide
    refine ⟨⟨hdim, a ∘ e, ha.comp e.injective, fun i ↦ he (e i), ?_, ?_, ?_⟩, Or.inr rfl⟩
    · simpa only [Function.comp_apply, h0, h3] using h₀₃
    · simpa only [Function.comp_apply, h1, h2, mul_comm (a 2)] using h₁₂
    · simpa only [Function.comp_apply, h0, h1, h2, h3] using ht
  · exact ⟨⟨hdim, a, ha, he, h₀₃, h₁₂, hs⟩, Or.inl rfl⟩

/-- A four-dimensional similitude with four distinct eigenvalues admits a Klingen
refinement beginning with any prescribed eigenvalue in the list. -/
theorem exists_of_hasEigenvalue {a : Fin 4 → K} (ha : Function.Injective a)
    (he : ∀ i, F.HasEigenvalue (a i)) (hdim : finrank K V = 4)
    {B : LinearMap.BilinForm K V} (hAlt : B.IsAlt) (hB : B.SeparatingLeft)
    (hF : B.compl₁₂ F F = (ν : K) • B) :
    ∃ r : KlingenRefinement F ν, r.root 0 = a 0 ∧ Set.range r.root = Set.range a := by
  classical
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  obtain ⟨b, hb⟩ := F.exists_basis_apply_eq_smul_of_card_eq_finrank ha he
    (by simpa using hdim.symm)
  -- A nonzero eigenvector pairs with a different vector of the eigenbasis.
  have hpartner (i : Fin 4) : ∃ j, j ≠ i ∧ a i * a j = (ν : K) := by
    have hex : ∃ j, B (b i) (b j) ≠ 0 := by
      by_contra! h
      have hbzero : B (b i) = 0 := b.ext fun j ↦ by simpa only [LinearMap.zero_apply] using h j
      exact b.ne_zero i (hB _ fun w ↦ by simp [hbzero])
    obtain ⟨j, hj⟩ := hex
    have hroot (k : Fin 4) : b k ∈ F.maxGenEigenspace (a k) :=
      eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr (hb k))
    refine ⟨j, ?_, ?_⟩
    · exact fun h ↦ hj (h.symm ▸ hAlt.self_eq_zero (b i))
    · exact not_not.mp fun h ↦ hj (B.apply_eq_zero_of_mem_maxGenEigenspace_of_compl₁₂_eq_smul
        hF h (hroot i) (hroot j))
  obtain ⟨j, hj, hpair⟩ := hpartner 0
  let e : Equiv.Perm (Fin 4) := Equiv.swap 3 j
  let t := a ∘ e
  have ht0 : t 0 = a 0 := congrArg a (Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hj))
  have ht3 : t 3 = a j := congrArg a (Equiv.swap_apply_left 3 j)
  have ht03 : t 0 * t 3 = (ν : K) := by rw [ht0, ht3, hpair]
  have hti := ha.comp e.injective
  obtain ⟨k, hk, hkpair⟩ := hpartner (e 1)
  let l := e.symm k
  have hl : l ≠ 1 := fun h ↦ hk (e.symm_apply_eq.mp h)
  have ht1l : t 1 * t l = (ν : K) := by simpa only [t, l, Function.comp_apply, e.apply_symm_apply]
    using hkpair
  have ht12 : t 1 * t 2 = (ν : K) := by
    have hl0 : l ≠ 0 := by
      intro h
      rw [h, mul_comm] at ht1l
      exact (by decide : (1 : Fin 4) ≠ 3) (hti (mul_left_cancel₀
        (left_ne_zero_of_mul (ht03.symm ▸ ν.ne_zero)) (ht1l.trans ht03.symm)))
    have hl3 : l ≠ 3 := by
      intro h
      rw [h] at ht1l
      exact (by decide : (1 : Fin 4) ≠ 0) (hti (mul_right_cancel₀
        (right_ne_zero_of_mul (ht03.symm ▸ ν.ne_zero)) (ht1l.trans ht03.symm)))
    have h2 : l = 2 := by omega
    simpa only [h2] using ht1l
  have hrange : Set.range t = Set.range a := e.surjective.range_comp a
  obtain ⟨r, h | h⟩ := exists_of_paired_roots hti (fun i ↦ he (e i)) hdim ht03 ht12
  · exact ⟨r, h.symm ▸ ht0, h.symm ▸ hrange⟩
  · have hzero : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    refine ⟨r, ?_, ?_⟩
    · rw [h, Function.comp_apply, hzero]
      exact ht0
    · exact (congrArg Set.range h).trans (((Equiv.swap 1 2).surjective.range_comp t).trans hrange)

open Polynomial in
/-- The characteristic polynomial of a four-dimensional endomorphism with a Klingen
refinement factors in the labelled order. -/
theorem charpoly_eq_prod (r : KlingenRefinement F ν) [FiniteDimensional K V] :
    F.charpoly = ∏ i, (X - C (r.root i)) := by
  obtain ⟨b, hb⟩ := F.exists_basis_apply_eq_smul_of_card_eq_finrank r.injective_root
    r.hasEigenvalue (by simpa using r.finrank_eq_four.symm)
  exact LinearMap.charpoly_eq_prod_of_apply_eq_smul b hb

open IsLocalRing in
/-- At the selected product of any four lifts, the product of the three differences
with the other Klingen block labels is a unit. -/
theorem isUnit_prod_sub_of_residue_eq {A W : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup W] [Module (ResidueField A) W] {Φ : End (ResidueField A) W}
    {μ : (ResidueField A)ˣ} (r : KlingenRefinement Φ μ) {t : Fin 4 → A}
    (ht : ∀ i, residue A (t i) = r.root i) :
    IsUnit ((t 0 * t 1 - t 0 * t 2) * (t 0 * t 1 - t 1 * t 3) * (t 0 * t 1 - t 2 * t 3)) := by
  have h0 : r.root 0 ≠ 0 := left_ne_zero_of_mul (r.mul_eq_multiplier₀₃.symm ▸ μ.ne_zero)
  have h1 : r.root 1 ≠ 0 := left_ne_zero_of_mul (r.mul_eq_multiplier₁₂.symm ▸ μ.ne_zero)
  rw [← residue_ne_zero_iff_isUnit]
  simp only [map_mul, map_sub, ht, mul_ne_zero_iff, sub_ne_zero]
  refine ⟨⟨fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (r.injective_root (mul_left_cancel₀ h0 h)),
    ?_⟩, r.product_ne⟩
  intro h
  rw [mul_comm (r.root 1) (r.root 3)] at h
  exact (by decide : (0 : Fin 4) ≠ 3) (r.injective_root (mul_right_cancel₀ h1 h))

section Henselian

open IsLocalRing Polynomial

variable {A W : Type*} [CommRing A] [HenselianLocalRing A]
  [AddCommGroup W] [Module (ResidueField A) W]
  {Φ : End (ResidueField A) W} {μ : (ResidueField A)ˣ}

/-- All four labelled roots lift uniquely to the henselian coefficient ring once the
residual polynomial has the given distinct roots. -/
theorem existsUnique_roots_lift (r : KlingenRefinement Φ μ)
    [FiniteDimensional (ResidueField A) W] (P : A[X]) (hP : P.map (residue A) = Φ.charpoly) :
    ∃! t : Fin 4 → A, ∀ i, P.IsRoot (t i) ∧ residue A (t i) = r.root i := by
  classical
  rw [r.charpoly_eq_prod] at hP
  have hsep : (P.map (residue A)).Separable := by
    rw [hP, separable_prod_X_sub_C_iff]
    exact r.injective_root
  have hroot (i : Fin 4) : (P.map (residue A)).IsRoot (r.root i) := by
    rw [hP, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hlift (i : Fin 4) : ∃! b : A, P.IsRoot b ∧ residue A b = r.root i := by
    obtain ⟨a, ha⟩ := residue_surjective (R := A) (r.root i)
    have heval : P.eval a ∈ maximalIdeal A := by
      have hh := hroot i
      rwa [← ha, IsRoot, eval_map_apply, ← RingHom.mem_ker, ker_residue] at hh
    have hder : IsUnit (residue A (P.derivative.eval a)) := by
      apply Ne.isUnit
      have hi : aeval (r.root i) (P.map (residue A)) = 0 := by
        simpa only [coe_aeval_eq_eval, IsRoot] using hroot i
      have hn := hsep.aeval_derivative_ne_zero hi
      rwa [coe_aeval_eq_eval, ← ha, derivative_map, eval_map_apply] at hn
    have hres (b : A) : b - a ∈ maximalIdeal A ↔ residue A b = r.root i := by
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, ha]
    simpa only [hres] using P.existsUnique_isRoot_sub_mem heval hder
  choose t ht htunique using hlift
  exact ⟨t, ht, fun z hz ↦ funext fun i ↦ htunique i (z i) (hz i)⟩

end Henselian

end KlingenRefinement

end TauCeti
