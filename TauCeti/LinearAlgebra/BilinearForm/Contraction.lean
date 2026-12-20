/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite identity contractions of bilinear forms

A finite identity contraction spans the generator module and entails finite
generation. For a symmetric form it also implies nondegeneracy. Over a field,
it forces every basis to have a finite index type and relates symmetric bilinear
sums to the existing basis/dual-basis contraction. When two is invertible,
one half of the symmetric basis/dual-basis contraction is the identity.
-/

public section
noncomputable section
open scoped BigOperators
open Module
namespace LinearMap.BilinForm
section
variable {R H I J W : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The finitely many contraction vectors span the actual generator module. -/
theorem span_contraction_eq_top (B : LinearMap.BilinForm R H)
    (s : Finset J) (c : J → R) (a b : J → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h) :
    Submodule.span R (Set.range (fun i : s ↦ a i) ∪ Set.range (fun i : s ↦ b i)) = ⊤ := by
  apply top_unique
  intro h _
  rw [← hc h]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    exact Submodule.subset_span (Or.inr ⟨⟨i, hi⟩, rfl⟩)
  · apply Submodule.smul_mem
    exact Submodule.subset_span (Or.inl ⟨⟨i, hi⟩, rfl⟩)


/-- Finite identity contraction entails finite generation, rather than assuming it. -/
theorem moduleFinite_of_contraction (B : LinearMap.BilinForm R H)
    (s : Finset J) (c : J → R) (a b : J → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h) : Module.Finite R H := by
  apply Module.Finite.of_fg_top
  exact Submodule.fg_def.mpr ⟨_, (Set.finite_range _).union (Set.finite_range _),
    span_contraction_eq_top B s c a b hc⟩


/-- A symmetric finite identity contraction is nondegenerate over any commutative ring. -/
theorem nondegenerate_of_contraction (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h) :
    B.Nondegenerate := by
  have hl : ∀ x : H, (∀ y : H, B x y = 0) → x = 0 := by
    intro x hx
    have h := hc x
    simp only [hx, zero_smul, add_zero, smul_zero, Finset.sum_const_zero] at h
    exact h.symm
  exact ⟨hl, fun x hx ↦ hl x (fun y ↦ by rw [hB.eq]; exact hx y)⟩

end
section
variable {R H I J : Type*} [CommRing R] [Nontrivial R] [AddCommGroup H] [Module R H]

/-- Any basis has a finite index type once the finite contraction identity holds. -/
theorem finite_basis_of_contraction (basis : Module.Basis I R H)
    (B : LinearMap.BilinForm R H) (s : Finset J) (c : J → R) (a b : J → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h) : Finite I := by
  have : Module.Finite R H := moduleFinite_of_contraction B s c a b hc
  exact basis.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 R H)




end
section
variable {R H I J W : Type*} [Field R] [AddCommGroup H] [Module R H]

/-- A finite identity contraction evaluates any symmetric bilinear map as twice its finite sum. -/
theorem sum_symmetric_bilinear_of_contraction [AddCommGroup W] [Module R W]
    [Fintype J] [DecidableEq J]
    (B : LinearMap.BilinForm R H) (hn : B.Nondegenerate) (basis : Basis J R H)
    (f : H →ₗ[R] H →ₗ[R] W) (hf : ∀ x y, f x y = f y x)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h) :
    ∑ j, f (basis j) (B.dualBasis hn basis j) =
      (2 : R) • ∑ i ∈ s, c i • f (a i) (b i) := by
  classical
  calc
    ∑ j, f (basis j) (B.dualBasis hn basis j) =
        ∑ j, ∑ i ∈ s, c i • (B (B.dualBasis hn basis j) (a i) • f (basis j) (b i) +
          B (B.dualBasis hn basis j) (b i) • f (basis j) (a i)) := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [← hc (B.dualBasis hn basis j)]
      simp only [map_sum, map_smul, map_add, smul_add]
    _ = ∑ i ∈ s, c i • (f (a i) (b i) + f (b i) (a i)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.smul_sum, Finset.sum_add_distrib,
        f.sum_apply_dualBasis_smul_apply hn basis,
        f.sum_apply_dualBasis_smul_apply hn basis]
    _ = (2 : R) • ∑ i ∈ s, c i • f (a i) (b i) := by
      simp only [hf, smul_add, Finset.sum_add_distrib, two_smul]


/-- One half of the symmetric basis/dual-basis contraction is the identity. -/
theorem sum_half_basis_dualBasis_contraction [Fintype I] [DecidableEq I]
    (basis : Basis I R H) (B : LinearMap.BilinForm R H)
    (hB : B.IsSymm) (hn : B.Nondegenerate) (h2 : (2 : R) ≠ 0) (h : H) :
    ∑ i ∈ Finset.univ, (2 : R)⁻¹ •
      (B h (basis i) • B.dualBasis hn basis i + B h (B.dualBasis hn basis i) • basis i) = h := by
  have hs : ∑ i, B h (B.dualBasis hn basis i) • basis i = h := by
    simpa only [hB.eq] using B.sum_apply_dualBasis_smul hn basis h
  rw [← Finset.smul_sum, Finset.sum_add_distrib, B.sum_apply_smul_dualBasis hn basis h,
    hs, ← two_smul R, smul_smul,
    inv_mul_cancel₀ h2, one_smul]



/-- Taking native trace of the finite identity contraction fixes the central scalar. -/
theorem sum_mul_apply_eq_finrank_div_two_of_contraction
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h) (h2 : (2 : R) ≠ 0) :
    ∑ i ∈ s, c i * B (a i) (b i) = (Module.finrank R H : R) / 2 := by
  let : Module.Finite R H := B.moduleFinite_of_contraction s c a b hc
  have he : (∑ i ∈ s, c i • ((B (a i)).smulRight (b i) +
      (B (b i)).smulRight (a i))) = (LinearMap.id : Module.End R H) := by
    ext h
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.id_apply, hB.eq] using hc h
  have ht := congrArg (LinearMap.trace R H) he
  simp only [map_sum, map_smul, map_add, LinearMap.trace_smulRight,
    LinearMap.trace_id, smul_eq_mul] at ht
  have he' : (2 : R) * (∑ i ∈ s, c i * B (a i) (b i)) = (Module.finrank R H : R) := by
    rw [Finset.mul_sum]
    simpa only [mul_add, two_mul, hB.eq] using ht
  exact (eq_div_iff h2).2 (by simpa only [mul_comm] using he')


end
end LinearMap.BilinForm
