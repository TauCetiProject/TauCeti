/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Affine independence of small and coned families, and affine interpolation

## Main results

* `TauCeti.affineIndependent_iff_linearIndependent_vsub_vsub`: three points of an affine space
  are affinely independent iff the two vectors from the middle point to the outer points are
  linearly independent.
* `TauCeti.affineIndependent_fin_cons`: adding a point in front of a family keeps it affinely
  independent exactly when the point lies outside the affine span of the family. This is the
  affine form of Mathlib's `linearIndependent_fin_cons`; it shows that the cone on a simplex
  with an apex outside its affine span is again a simplex.
* `AffineIndependent.exists_affineMap_apply_eq`: arbitrary values at the points of an affinely
  independent family extend to an affine map.
* `TauCeti.affineIndependent_iff_forall_exists_affineMap`: a family is affinely independent
  exactly when arbitrary scalar values at its points extend to an affine function.
-/

public section

namespace TauCeti

variable {k V P : Type*} [AddCommGroup V] [AddTorsor V P]

section Ring

variable [Ring k] [Module k V]

/-- Three points are affinely independent exactly when the two vectors from the middle point to
the outer points are linearly independent. -/
theorem affineIndependent_iff_linearIndependent_vsub_vsub {x y z : P} :
    AffineIndependent k ![x, y, z] ↔ LinearIndependent k ![x -ᵥ y, z -ᵥ y] := by
  rw [affineIndependent_iff_linearIndependent_vsub k _ (1 : Fin 3),
    ← linearIndependent_equiv (finSuccAboveEquiv (1 : Fin 3))]
  convert Iff.rfl using 2
  funext j
  fin_cases j <;> rfl

end Ring

section DivisionRing

variable [DivisionRing k] [Module k V]

/-- A family with a point added in front is affinely independent exactly when the family is
affinely independent and the new point lies outside its affine span. -/
theorem affineIndependent_fin_cons {n : ℕ} {q : P} {p : Fin n → P} :
    AffineIndependent k (Fin.cons q p : Fin (n + 1) → P) ↔
      AffineIndependent k p ∧ q ∉ affineSpan k (Set.range p) := by
  have himg : (Fin.cons q p : Fin (n + 1) → P) '' {j | j ≠ 0} = Set.range p := by
    ext y
    simp [Fin.exists_fin_succ]
  have hsub : AffineIndependent k (fun j : {j : Fin (n + 1) // j ≠ 0} =>
      (Fin.cons q p : Fin (n + 1) → P) j) ↔ AffineIndependent k p := by
    rw [← affineIndependent_equiv (finSuccAboveEquiv (0 : Fin (n + 1)))]
    exact Iff.of_eq (congrArg _ (funext fun i => by simp [finSuccAboveEquiv_apply]))
  refine ⟨fun h => ⟨hsub.1 (h.comp_embedding (Function.Embedding.subtype _)), ?_⟩,
    fun ⟨hp, hq⟩ => (hsub.2 hp).affineIndependent_of_notMem_span (by rwa [himg])⟩
  have h0 := h.notMem_affineSpan_sdiff 0 Set.univ
  rwa [← Set.compl_eq_univ_sdiff, Set.compl_singleton_eq, himg, Fin.cons_zero] at h0

/-- Arbitrary values at the points of an affinely independent family extend to an affine map of
the ambient space. For a continuous extension see
`AffineIndependent.exists_continuousAffineMap_eqOn`. -/
theorem _root_.AffineIndependent.exists_affineMap_apply_eq {ι F : Type*} [AddCommGroup F]
    [Module k F] {p : ι → P} (hp : AffineIndependent k p) (f : ι → F) :
    ∃ A : P →ᵃ[k] F, ∀ i, A (p i) = f i := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨AffineMap.const k P 0, isEmptyElim⟩
  have hv := (affineIndependent_iff_linearIndependent_vsub k p i₀).1 hp
  obtain ⟨L, hL⟩ := LinearMap.exists_extend
    ((Finsupp.linearCombination k fun i : {i // i ≠ i₀} => f i - f i₀) ∘ₗ hv.repr)
  have hLv (i : ι) (hi : i ≠ i₀) : L (p i -ᵥ p i₀) = f i - f i₀ := by
    have h := LinearMap.congr_fun hL ⟨p i -ᵥ p i₀, Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
    rw [h, LinearMap.comp_apply, hv.repr_eq_single ⟨i, hi⟩ _ rfl,
      Finsupp.linearCombination_single, one_smul]
  refine ⟨(AffineEquiv.vaddConst k (f i₀)).toAffineMap.comp
    (L.toAffineMap.comp (AffineEquiv.vaddConst k (p i₀)).symm.toAffineMap), fun i => ?_⟩
  by_cases hi : i = i₀
  · simp [hi]
  · simp [hLv i hi]

/-- A family of points is affinely independent exactly when arbitrary scalar values at its points
extend to an affine function on the ambient space. -/
theorem affineIndependent_iff_forall_exists_affineMap {ι : Type*} {p : ι → P} :
    AffineIndependent k p ↔ ∀ f : ι → k, ∃ A : P →ᵃ[k] k, ∀ i, A (p i) = f i := by
  classical
  refine ⟨fun hp f => hp.exists_affineMap_apply_eq f, fun h s w hw hp i hi => ?_⟩
  -- Evaluate the dependence on an affine function that is `1` at `p i` and `0` at the others.
  obtain ⟨A, hA⟩ := h (Pi.single i 1)
  have h0 : A.linear (s.weightedVSub p w) = 0 := by rw [hp, map_zero]
  rw [s.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero w p hw (p i),
    s.weightedVSubOfPoint_apply, map_sum] at h0
  simp only [map_smul, AffineMap.linear_apply_vsub, hA, vsub_eq_sub, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hw, zero_mul, sub_zero] at h0
  simpa [Pi.single_apply, hi] using h0

end DivisionRing

end TauCeti
