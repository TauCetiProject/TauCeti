/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SplitCenter
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Basic

/-!
# The split component of `𝔾ₘ` and `GLₙ`

Let `K` be a number field with two different real places `w` and `w'`, for example a real quadratic
field. The idele with component `2` at `w`, component `2⁻¹` at `w'` and component `1` at all other
places has idele norm `1`. It is not in the split component `A_G(ℝ)^0` of `G = 𝔾ₘ`, which consists
of the ideles with the same positive real component at every infinite place and component `1` at
every finite place. So the split component is smaller than the group of infinite ideles with
positive real components, whose dimension is the number of infinite places.

For `GLₙ` over any number field, the decomposition `G(𝔸_K) = G(𝔸_K)^1 × A_G(ℝ)^0` says that every
adelic matrix is the product of a matrix of norm one and a positive real scalar.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, pp. 15-16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped NNReal LaurentPolynomial

universe u

namespace TauCeti.AdelicPoints

open GlobalNumberFields

variable {K : Type u} [Field K] [NumberField K]

/-- The idele with component `2` at `w`, component `2⁻¹` at `w'`, and component `1` elsewhere. -/
def twoInvTwoIdele (w w' : InfinitePlace K) : IdeleGroup (𝓞 K) K :=
  IdeleGroup.ofCompletion (𝓞 K) K w
      (Units.map (Completion.ofReal w).toMonoidHom (Units.mk0 2 two_ne_zero)) *
    IdeleGroup.ofCompletion (𝓞 K) K w'
      (Units.map (Completion.ofReal w').toMonoidHom (Units.mk0 2 two_ne_zero)⁻¹)

/-- At two real places the idele `(2, 2⁻¹)` has idele norm `1`. -/
theorem ideleNorm_twoInvTwoIdele {w w' : InfinitePlace K} (hw : w.IsReal) (hw' : w'.IsReal) :
    ideleNorm (twoInvTwoIdele w w') = 1 := by
  refine Units.ext (NNReal.coe_injective ?_)
  rw [twoInvTwoIdele, map_mul, Units.val_mul, NNReal.coe_mul, coe_ideleNorm_ofCompletion,
    coe_ideleNorm_ofCompletion]
  have h1 : completionNormalizedAbsValue w (Completion.ofReal w 2) = 2 := by
    rw [completionNormalizedAbsValue_ofReal, hw.mult_eq_one, pow_one, abs_two]
  have h2 : completionNormalizedAbsValue w' (Completion.ofReal w' 2⁻¹) = 2⁻¹ := by
    rw [completionNormalizedAbsValue_ofReal, hw'.mult_eq_one, pow_one, abs_inv, abs_two]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [h1, h2, mul_inv_cancel₀ two_ne_zero, Units.val_one, NNReal.coe_one]

/-- The idele `(2, 2⁻¹)` is not a positive real idele. -/
theorem twoInvTwoIdele_notMem_range {w w' : InfinitePlace K} (h : w ≠ w') :
    twoInvTwoIdele w w' ∉ (positiveRealIdele K).range := by
  rintro ⟨t, ht⟩
  have key (v : InfinitePlace K) : Completion.ofReal v (t : ℝ≥0) =
      v.ideleInfiniteCoord (twoInvTwoIdele w w') := by
    rw [← ht, ← coe_positiveRealIdele_fst]
    simp
  have h1 := key w
  have h2 := key w'
  rw [twoInvTwoIdele, map_mul, ideleInfiniteCoord_ofCompletion_self,
    ideleInfiniteCoord_ofCompletion_of_ne _ h _, mul_one] at h1
  rw [twoInvTwoIdele, map_mul, ideleInfiniteCoord_ofCompletion_self,
    ideleInfiniteCoord_ofCompletion_of_ne _ h.symm _, one_mul] at h2
  have h1' : ((t : ℝ≥0) : ℝ) = 2 := (Completion.ofReal w).injective (h1.trans (by simp))
  have h2' : ((t : ℝ≥0) : ℝ) = 2⁻¹ := (Completion.ofReal w').injective (h2.trans (by simp))
  norm_num [h1'] at h2'

/-- **A norm-one adelic point of `𝔾ₘ` which is supported at the infinite places and does not lie in
the split component.** For a field with two different real places, the idele `(2, 2⁻¹)` is a point
of `𝔾ₘ(𝔸_K)^1` outside `A_G(ℝ)^0`. -/
example {w w' : InfinitePlace K} (h : w ≠ w') (hw : w.IsReal) (hw' : w'.IsReal) :
    (MultiplicativeGroup.pointsMulEquiv (R := K)).symm (twoInvTwoIdele w w') ∈
        normOne K K[T;T⁻¹] ∧
      (MultiplicativeGroup.pointsMulEquiv (R := K)).symm (twoInvTwoIdele w w') ∉
        splitComponent (FiniteTypeCommHopfAlgCat.of K K[T;T⁻¹]) := by
  constructor
  · rw [normOne_laurentPolynomial, Subgroup.mem_comap, MonoidHom.mem_ker,
      MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.apply_symm_apply,
      ideleNorm_twoInvTwoIdele hw hw']
  · rw [mem_splitComponent_laurentPolynomial_iff, MulEquiv.apply_symm_apply]
    exact twoInvTwoIdele_notMem_range h

/-- **The decomposition of the adelic points of `GLₙ`.** Every invertible adelic matrix is the
product of a matrix in `GLₙ(𝔸_K)^1` and a positive real scalar. -/
example (n : ℕ) (x : AdelicPoints (𝓞 K) K (GeneralLinear.coordinateHopfAlgebra K n)) :
    ∃ y ∈ normOne K (GeneralLinear.coordinateHopfAlgebra K n), ∃ t : ℝ≥0ˣ,
      GeneralLinear.pointsMulEquiv n x = GeneralLinear.pointsMulEquiv n y *
        Matrix.GeneralLinearGroup.scalar (Fin n) (positiveRealIdele K t) := by
  have hH : reductiveCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.of K (GeneralLinear.coordinateHopfAlgebra K n)) := by
    rw [← GeneralLinear.finiteTypeCoordinateHopfAlgebra_eq_of]
    exact GeneralLinear.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra K n
  obtain ⟨⟨y, s⟩, hx⟩ := (normOneProdSplitComponentEquiv hH).surjective x
  obtain ⟨t, ht⟩ := mem_splitComponent_generalLinear_iff.1 s.property
  rw [normOneProdSplitComponentEquiv_apply] at hx
  exact ⟨y, y.property, t, by rw [← ht, ← map_mul, hx]⟩

end TauCeti.AdelicPoints
