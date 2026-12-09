/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Plane.Compactified
public import TauCeti.NumberTheory.ModularForms.QExpansion.Integral
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.ScaledJ.QExpansion
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Adjoin

/-!
# Coefficient fields of modular functions on X₀(N)

Let `K` be a subfield of the complex numbers. The functions on X₀(N) whose Laurent expansion at
infinity has coefficients in `K` are generated over `K` by the two degeneracy invariants
`j(τ)` and `j(Nτ)`. Among them, the functions integral over the algebra generated over `K` by
`j(τ)`, or by `j(τ)` and `j(Nτ)`, are exactly those without poles on ℍ. For `K = ℚ` this is the
rational function field of X₀(N) and its ring of functions regular away from the cusps.

## References

* J. S. Milne, _Modular Functions and Modular Forms_, Theorem 6.1 and §7.
-/

public noncomputable section

open Matrix.GeneralLinearGroup

open CongruenceSubgroup Subgroup Subgroup.CompactifiedQuotient UpperHalfPlane IntermediateField
open TauCeti.RiemannSurface TauCeti.ModularGroup OnePoint
open scoped MatrixGroups

namespace TauCeti.ModularForm

variable (n : ℕ) [NeZero n]

local notation "J" => compactifiedQuotientComap (map_sl2zToPSL2R_le_range_psl2zToPSL2R (Gamma0 n))
  jMeromorphicFunction
local notation "JN" => scaledJMeromorphicFunction n

/-- The two degeneracy invariants generate the full complex meromorphic function field
on X₀(n). -/
theorem adjoin_jMeromorphicFunction_scaledJMeromorphicFunction_eq_top :
    adjoin ℂ {J, JN} = ⊤ := by
  let r := compactifiedQuotientUpperHalfPlaneComap ((Gamma0 n).map sl2zToPSL2R)
  apply IntermediateField.map_injective r
  rw [IntermediateField.adjoin_map, Set.image_pair, IntermediateField.map_top]
  simpa only [r,
    compactifiedQuotientUpperHalfPlaneComap_compactifiedQuotientComap_jMeromorphicFunction,
    compactifiedQuotientUpperHalfPlaneComap_scaledJMeromorphicFunction] using
    (fieldRange_compactifiedQuotientUpperHalfPlaneComap_Gamma0 n).symm

/-- Both degeneracy invariants have Laurent coefficients in every subfield of the constants. -/
private theorem pair_subset_coeffSubfield (K : Subfield ℂ) :
    ({J, JN} : Set _) ⊆ coeffSubfield (cuspDatumGamma0 n 1) K :=
  Set.insert_subset_iff.mpr
    ⟨(compactifiedQuotientComap_mem_coeffSubfield_iff (D := cuspDatumGamma0 n 1) _
        (by simp)).mpr (jMeromorphicFunction_mem_coeffSubfield K),
      Set.singleton_subset_iff.mpr (scaledJMeromorphicFunction_mem_coeffSubfield n K)⟩

/-- The two degeneracy invariants generate the field of modular functions on X₀(n)
whose Laurent expansion at infinity has coefficients in `K`. -/
theorem adjoin_jMeromorphicFunction_scaledJMeromorphicFunction_eq_coeffIntermediateField
    (K : Subfield ℂ) :
    adjoin K {J, JN} = coeffIntermediateField (cuspDatumGamma0 n 1) K :=
  adjoin_eq_coeffIntermediateField_of_adjoin_eq_top (pair_subset_coeffSubfield n K)
    (adjoin_jMeromorphicFunction_scaledJMeromorphicFunction_eq_top n)

/-- Among functions with Laurent coefficients in `K`, the functions with no pole on the
upper half-plane are exactly those integral over the polynomial ring in the first invariant. -/
theorem isIntegral_adjoin_jMeromorphicFunction_iff_of_mem_coeffSubfield {K : Subfield ℂ}
    {f : MeromorphicFunction ((Gamma0 n).map sl2zToPSL2R).CompactifiedQuotient}
    (hf : f ∈ coeffSubfield (cuspDatumGamma0 n 1) K) :
    IsIntegral (Algebra.adjoin K {J}) f ↔ ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) ≠ ∞ :=
  (isIntegral_adjoin_singleton_iff_of_mem_coeffSubfield
    (pair_subset_coeffSubfield n K (Set.mem_insert _ _)) hf).trans
    ((Gamma0 n).isIntegral_adjoin_jMeromorphicFunction_iff f)

/-- Among functions with Laurent coefficients in `K`, the functions with no pole on the
upper half-plane are exactly those integral over the algebra generated over `K` by the two
degeneracy invariants. -/
theorem isIntegral_adjoin_jMeromorphicFunction_scaledJMeromorphicFunction_iff_of_mem_coeffSubfield
    {K : Subfield ℂ} {f : MeromorphicFunction ((Gamma0 n).map sl2zToPSL2R).CompactifiedQuotient}
    (hf : f ∈ coeffSubfield (cuspDatumGamma0 n 1) K) :
    IsIntegral (Algebra.adjoin K {J, JN}) f ↔ ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := by
  have hN : IsIntegral (Algebra.adjoin K {J}) JN :=
    (isIntegral_adjoin_jMeromorphicFunction_iff_of_mem_coeffSubfield n
      (scaledJMeromorphicFunction_mem_coeffSubfield n K)).mpr fun τ ↦ by simp
  exact hN.adjoin_pair_iff_of_isIntegral.trans
    (isIntegral_adjoin_jMeromorphicFunction_iff_of_mem_coeffSubfield n hf)

end TauCeti.ModularForm
