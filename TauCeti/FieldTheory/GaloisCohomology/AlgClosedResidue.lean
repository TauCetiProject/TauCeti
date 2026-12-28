/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.FieldTheory.GaloisCohomology.FaithfulHilbert90
import TauCeti.RepresentationTheory.Homological.TateCohomology.LinHom
import TauCeti.RingTheory.AdicCompletion.IntegralClosure
import TauCeti.RingTheory.DiscreteValuationRing.AlgClosedResidue
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
import TauCeti.RingTheory.LocalRing.ResidueField.Instances

/-!
# Norms and lattices over a complete field with algebraically closed residue field

Let `K` be the fraction field of a complete discrete valuation ring `R` with algebraically closed
residue field. The completion of the maximal unramified extension of a nonarchimedean local field is
an example.

Every finite extension of `K` is again such a field, so every element of a finite separable
extension `F/K` is a norm from every finite separable extension of `F`. Let `L/K` be a finite Galois
extension. For a subgroup `S` of `Gal(L/K)`, the elements of `Lˣ` that are fixed by `S` are
therefore norms from `Lˣ`, and Hilbert 90 says that every crossed homomorphism `S → Lˣ` is
principal. By Tate's criterion `Lˣ` is cohomologically trivial, and so is `Hom(X, Lˣ)` for every
`Gal(L/K)`-lattice `X`. These are the points in `L` of the tori over `K` that split over `L`.

## Main results

* `TauCeti.norm_surjective_of_isAlgClosed_residueField`: the norm of a finite separable extension of
  `K` is surjective.
* `TauCeti.norm_surjective_of_isAlgClosed_residueField_of_tower`: the same over a finite separable
  extension of `K`.
* `TauCeti.exists_monoidHom_units_eq_inv_mul_smul`: every cocycle of `Gal(L/K)` in `Hom(X, Lˣ)` is a
  coboundary.

## References

* J.-P. Serre, *Local Fields*, Chapter V, §4, Proposition 7 (surjectivity of the norm),
  Chapter IX, §§3–5 (cohomological triviality), and Chapter X, §7 (fields all of whose finite
  extensions have surjective norms).
-/

public section

open IsLocalRing Module groupCohomology

namespace TauCeti

section Norm

variable (R K L : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field L] [Algebra K L] [FiniteDimensional K L]

include R in
/-- The norm of a finite Galois extension is surjective. -/
private theorem norm_surjective_of_isGalois [IsGalois K L] :
    Function.Surjective (Algebra.norm K : L → K) := by
  let : Algebra R L := .compHom L (algebraMap R K)
  have : IsScalarTower R K L := .of_algebraMap_eq' rfl
  have := integralClosure.isDiscreteValuationRing R K L
  have := IsIntegralClosure.finite_of_isAdicComplete R K L (integralClosure R L)
  have := IsIntegralClosure.free_of_isAdicComplete R K L (integralClosure R L)
  have := integralClosure.isFractionRing_of_finite_extension K L (A := R)
  have : IsGaloisGroup Gal(L/K) R (integralClosure R L) := .of_isFractionRing _ R _ K L
  have hR := IsDiscreteValuationRing.norm_surjective_of_isAlgClosed_residueField
    (A := R) (B := integralClosure R L) Gal(L/K)
  intro x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R x
  obtain ⟨a, rfl⟩ := hR a
  obtain ⟨b, rfl⟩ := hR b
  have hb₀ : algebraMap (integralClosure R L) L b ≠ 0 := by
    rintro h
    rw [(FaithfulSMul.algebraMap_injective _ L).eq_iff' (map_zero _)] at h
    exact nonZeroDivisors.ne_zero hb (h ▸ Algebra.norm_zero)
  refine ⟨algebraMap _ L a / algebraMap _ L b, ?_⟩
  rw [eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb),
    ← Algebra.norm_localization R (nonZeroDivisors R) (Sₘ := L) b, ← map_mul,
    div_mul_cancel₀ _ hb₀, Algebra.norm_localization R (nonZeroDivisors R)]

include R in
/-- **Every element is a norm from every finite separable extension**, for the fraction field `K` of
a complete discrete valuation ring with algebraically closed residue field. -/
theorem norm_surjective_of_isAlgClosed_residueField [Algebra.IsSeparable K L] :
    Function.Surjective (Algebra.norm K : L → K) := by
  -- It is enough to treat the normal closure of `L`.
  let N := IntermediateField.normalClosure K L (AlgebraicClosure L)
  intro x
  obtain ⟨y, rfl⟩ := norm_surjective_of_isGalois R K N x
  exact ⟨Algebra.norm L y, Algebra.norm_norm⟩

include R in
/-- **Every element of a finite separable extension `F/K` is a norm from every finite separable
extension of `F`.** The field `F` is again the fraction field of a complete discrete valuation ring
with algebraically closed residue field, the integral closure of `R`. -/
theorem norm_surjective_of_isAlgClosed_residueField_of_tower [Algebra.IsSeparable K L] (M : Type*)
    [Field M] [Algebra L M] [FiniteDimensional L M] [Algebra.IsSeparable L M] :
    Function.Surjective (Algebra.norm L : M → L) := by
  let : Algebra R L := .compHom L (algebraMap R K)
  have : IsScalarTower R K L := .of_algebraMap_eq' rfl
  have := integralClosure.isDiscreteValuationRing R K L
  have := IsIntegralClosure.finite_of_isAdicComplete R K L (integralClosure R L)
  have := integralClosure.isAdicComplete R K L
  have := integralClosure.isFractionRing_of_finite_extension K L (A := R)
  have := IsLocalRing.isAlgClosed_residueField_of_isIntegral R (integralClosure R L)
  exact norm_surjective_of_isAlgClosed_residueField (integralClosure R L) L M

end Norm

section Units

universe u

variable (R : Type*) {K : Type*} {L X : Type u} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]
  [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L]

include R in
/-- **Cocycles of homomorphisms from a lattice to the units.** Let `K` be the fraction field of a
complete discrete valuation ring `R` with algebraically closed residue field, `L/K` a finite Galois
extension, and `X` a finitely generated torsion-free abelian group on which `Gal(L/K)` acts. Then
every `1`-cocycle `c` of `Gal(L/K)` in the homomorphisms `X → Lˣ`, on which the Galois group acts by
conjugation, has the form `c γ = b⁻¹ * γ(b)`. -/
theorem exists_monoidHom_units_eq_inv_mul_smul [CommGroup X] [Group.FG X] [IsMulTorsionFree X]
    [MulDistribMulAction Gal(L/K) X] (c : Gal(L/K) → X →* Lˣ)
    (hc : ∀ γ δ x, c (γ * δ) x = c γ x * γ • c δ (γ⁻¹ • x)) :
    ∃ b : X →* Lˣ, ∀ γ x, c γ x = (b x)⁻¹ * γ • b (γ⁻¹ • x) := by
  refine exists_monoidHom_eq_inv_mul_smul_of_forall_isPGroup (fun p _ S _ _ x hx ↦ ?_)
    (fun p _ S _ f hf ↦ IsMulCocycle₁.isMulCoboundary₁_of_faithfulSMul (E := L) (f := f) hf) c hc
  -- An element fixed by `S` is a norm from `L` to the fixed field of `S`.
  let F := IntermediateField.fixedField S
  obtain ⟨y, hy⟩ := norm_surjective_of_isAlgClosed_residueField_of_tower R K F L
    ⟨x, (IntermediateField.mem_fixedField_iff _ _).2 fun s hs ↦ by
      simpa [Subgroup.smul_def] using congrArg Units.val (hx ⟨s, hs⟩)⟩
  have hy' : ∏ s : S, s • y = x :=
    (IsGaloisGroup.algebraMap_norm_eq_prod S F y).symm.trans (congrArg (algebraMap F L) hy)
  have hy₀ : y ≠ 0 := by
    rintro rfl
    exact x.ne_zero (by rw [← hy', Finset.prod_eq_zero (Finset.mem_univ 1) (smul_zero _)])
  exact ⟨.mk0 y hy₀, Units.ext (by rw [Units.coe_prod]; exact hy')⟩

end Units

end TauCeti
