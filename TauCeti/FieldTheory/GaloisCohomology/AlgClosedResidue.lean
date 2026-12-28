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
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.FieldTheory.GaloisCohomology.FaithfulHilbert90
import TauCeti.RepresentationTheory.Homological.TateCohomology.LinHom
import TauCeti.RingTheory.DiscreteValuationRing.AlgClosedResidue

/-!
# Galois lattices over a complete field with algebraically closed residue field

Let `K` be the fraction field of a complete discrete valuation ring `R` with algebraically closed
residue field. The completion of the maximal unramified extension of a nonarchimedean local field is
an example.

Every finite extension of `K` is again such a field, so every element of a finite
extension `F/K` is a norm from every finite separable extension of `F`
(`TauCeti.norm_surjective_of_isAlgClosed_residueField_of_tower`). Let `L/K` be a finite Galois
extension. For a subgroup `S` of `Gal(L/K)`, the elements of `Lˣ` that are fixed by `S` are
therefore norms from `Lˣ`, and Hilbert 90 says that every crossed homomorphism `S → Lˣ` is
principal. By Tate's criterion `Lˣ` is cohomologically trivial, and so is `Hom(X, Lˣ)` for every
`Gal(L/K)`-lattice `X`. These are the points in `L` of the tori over `K` that split over `L`.

## Main results

* `TauCeti.exists_monoidHom_units_eq_inv_mul_smul_of_isAlgClosed_residueField`: every cocycle of
  `Gal(L/K)` in `Hom(X, Lˣ)` is a coboundary.

## References

* J.-P. Serre, *Local Fields*, Chapter IX, §§3–5 (cohomological triviality), and Chapter X, §7
  (fields all of whose finite extensions have surjective norms).
-/

public section

open IsLocalRing Module groupCohomology

namespace TauCeti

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
theorem exists_monoidHom_units_eq_inv_mul_smul_of_isAlgClosed_residueField [CommGroup X]
    [Group.FG X] [IsMulTorsionFree X] [MulDistribMulAction Gal(L/K) X] (c : Gal(L/K) → X →* Lˣ)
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

end TauCeti
