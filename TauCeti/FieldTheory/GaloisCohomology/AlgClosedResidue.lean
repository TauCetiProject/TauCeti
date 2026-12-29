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
public import Mathlib.RingTheory.Norm.Defs
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.FieldTheory.GaloisCohomology.FaithfulHilbert90
import TauCeti.RepresentationTheory.Homological.TateCohomology.LinHom
import TauCeti.RingTheory.DiscreteValuationRing.AlgClosedResidue

/-!
# Galois lattices over a field with surjective norms

Let `L/K` be a finite extension such that the norm from `L` to every intermediate field is
surjective. For a subgroup `S` of `Gal(L/K)`, the elements of `Lˣ` that are fixed by `S` are
therefore norms from `Lˣ`, and Hilbert 90 says that every crossed homomorphism `S → Lˣ` is
principal. By Tate's criterion `Lˣ` is cohomologically trivial, and so is `Hom(X, Lˣ)` for every
`Gal(L/K)`-lattice `X`. If `L/K` is Galois, these are the points in `L` of the tori over `K` that
split over `L`.

The hypothesis holds for every finite Galois extension of the fraction field `K` of a complete
discrete valuation ring with algebraically closed residue field, for example the completion of the
maximal unramified extension of a nonarchimedean local field
(`TauCeti.norm_surjective_of_isAlgClosed_residueField_of_tower`).

## Main results

* `TauCeti.exists_monoidHom_units_eq_inv_mul_smul_of_norm_surjective`: if the norms from `L` to the
  intermediate fields are surjective, every cocycle of `Gal(L/K)` in `Hom(X, Lˣ)` is a coboundary.
* `TauCeti.exists_monoidHom_units_eq_inv_mul_smul_of_isAlgClosed_residueField`: the same over the
  fraction field of a complete discrete valuation ring with algebraically closed residue field.

## References

* J.-P. Serre, *Local Fields*, Chapter IX, §§3–5 (cohomological triviality), and Chapter X, §7
  (fields all of whose finite extensions have surjective norms).
-/

public section

open IsLocalRing Module groupCohomology

namespace TauCeti

universe u

variable {K : Type*} {L X : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [CommGroup X] [Group.FG X] [IsMulTorsionFree X] [MulDistribMulAction Gal(L/K) X]

/-- **Cocycles of homomorphisms from a lattice to the units, for surjective norms.** Let `L/K` be a
finite extension such that the norm from `L` to every intermediate field is surjective, and let `X`
be a finitely generated torsion-free abelian group on which `Gal(L/K)` acts. Then every `1`-cocycle
`c` of `Gal(L/K)` in the homomorphisms `X → Lˣ`, on which the Galois group acts by conjugation, has
the form `c γ = b⁻¹ * γ(b)`. -/
theorem exists_monoidHom_units_eq_inv_mul_smul_of_norm_surjective
    (hN : ∀ F : IntermediateField K L, Function.Surjective (Algebra.norm F : L → F))
    (c : Gal(L/K) → X →* Lˣ) (hc : ∀ γ δ x, c (γ * δ) x = c γ x * γ • c δ (γ⁻¹ • x)) :
    ∃ b : X →* Lˣ, ∀ γ x, c γ x = (b x)⁻¹ * γ • b (γ⁻¹ • x) := by
  refine exists_monoidHom_eq_inv_mul_smul_of_forall_isPGroup (fun p _ S _ _ x hx ↦ ?_)
    (fun p _ S _ f hf ↦ IsMulCocycle₁.isMulCoboundary₁_of_faithfulSMul (E := L) (f := f) hf) c hc
  -- An element fixed by `S` is a norm from `L` to the fixed field of `S`.
  let F := IntermediateField.fixedField S
  obtain ⟨y, hy⟩ := hN F
    ⟨x, (IntermediateField.mem_fixedField_iff _ _).2 fun s hs ↦ by
      simpa [Subgroup.smul_def] using congrArg Units.val (hx ⟨s, hs⟩)⟩
  have hy' : ∏ s : S, s • y = x :=
    (IsGaloisGroup.algebraMap_norm_eq_prod S F y).symm.trans (congrArg (algebraMap F L) hy)
  have hy₀ : y ≠ 0 := by
    rintro rfl
    exact x.ne_zero (by rw [← hy', Finset.prod_eq_zero (Finset.mem_univ 1) (smul_zero _)])
  exact ⟨.mk0 y hy₀, Units.ext (by rw [Units.coe_prod]; exact hy')⟩

/-- **Cocycles of homomorphisms from a lattice to the units.** Let `K` be the fraction field of a
complete discrete valuation ring `R` with algebraically closed residue field, `L/K` a finite Galois
extension, and `X` a finitely generated torsion-free abelian group on which `Gal(L/K)` acts. Then
every `1`-cocycle `c` of `Gal(L/K)` in the homomorphisms `X → Lˣ`, on which the Galois group acts by
conjugation, has the form `c γ = b⁻¹ * γ(b)`. -/
theorem exists_monoidHom_units_eq_inv_mul_smul_of_isAlgClosed_residueField (R : Type*) [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [IsAlgClosed (ResidueField R)] [Algebra R K] [IsFractionRing R K] [IsGalois K L]
    (c : Gal(L/K) → X →* Lˣ) (hc : ∀ γ δ x, c (γ * δ) x = c γ x * γ • c δ (γ⁻¹ • x)) :
    ∃ b : X →* Lˣ, ∀ γ x, c γ x = (b x)⁻¹ * γ • b (γ⁻¹ • x) :=
  exists_monoidHom_units_eq_inv_mul_smul_of_norm_surjective
    (fun F ↦ norm_surjective_of_isAlgClosed_residueField_of_tower R K F L) c hc

end TauCeti
