/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.FamilyOrientation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AsymptoticMap.Fredholm

/-!
# Orienting the linearized Floer operators of the pair of pants

Let `S = ℂ ∖ {0, 1}` be the pair of pants and let `y_q` be loops in a symplectic vector space, one
for each of the ends `q = 0, 1, ∞`. This file orients the determinant lines of the linearized Floer
operators `D_u : W^{1,2}_0(S) → L²(S)` along all maps `u` of the pair of pants asymptotic to the
loops `y_q` at once, continuously in `u`. The operators are those of a perturbation `K` and almost
complex structures `J(z, x)`, smooth on `S`, which are cylindrical far out on every end `q`: there
`K` is `H_q(t) dt` for a Hamiltonian `H_q` of period one in `t`, and `J(z, x)` read in the positive
end chart depends only on `t` and `x`. These assumptions are made throughout the following.

The operator `D_u` depends continuously on `u` in the operator norm
(`TauCeti.Floer.PairOfPantsAsymptoticMap.continuous_floerConformalSobolevOperator`), and it is
Fredholm if moreover `J` is compatible with the symplectic form `ω = Im ⟪·, ·⟫` of a complex inner
product space, the suspended Hamiltonian vector fields of the end Hamiltonians are globally
Lipschitz and the loops `y_q` are nondegenerate one-periodic orbits of the end Hamiltonians
(`TauCeti.Floer.PairOfPantsAsymptoticMap.isFredholm_floerConformalSobolevOperator_and_index_eq`).
The space of the maps `u` is contractible or empty, so in this case there is a continuous
orientation of the determinant lines. Any two are equal or opposite. Such an orientation, for every
choice of orbits at the three ends, is the datum from which Floer pairs of pants are counted with
signs.

No relation is required here between the orientations for different loops `y_q`. Orientations
compatible with the gluing of cylinders to the ends are called coherent.

## Main definitions

* `TauCeti.Floer.PairOfPantsAsymptoticMap.FloerOrientation ω K J y`: the continuous orientations of
  the determinant lines of `D_u`, over the maps `u` asymptotic to the loops `y_q`.

## Main results

* `TauCeti.Floer.PairOfPantsAsymptoticMap.FloerOrientation.nonempty`: an orientation exists when the
  loops `y_q` are nondegenerate orbits, under the assumptions above.
* `TauCeti.Floer.PairOfPantsAsymptoticMap.FloerOrientation.eq_or_eq_neg`: two orientations are equal
  or opposite.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on orientations for surfaces with cylindrical ends.

## Provenance

The type `FloerOrientation` and the proofs that an orientation exists and is unique up to sign are
adapted from the formalization for the cylinder in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.AsymptoticMap.Orientation`.
-/

public section

noncomputable section

open Function Set TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold

namespace TauCeti.Floer.PairOfPantsAsymptoticMap

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {y : Puncture → ℝ → V}

variable (ω K J y) in
/-- A **continuous orientation of the linearized Floer operators of the pair of pants** along the
maps asymptotic to the loops `y_q`: an orientation of the determinant line of
`D_u : W^{1,2}_0(S) → L²(S)` for every such map `u`, varying continuously with `u`. -/
abbrev FloerOrientation : Type _ :=
  DetLineFamilyOrientation fun u : PairOfPantsAsymptoticMap y ↦
    ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u

/-- **There are at most two continuous orientations.** If the perturbation `K` and the structures
`J` are smooth on `S` and cylindrical on the ends, with end Hamiltonians `H_q` of period one in `t`,
then any two continuous orientations of the linearized Floer operators along the maps of the pair
of pants with given asymptotic loops are equal or opposite. -/
theorem FloerOrientation.eq_or_eq_neg
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (o o' : FloerOrientation ω K J y) : o = o' ∨ o = -o' := by
  rcases isEmpty_or_nonempty (PairOfPantsAsymptoticMap y) with h | h
  · exact .inl (DetLineFamilyOrientation.ext fun u ↦ h.elim u)
  · have := contractibleSpace (y := y)
    exact DetLineFamilyOrientation.eq_or_eq_neg
      (continuous_floerConformalSobolevOperator hKH hH hJeq hKs hKt hJ) o o'

end Defs

section Fredholm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
  {L : Puncture → ℝ≥0} {y : Puncture → ℝ → F}

/-- **The linearized Floer operators of the pair of pants can be oriented.** Under the assumptions
of
`TauCeti.Floer.PairOfPantsAsymptoticMap.isFredholm_floerConformalSobolevOperator_and_index_eq`, in
particular for nondegenerate one-periodic orbits `y_q` of the end Hamiltonians, the determinant
lines of the operators `D_u` along the maps asymptotic to the `y_q` have a continuous
orientation. -/
theorem FloerOrientation.nonempty
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hy : ∀ q t, HasDerivAt (y q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hL q) 0 1) (y q 0)) :
    Nonempty (FloerOrientation ω K J y) := by
  rcases isEmpty_or_nonempty (PairOfPantsAsymptoticMap y) with h | h
  · exact ⟨.ofIsDetLineCoherentOn (fun u ↦ h.elim u) (isDetLineCoherentOn_iff.2 fun u ↦ h.elim u)⟩
  · have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
    have hHs (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) :=
      contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q)
        (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2)))
    have := contractibleSpace (y := y)
    exact DetLineFamilyOrientation.nonempty_of_contractibleSpace
      (continuous_floerConformalSobolevOperator hKH hH hJeq hKs hKt hJ) fun u ↦
        (isFredholm_floerConformalSobolevOperator_and_index_eq hω hKH hH hJeq hKs hKt hJ hJc hL hy
          hnd hHs u).1

end Fredholm

end TauCeti.Floer.PairOfPantsAsymptoticMap
