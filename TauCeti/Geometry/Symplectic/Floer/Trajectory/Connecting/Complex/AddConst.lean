/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Complex

/-!
# The Floer complex of `H + c(t)`

A Hamiltonian `H` and its sum with a function `c` of time have the same Hamiltonian vector fields.
So they have the same one-periodic orbits (`TauCeti.SymplecticForm.periodicOrbitsIn.addConst`), of
the same degrees (`TauCeti.SymplecticForm.floerDegree_addConst`), and the same Floer
matrix (`TauCeti.SymplecticForm.floerMatrix_submatrix_addConst`), and their Floer
complexes are isomorphic by the map that keeps every loop
(`TauCeti.SymplecticForm.floerComplexAddConstIso`).

Only the action sees `c`. The action functional `𝒜_H = -A`, for `A` the action
`TauCeti.SymplecticForm.hamiltonianAction`, of every orbit falls by exactly `∫₀¹ c`
(`TauCeti.SymplecticForm.hamiltonianAction_addConst`). So the isomorphism carries
the level `b` of the action filtration of Floer homology onto the level `b - ∫₀¹ c`
(`TauCeti.SymplecticForm.map_floerHomologyFiltration_floerComplexAddConstIso`), and spectral
invariants fall by `∫₀¹ c`
(`TauCeti.SymplecticForm.spectralInvariant_homologyMap_floerComplexAddConstIso`).

For regular data, the continuation matrix from `H` to `H + c(t)` is the matrix of the same
bijection `TauCeti.SymplecticForm.periodicOrbitsIn.addConst` of the orbits, see
`TauCeti.Geometry.Symplectic.Floer.Continuation.Matrix.AddConst`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on the action filtration.
* M. Usher, *Spectral numbers in Floer theories*, Compositio Math. 144 (2008), 1581–1592.
-/

public section

noncomputable section

open CategoryTheory Function

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {K : Set V} {c : ℝ → ℝ}
  {J : ℝ → V → AlmostComplexStructure V} {hH : ContDiff ℝ 2 (uncurry H)}
  {hHc : ContDiff ℝ 2 (uncurry fun t x ↦ H t x + c t)}
  [Fintype (ω.periodicOrbitsIn H K)] [Fintype (ω.periodicOrbitsIn (fun t x ↦ H t x + c t) K)]

variable (hD : ω.floerMatrix J K hH * ω.floerMatrix J K hH = 0)
  (hDc : ω.floerMatrix J K hHc * ω.floerMatrix J K hHc = 0)

/-- **The Floer complexes of `H` and of `H + c(t)` are isomorphic**, by the map that keeps every
loop. -/
def floerComplexAddConstIso : floerComplex hD ≅ floerComplex hDc :=
  floerComplexIsoOfEquiv hD hDc (periodicOrbitsIn.addConst c)
    (floerDegree_addConst hH hHc)
    (floerMatrix_submatrix_addConst hH hHc)

/-- The isomorphism from the Floer complex of `H` to that of `H + c(t)` is the one that
`TauCeti.SymplecticForm.floerComplexIsoOfEquiv` attaches to the bijection
`TauCeti.SymplecticForm.periodicOrbitsIn.addConst` of the orbits. So the results on
`TauCeti.SymplecticForm.floerComplexIsoOfEquiv` apply to it, for instance the formula for the
coefficients of the image of a chain. -/
theorem floerComplexAddConstIso_def :
    floerComplexAddConstIso hD hDc = floerComplexIsoOfEquiv hD hDc (periodicOrbitsIn.addConst c)
      (floerDegree_addConst hH hHc) (floerMatrix_submatrix_addConst hH hHc) :=
  (rfl)

/-- The isomorphism from the Floer complex of `H` to that of `H + c(t)` keeps every loop. -/
@[simp]
theorem floerComplexAddConstIso_hom_f_floerComplexBasis (n : ℤ)
    (x : {x : ω.periodicOrbitsIn H K // floerDegree hH x = n}) :
    ((floerComplexAddConstIso hD hDc).hom.f n).hom (floerComplexBasis hD n x) =
      floerComplexBasis hDc n ⟨periodicOrbitsIn.addConst c x, by
        rw [floerDegree_addConst hH hHc, x.property]⟩ :=
  floerComplexIsoOfEquiv_hom_f_floerComplexBasis ..

/-- The isomorphism from the Floer complex of `H + c(t)` to that of `H` keeps every loop. -/
@[simp]
theorem floerComplexAddConstIso_inv_f_floerComplexBasis (n : ℤ)
    (y : {y : ω.periodicOrbitsIn (fun t x ↦ H t x + c t) K // floerDegree hHc y = n}) :
    ((floerComplexAddConstIso hD hDc).inv.f n).hom (floerComplexBasis hDc n y) =
      floerComplexBasis hD n ⟨(periodicOrbitsIn.addConst c).symm y, by
        rw [← floerDegree_addConst hH hHc, Equiv.apply_symm_apply, y.property]⟩ :=
  floerComplexIsoOfEquiv_inv_f_floerComplexBasis ..

/-- **Adding `c(t)` to the Hamiltonian shifts the action filtration of Floer homology by exactly
`-∫₀¹ c`**: the isomorphism that keeps every loop carries the level `b` for `H` onto the level
`b - ∫₀¹ c` for `H + c(t)`. -/
theorem map_floerHomologyFiltration_floerComplexAddConstIso (n : ℤ) (b : ℝ) :
    (floerHomologyFiltration hD n b).map
        (HomologicalComplex.homologyMap (floerComplexAddConstIso hD hDc).hom n).hom =
      floerHomologyFiltration hDc n (b - ∫ t in (0 : ℝ)..1, c t) :=
  map_floerHomologyFiltration_floerComplexIsoOfEquiv hD hDc _ _ _
    (hamiltonianAction_addConst_of_continuous hH.continuous hHc.continuous) n b

/-- **Adding `c(t)` to the Hamiltonian lowers every spectral invariant by exactly `∫₀¹ c`.** -/
theorem spectralInvariant_homologyMap_floerComplexAddConstIso
    {n : ℤ} (σ : (floerComplex hD).homology n) :
    spectralInvariant (floerHomologyFiltration hDc n)
        (HomologicalComplex.homologyMap (floerComplexAddConstIso hD hDc).hom n σ) =
      spectralInvariant (floerHomologyFiltration hD n) σ - (∫ t in (0 : ℝ)..1, c t : ℝ) :=
  spectralInvariant_homologyMap_floerComplexIsoOfEquiv hD hDc _ _ _
    (hamiltonianAction_addConst_of_continuous hH.continuous hHc.continuous) σ

end TauCeti.SymplecticForm
