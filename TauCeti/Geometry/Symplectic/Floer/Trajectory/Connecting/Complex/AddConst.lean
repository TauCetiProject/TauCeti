/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Complex

/-!
# The Floer complex of `H + c(t)`

A Hamiltonian `H` and its sum with a function `c` of time have the same Hamiltonian vector fields.
So they have the same one-periodic orbits (`TauCeti.SymplecticForm.periodicOrbitsInAddConst`), of
the same degrees (`TauCeti.SymplecticForm.floerDegree_periodicOrbitsInAddConst`), and the same Floer
matrix (`TauCeti.SymplecticForm.floerMatrix_submatrix_periodicOrbitsInAddConst`), and their Floer
complexes are isomorphic by the map that keeps every loop
(`TauCeti.SymplecticForm.floerComplexAddConstIso`).

Only the action sees `c`. The action functional `𝒜_H = -A`, for `A` the action
`TauCeti.SymplecticForm.hamiltonianAction`, of every orbit falls by exactly `∫₀¹ c`
(`TauCeti.SymplecticForm.hamiltonianAction_periodicOrbitsInAddConst`). So the isomorphism carries
the level `b` of the action filtration of Floer homology onto the level `b - ∫₀¹ c`
(`TauCeti.SymplecticForm.map_floerHomologyFiltration_floerComplexAddConstIso`), and spectral
invariants fall by `∫₀¹ c`
(`TauCeti.SymplecticForm.spectralInvariant_homologyMap_floerComplexAddConstIso`).

That this isomorphism is counted by the continuation cylinders from `H` to `H + c(t)` is proved in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Matrix.AddConst`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on the action filtration.
* M. Usher, *Spectral numbers in Floer theories*, Compositio Math. 144 (2008), 1581–1592.
-/

public section

noncomputable section

open CategoryTheory Function Matrix MeasureTheory Set

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The orbits, their actions and degrees, and the Floer matrix -/

/-- The one-periodic orbits of `H` are those of `H + c(t)`, for a function `c` of time. -/
def periodicOrbitsInAddConst (ω : SymplecticForm V) (H : ℝ → V → ℝ) (c : ℝ → ℝ) (K : Set V) :
    ω.periodicOrbitsIn H K ≃ ω.periodicOrbitsIn (fun t x ↦ H t x + c t) K :=
  Equiv.subtypeEquivRight fun x ↦ by
    simp only [mem_periodicOrbitsIn, hamiltonianVectorField_add_const]

/-- The bijection between the orbits of `H` and of `H + c(t)` keeps the loops. -/
@[simp]
theorem coe_periodicOrbitsInAddConst (ω : SymplecticForm V) (H : ℝ → V → ℝ) (c : ℝ → ℝ) (K : Set V)
    (x : ω.periodicOrbitsIn H K) : (ω.periodicOrbitsInAddConst H c K x : ℝ → V) = x :=
  (rfl)

variable {ω : SymplecticForm V} {H : ℝ → V → ℝ} {K : Set V} {c : ℝ → ℝ}

/-- **Adding `c(t)` to the Hamiltonian lowers the action `𝒜_H = -A` of every orbit by exactly
`∫₀¹ c`.** -/
theorem hamiltonianAction_periodicOrbitsInAddConst (hH : Continuous (uncurry H))
    (hc : IntervalIntegrable c volume 0 1) (x : ω.periodicOrbitsIn H K) :
    ω.hamiltonianAction (fun t x ↦ H t x + c t) (ω.periodicOrbitsInAddConst H c K x) =
      ω.hamiltonianAction H x + ∫ t in (0 : ℝ)..1, c t :=
  ω.hamiltonianAction_add_const (Continuous.intervalIntegrable
    (hH.comp (continuous_id.prodMk (periodicOrbitsIn.continuous x)) :
      Continuous fun t ↦ H t (x.val t)) 0 1) hc

/-- The degree of an orbit is the same for `H + c(t)` as for `H`. -/
theorem floerDegree_periodicOrbitsInAddConst (hH : ContDiff ℝ 2 (uncurry H))
    (hHc : ContDiff ℝ 2 (uncurry fun t x ↦ H t x + c t)) (x : ω.periodicOrbitsIn H K) :
    floerDegree hHc (ω.periodicOrbitsInAddConst H c K x) = floerDegree hH x :=
  floerDegree_eq_of_hamiltonianVectorField_eq hHc hH
    (fun t ↦ ω.hamiltonianVectorField_add_const (H t) (c t)) (coe_periodicOrbitsInAddConst ..)

/-- The Floer matrix of `H + c(t)` is that of `H`, on the same orbits. -/
theorem floerMatrix_submatrix_periodicOrbitsInAddConst {J : ℝ → V → AlmostComplexStructure V}
    (hH : ContDiff ℝ 2 (uncurry H)) (hHc : ContDiff ℝ 2 (uncurry fun t x ↦ H t x + c t)) :
    (ω.floerMatrix J K hHc).submatrix (ω.periodicOrbitsInAddConst H c K)
      (ω.periodicOrbitsInAddConst H c K) = ω.floerMatrix J K hH :=
  Matrix.ext fun _ _ ↦ floerMatrix_apply_eq_of_hamiltonianVectorField_eq hH
    (fun t ↦ ω.hamiltonianVectorField_add_const (H t) (c t)) rfl rfl

/-! ### The Floer complex -/

section Complex

variable {J : ℝ → V → AlmostComplexStructure V} {hH : ContDiff ℝ 2 (uncurry H)}
  {hHc : ContDiff ℝ 2 (uncurry fun t x ↦ H t x + c t)}
  [Fintype (ω.periodicOrbitsIn H K)] [Fintype (ω.periodicOrbitsIn (fun t x ↦ H t x + c t) K)]

/-- The Floer matrix of `H + c(t)` squares to zero if and only if that of `H` does. -/
theorem floerMatrix_add_const_mul_self_eq_zero_iff :
    ω.floerMatrix J K hHc * ω.floerMatrix J K hHc = 0 ↔
      ω.floerMatrix J K hH * ω.floerMatrix J K hH = 0 := by
  rw [← floerMatrix_submatrix_periodicOrbitsInAddConst hH hHc, submatrix_mul_equiv]
  exact (reindexLinearEquiv (ZMod 2) (ZMod 2) (ω.periodicOrbitsInAddConst H c K).symm
    (ω.periodicOrbitsInAddConst H c K).symm).map_eq_zero_iff.symm

variable (hD : ω.floerMatrix J K hH * ω.floerMatrix J K hH = 0)
  (hDc : ω.floerMatrix J K hHc * ω.floerMatrix J K hHc = 0)

/-- **The Floer complexes of `H` and of `H + c(t)` are isomorphic**, by the map that keeps every
loop. -/
def floerComplexAddConstIso : floerComplex hD ≅ floerComplex hDc :=
  floerComplexIsoOfEquiv hD hDc (ω.periodicOrbitsInAddConst H c K)
    (floerDegree_periodicOrbitsInAddConst hH hHc)
    (floerMatrix_submatrix_periodicOrbitsInAddConst hH hHc)

/-- The isomorphism from the Floer complex of `H` to that of `H + c(t)` keeps every loop. -/
@[simp]
theorem floerComplexAddConstIso_hom_f_floerComplexBasis (n : ℤ)
    (x : {x : ω.periodicOrbitsIn H K // floerDegree hH x = n}) :
    ((floerComplexAddConstIso hD hDc).hom.f n).hom (floerComplexBasis hD n x) =
      floerComplexBasis hDc n ⟨ω.periodicOrbitsInAddConst H c K x, by
        rw [floerDegree_periodicOrbitsInAddConst hH hHc, x.property]⟩ :=
  floerComplexIsoOfEquiv_hom_f_floerComplexBasis ..

/-- The isomorphism from the Floer complex of `H + c(t)` to that of `H` keeps every loop. -/
@[simp]
theorem floerComplexAddConstIso_inv_f_floerComplexBasis (n : ℤ)
    (y : {y : ω.periodicOrbitsIn (fun t x ↦ H t x + c t) K // floerDegree hHc y = n}) :
    ((floerComplexAddConstIso hD hDc).inv.f n).hom (floerComplexBasis hDc n y) =
      floerComplexBasis hD n ⟨(ω.periodicOrbitsInAddConst H c K).symm y, by
        rw [← floerDegree_periodicOrbitsInAddConst hH hHc, Equiv.apply_symm_apply, y.property]⟩ :=
  floerComplexIsoOfEquiv_inv_f_floerComplexBasis ..

/-- **Adding `c(t)` to the Hamiltonian shifts the action filtration of Floer homology by exactly
`-∫₀¹ c`**: the isomorphism that keeps every loop carries the level `b` for `H` onto the level
`b - ∫₀¹ c` for `H + c(t)`. -/
theorem map_floerHomologyFiltration_floerComplexAddConstIso (hc : IntervalIntegrable c volume 0 1)
    (n : ℤ) (b : ℝ) :
    (floerHomologyFiltration hD n b).map
        (HomologicalComplex.homologyMap (floerComplexAddConstIso hD hDc).hom n).hom =
      floerHomologyFiltration hDc n (b - ∫ t in (0 : ℝ)..1, c t) :=
  map_floerHomologyFiltration_floerComplexIsoOfEquiv hD hDc _ _ _
    (hamiltonianAction_periodicOrbitsInAddConst hH.continuous hc) n b

/-- **Adding `c(t)` to the Hamiltonian lowers every spectral invariant by exactly `∫₀¹ c`.** -/
theorem spectralInvariant_homologyMap_floerComplexAddConstIso
    (hc : IntervalIntegrable c volume 0 1) {n : ℤ} (σ : (floerComplex hD).homology n) :
    spectralInvariant (floerHomologyFiltration hDc n)
        (HomologicalComplex.homologyMap (floerComplexAddConstIso hD hDc).hom n σ) =
      spectralInvariant (floerHomologyFiltration hD n) σ - (∫ t in (0 : ℝ)..1, c t : ℝ) :=
  spectralInvariant_homologyMap_floerComplexIsoOfEquiv hD hDc _ _ _
    (hamiltonianAction_periodicOrbitsInAddConst hH.continuous hc) σ

end Complex

end TauCeti.SymplecticForm
