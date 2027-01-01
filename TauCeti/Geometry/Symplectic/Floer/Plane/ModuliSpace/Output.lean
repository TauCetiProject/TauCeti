/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.OrbitDegree
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Plane.Action
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.FiniteEnergy
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.Rigid.Index
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.FloerPlanes
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Sobolev.Reflection
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Floer planes with an output end

On the plane `ℂ`, fix a perturbation `K` which is `H(t) dt` far out on the end, in the end lift
`φ(s, t) = exp (-2π (s + i t))` of the negative PSS plane, for a one-periodic Hamiltonian `H` on a
symplectic vector space `(V, ω)`, almost complex structures `J(z, x)` which far out on the end are
`J_e(t, x)`, and a compact set `B`. The end is an output: its longitudinal coordinate `s` goes to
`-∞`. This file studies the solutions `u : ℂ → V` in `B` of the Floer equation
`(du - X_K)^{0,1} = 0` whose loops along the end converge to a loop `x`, the planes with output `x`.

The space `TauCeti.SymplecticForm.floerPlaneSpace` reads the end through the lift
`exp (2π (s + i t))` of the positive plane, in which the loops of these solutions converge to
`t ↦ x(-t)` as `s → ∞`. So the planes with output `x` are the elements of
`ω.floerPlaneSpace K J B fun t ↦ x (-t)` (`TauCeti.SymplecticForm.mem_floerPlaneSpace_comp_neg`).

* **The end.** Read in the end lift of the positive plane, `K` and `J` are, far out, the end data
  of the reversed Hamiltonian `-H(-t)` and of `J_e(-t)`, for which the Floer planes in `B` have
  bounded energy (`TauCeti.SymplecticForm.endData_comp_neg_and_exists_forall_mem_floerPlanes`).
* **Energy.** The energy of a plane with output `x` is `-A_H(x) - ∫ R_K(u)`, for `K` of class `C³`
  and `J` of class `C²`, tamed by `ω` on `B`
  (`TauCeti.SymplecticForm.`
  `integrable_and_integral_floerEnergyDensity_eq_of_isFloerPlane_comp_neg`). The orbits of `H` may
  be degenerate. As the energy is nonnegative, a lower bound `-C` on the integrated curvature gives
  `A_H(x) ≤ C` (`TauCeti.SymplecticForm.hamiltonianAction_le_of_isFloerPlane_comp_neg`).
* **Index.** Let `V` be a complex inner product space of dimension `n` with `ω = Im ⟪·, ·⟫`, let the
  orbits of `H` in `B` be nondegenerate, let the suspended Hamiltonian vector field
  `(t, x) ↦ (1, X_{H(t)}(x))` be globally Lipschitz, and let `K` be `C⁴` and `J` be `C³` and
  compatible with `ω`. Then the linearized operator of a plane with output `x` is Fredholm of index
  `n - deg x`, for the degree `TauCeti.SymplecticForm.floerDegree`
  (`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_isFloerPlane_comp_neg`). So `deg x ≤ n` if it
  is surjective (`TauCeti.SymplecticForm.floerDegree_le_finrank_of_isFloerPlane_comp_neg`). For
  smooth `K` and `J`, a plane whose operator on `W^{1,2}` is onto is also onto on `W^{1,q}` for
  `2 ≤ q < ∞`, with a kernel of dimension `n - deg x`
  (`TauCeti.SymplecticForm.surjective_floerConformalW1pOperator_and_finrank_ker_eq`).
* **Finiteness.** Suppose moreover that `K` and `J` are smooth and that the data are regular: the
  linearized operators of all Floer planes in `B`, and of all nonstationary connecting trajectories
  in `B` of `(H, J_e)`, are surjective. Then there are finitely many planes with output `x` if
  `deg x = n` (`TauCeti.SymplecticForm.finite_floerPlaneSpace_of_floerDegree_eq`). No bound on the
  energy is needed, since solutions in `B` have bounded energy. Conversely, solutions of bounded
  energy are asymptotic to orbits
  (`TauCeti.SymplecticForm.exists_isFloerPlane_of_mem_floerPlanes_comp_neg`), and hence regular
  (`TauCeti.SymplecticForm.surjective_floerConformalSobolevOperator_of_mem_floerPlanes_comp_neg`).

These planes are counted by the unit chain of Floer homology for the perturbation `K`, in
`TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Perturbation`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes, their energy identity, their index and their counts.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the finiteness of the moduli spaces for regular data.
-/

public section

open Filter Function MeasureTheory Set Topology
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

/-! ### The energy and the action of the output -/

section Action

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}
  {x : ℝ → V} {u : ℝ × ℝ → V}
  (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
    K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
  (hH : Periodic H 1) (hB : IsCompact B)
  (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
  (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
  (hKs : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
  (hKt : ContDiff ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
  (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))

include hKH hH hB hJt hJeq hKs hKt hJ

/-- **The output end as an input end.** Let `K` be `C³` and equal to `H(t) dt` on the part
`s ≤ -T₀` of the end of the negative plane, for a one-periodic Hamiltonian `H`, and let `J(z, x)` be
`C²`, tamed by `ω` for `x` in the compact set `B`, and equal to `J_e(t, x)` there. Read in the end
lift of the positive plane, beyond the height `T₀`, `K` is `H'(t) dt` and `J` is `J_e(-t)` for the
reversed Hamiltonian `H'(t) = -H(-t)`, which is again one-periodic, and `ω` tames `J_e(-t)` on `B`.
For these data there is a constant `E` such that every Floer plane in `B`, asymptotic to any loop
`y`, has energy at most `E` and loops whose actions for `H'` tend to that of `y`. -/
theorem endData_comp_neg_and_exists_forall_mem_floerPlanes :
    Periodic (fun t x ↦ -H (-t) x) 1 ∧
    (∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = -H (-(positive.endCoord w).im) x • positive.endAngularForm w) ∧
    (∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je (-ζ.2)) ∧
    (∀ t, ∀ v ∈ B, ω.Tames (Je (-t) v)) ∧
    ∃ E : ℝ, ∀ (y : ℝ → V) (u : ℝ × ℝ → V), ω.IsFloerPlane K J B y u →
      u ∈ ω.floerPlanes K J (fun t x ↦ -H (-t) x) B E
        (ω.hamiltonianAction (fun t x ↦ -H (-t) x) y) := by
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hKH' := eq_smul_endAngularForm_positive_of_negative hKH
  have hJeq' (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) :
      J (realChart positive.cylindricalEndLift ζ) = Je (-ζ.2) :=
    apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq hζ
  exact ⟨hH', hKH', hJeq', fun t v hv ↦
    ω.tames_endStructure_of_eq (Je := fun t ↦ Je (-t)) (fun z ↦ hJt z v hv) hJeq' t,
    IsFloerPlane.exists_forall_mem_floerPlanes (H := fun t x ↦ -H (-t) x) (Je := fun t ↦ Je (-t))
      hKH' hH' hB hJt hJeq' hKs hKt hJ⟩

/-- **The energy of a Floer plane with an output end.** Let `K` be `C³` and equal to `H(t) dt` on
the part `s ≤ -T₀` of the end of the negative plane, for a one-periodic Hamiltonian `H`, and let
`J(z, x)` be `C²`, tamed by `ω` for `x` in the compact set `B`, and equal to `J_e(t, x)` there. Then
the energy density of a Floer plane `u` in `B` with output `x` is integrable, and the energy is
`-A_H(x) - ∫ R_K(u)`: minus the action of the output, minus the integrated curvature. The loop `x`
is an orbit of `H`, which may be degenerate. -/
theorem integrable_and_integral_floerEnergyDensity_eq_of_isFloerPlane_comp_neg
    (hu : ω.IsFloerPlane K J B (fun t ↦ x (-t)) u) :
    Integrable (ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∧
      ∫ z, ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
        -ω.hamiltonianAction H x -
          ∫ z, ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hKH' := eq_smul_endAngularForm_positive_of_negative hKH
  have hA := (hu.hasDerivAt_and_tendsto_hamiltonianAction hKH' hH' hB hJt
    (Je := fun t ↦ Je (-t))
    (fun _ hζ ↦ apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq hζ) hKs hKt hJ).2
  rw [ω.hamiltonianAction_comp_neg hH (by simpa using Function.Periodic.comp_neg hu.periodic)] at hA
  simpa using ω.integrable_and_integral_floerEnergyDensity_eq_endSign_mul_sub
    (p := positive) (H := fun t x ↦ -H (-t) x) (T₀ := T₀) (J := fun z ↦ J z (u z))
    (by simpa using hKH') hH' (hKs.of_le (by norm_num)) (hKt.of_le (by norm_num))
    (hu.contDiff_of_contDiff (ℓ := 2) hKs hKt hJ)
    (fun z ↦ hJt z _ (hu.mem z)) hu.isComplexLinearMap (by simpa using hA)

/-- **The action of the output.** Under the assumptions of
`integrable_and_integral_floerEnergyDensity_eq_of_isFloerPlane_comp_neg`, if the integrated
curvature along a Floer plane `u` in `B` is at least `-C`, then the action of the output of `u` is
at most `C`, since the energy of `u` is nonnegative. -/
theorem hamiltonianAction_le_of_isFloerPlane_comp_neg {C : ℝ}
    (hu : ω.IsFloerPlane K J B (fun t ↦ x (-t)) u)
    (hC : -C ≤ ∫ z, ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) :
    ω.hamiltonianAction H x ≤ C := by
  have hen := (integrable_and_integral_floerEnergyDensity_eq_of_isFloerPlane_comp_neg hKH hH hB hJt
    hJeq hKs hKt hJ hu).2
  have hnn : 0 ≤ ∫ z, ω.floerEnergyDensity (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z :=
    integral_nonneg fun z ↦
      ω.floerEnergyDensity_nonneg (hJt z _ (hu.mem z)) (hu.isComplexLinearMap z)
  rw [hen] at hnn
  linarith

end Action

/-! ### Index and finiteness -/

section Complex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F} {B : Set F}
  {L : ℝ≥0}

attribute [local instance] InnerProductSpace.complexToReal

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
    K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
  (hH : Periodic H 1) (hB : IsCompact B)
  (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hJc : ∀ z x, ω.Compatible (J z x))
  {hHs : ContDiff ℝ 2 (uncurry H)} {x : ω.periodicOrbitsIn H B} {u : ℝ × ℝ → F}

include hω hKH hH hB hJeq hnd hJc

/-- **The index of a Floer plane with output `x` is `n - deg x`.** Let `K` be `C⁴` and equal to
`H(t) dt` on the part `s ≤ -T₀` of the end of the negative plane, and let `J(z, x)` be `C³`,
compatible with `ω = Im ⟪·, ·⟫`, and equal to `J_e(t, x)` there. Suppose that `B` is compact, that
the suspended Hamiltonian vector field of `H` is globally Lipschitz (`hL`), and that the
one-periodic orbits of `H` in `B` are nondegenerate. Then the linearized operator on `W^{1,2}` of a
Floer plane in `B` with output `x` is Fredholm of index `dim_ℂ F - deg x`. -/
theorem isFredholm_and_index_eq_of_isFloerPlane_comp_neg
    (hKs : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 3 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hu : ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u) :
    (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).IsFredholm ∧
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).index =
      Module.finrank ℂ F - floerDegree hHs x := by
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hnd' := ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hHs hH
    hnd
  obtain ⟨hH', hKH', hJeq', -, E, hE⟩ := endData_comp_neg_and_exists_forall_mem_floerPlanes hKH hH
    hB (fun z x _ ↦ (hJc z x).tames) hJeq (hKs.of_le (by norm_num)) (hKt.of_le (by norm_num))
    (hJ.of_le (by norm_num))
  obtain ⟨hf, hi⟩ :=
    isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_mem_floerPlanes hω hKH' hH'
      hHs.uncurry_neg_comp_neg hB (Je := fun t ↦ Je (-t)) hJeq' hL' hnd'
      hKs hKt hJ hJc (hE _ _ hu) ((periodicOrbitsIn.continuous x).comp continuous_neg)
      hu.tendstoUniformly.tendsto_at
  have hi := hi.trans (congrArg _
    (orbitConleyZehnderIndex_comp_neg_eq_neg_floerDegree hHs hH hL x (hnd _
      (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x)
      (periodicOrbitsIn.apply_mem x))))
  refine ⟨hf, ?_⟩
  rw [← sub_eq_add_neg] at hi
  exact_mod_cast hi

/-- **The degree of the output of a regular plane.** Under the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_isFloerPlane_comp_neg`, if the linearized
operator of a Floer plane with output `x` is surjective, then its index is nonnegative:
`deg x ≤ dim_ℂ F`. -/
theorem floerDegree_le_finrank_of_isFloerPlane_comp_neg
    (hKs : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 3 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hu : ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u)
    (hsurj : Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    floerDegree hHs x ≤ Module.finrank ℂ F := by
  have h := (isFredholm_and_index_eq_of_isFloerPlane_comp_neg (hHs := hHs) hω hKH hH hB hJeq hL hnd
    hJc hKs hKt hJ hu).2
  rw [ContinuousLinearMap.index_of_surjective _ hsurj] at h
  omega

/-- **Regular planes at every exponent.** In addition to the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_isFloerPlane_comp_neg`, let `K` and `J` be
smooth. If the linearized operator on `W^{1,2}` of a Floer plane in `B` with output `x` is onto,
then for `2 ≤ q < ∞` its linearized operator on `W^{1,q}` is onto, with a kernel of dimension
`dim_ℂ F - deg x`. -/
theorem surjective_floerConformalW1pOperator_and_finrank_ker_eq {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 2 ≤ q) (hqt : q ≠ ∞)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hu : ω.IsFloerPlane K J B (fun t ↦ x.val (-t)) u)
    (hs : Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    Surjective (ω.floerConformalW1pOperator univ cylindricalWeight q
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∧
    FiniteDimensional ℝ (ω.floerConformalW1pOperator univ cylindricalWeight q
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).ker ∧
    (Module.finrank ℝ (ω.floerConformalW1pOperator univ cylindricalWeight q
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).ker : ℤ) =
      Module.finrank ℂ F - floerDegree hHs x := by
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hnd' := ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hHs hH
    hnd
  obtain ⟨hH', hKH', hJeq', hJet, E, hE⟩ := endData_comp_neg_and_exists_forall_mem_floerPlanes hKH
    hH hB (fun z x _ ↦ (hJc z x).tames) hJeq (hKs.of_le (by simp)) (hKt.of_le (by simp))
    (hJ.of_le (by simp))
  obtain ⟨hf, hi⟩ := isFredholm_and_index_eq_of_isFloerPlane_comp_neg (hHs := hHs) hω hKH hH hB
    hJeq hL hnd hJc (hKs.of_le (by simp)) (hKt.of_le (by simp)) (hJ.of_le (by simp)) hu
  obtain ⟨hf', hi'⟩ := isFredholm_floerConformalW1pOperator_and_index_eq_of_mem_floerPlanes hKH' hH'
    hB (Je := fun t ↦ Je (-t)) hJet hJeq' hL' hnd' hKs hKt hJ (hE _ _ hu) hq hqt hf
  have hs' := (surjective_floerConformalW1pOperator_iff_of_mem_floerPlanes hKH' hH'
    hB (Je := fun t ↦ Je (-t)) hJet hJeq' hL' hnd' hKs hKt hJ (hE _ _ hu) hq hqt hf).2 hs
  exact ⟨hs', hf'.finite_ker,
    (ContinuousLinearMap.index_of_surjective _ hs').symm.trans (hi'.trans hi)⟩

variable
  (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
  (hKt : ContDiff ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hreg : ∀ y u, ω.IsFloerPlane K J B y u → Surjective
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
  (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))

include hKs hKt hJ

omit hω in
/-- **Planes of bounded energy are Floer planes asymptotic to a loop.** Every element of
`ω.floerPlanes` in `B` for the reversed Hamiltonian `-H(-t)`, of any energy bound `E` and action
`a`, is a Floer plane in `B` asymptotic to some loop, since a solution of finite energy is
asymptotic to an orbit. -/
theorem exists_isFloerPlane_of_mem_floerPlanes_comp_neg {E a : ℝ}
    (hu : u ∈ ω.floerPlanes K J (fun t x ↦ -H (-t) x) B E a) : ∃ y, ω.IsFloerPlane K J B y u := by
  have hHs := (contDiff_and_periodic_and_compatible_endData_negative hKH hH hJeq hKs hKt hJ hJc).1
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hJt (z x) (_ : x ∈ B) := (hJc z x).tames
  obtain ⟨hH', hKH', hJeq', -⟩ := endData_comp_neg_and_exists_forall_mem_floerPlanes hKH hH
    hB hJt hJeq (hKs.of_le (by simp)) (hKt.of_le (by simp)) (hJ.of_le (by simp))
  obtain ⟨y, -, hy, -⟩ := exists_isFloerPlane_and_tendsto_hamiltonianAction hKH' hH' hB hJt
    (Je := fun t ↦ Je (-t)) hJeq' hL'
    (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL'
      (hHs.of_le (by simp)) hH hnd) hKs hKt hJ (contDiff_one_of_mem_floerPlanes hu)
    (apply_mem_of_mem_floerPlanes hu) (isComplexLinearMap_of_mem_floerPlanes hu)
  exact ⟨y, hy⟩

include hreg

omit hω in
/-- **Planes of bounded energy are regular.** Suppose that the linearized operator on `W^{1,2}` of
every Floer plane in `B` asymptotic to a loop is onto (`hreg`). Then so is that of every element of
`ω.floerPlanes` in `B` for the reversed Hamiltonian `-H(-t)`, of any energy bound `E` and action
`a`, since a solution of finite energy is asymptotic to an orbit. -/
theorem surjective_floerConformalSobolevOperator_of_mem_floerPlanes_comp_neg {E a : ℝ}
    (hu : u ∈ ω.floerPlanes K J (fun t x ↦ -H (-t) x) B E a) :
    Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) := by
  obtain ⟨y, hy⟩ :=
    exists_isFloerPlane_of_mem_floerPlanes_comp_neg hKH hH hB hJeq hL hnd hJc hKs hKt hJ hu
  exact hreg y u hy

include hregEnd

/-- **Rigid Floer planes with a given output are finite in number**, without a bound on the energy.
In addition to the assumptions of
`TauCeti.SymplecticForm.isFredholm_and_index_eq_of_isFloerPlane_comp_neg`, suppose that `K` and `J`
are smooth and that the data are regular: the linearized operator of every Floer plane in `B` is
surjective (`hreg`), and so is that of every nonstationary connecting trajectory in `B` for
`(H, J_e)` (`hregEnd`). If `deg x = dim_ℂ F`, there are only finitely many Floer planes in `B` with
output `x`. So the coefficients of `TauCeti.SymplecticForm.planeUnitChain` are true counts for
regular data. -/
theorem finite_floerPlaneSpace_of_floerDegree_eq
    (hx : floerDegree hHs x = Module.finrank ℂ F) :
    Finite (ω.floerPlaneSpace K J B fun t ↦ x.val (-t)) := by
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hnd' := ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hHs hH
    hnd
  have hJt (z x) (_ : x ∈ B) := (hJc z x).tames
  have hJeper := (contDiff_and_periodic_and_compatible_endData_negative hKH hH hJeq hKs hKt hJ
    hJc).2.2.1
  -- All the planes have energy at most `E`, so they are finite in number by their index.
  obtain ⟨hH', hKH', hJeq', -, E, hE⟩ := endData_comp_neg_and_exists_forall_mem_floerPlanes hKH hH
    hB hJt hJeq (hKs.of_le (by simp)) (hKt.of_le (by simp)) (hJ.of_le (by simp))
  refine ((finite_floerPlanes_of_orbitConleyZehnderIndex_eq hω hKH' hH' hHs.uncurry_neg_comp_neg hB
    (Je := fun t ↦ Je (-t)) hJeq' hL' hnd' hKs hKt hJ hJc (E := E)
    (fun _ _ hu ↦ surjective_floerConformalSobolevOperator_of_mem_floerPlanes_comp_neg hKH hH hB
      hJeq hL hnd hJc hKs hKt hJ hreg hu)
    (fun _ _ _ hv hns ↦ hv.surjective_floerSobolevOperator_of_neg_comp_neg hns hH hJeper hregEnd)
    (x := fun t ↦ x.val (-t)) (fun t ↦ ?_) ?_).preimage
      (f := fun u : C(ℝ × ℝ, F) ↦ (u : ℝ × ℝ → F)) DFunLike.coe_injective.injOn).subset
        fun u hu ↦ ⟨hE _ _ (mem_floerPlaneSpace.1 hu), (mem_floerPlaneSpace.1 hu).tendstoUniformly⟩
  · exact ω.hasDerivAt_comp_neg_of_hasDerivAt_hamiltonianVectorField_neg
      (G := fun y ↦ -H (-t) y) (y := x.val)
      (by simpa only [Pi.neg_def, neg_neg] using periodicOrbitsIn.hasDerivAt x (-t))
  · refine (orbitConleyZehnderIndex_comp_neg_eq_neg_floerDegree hHs hH hL x (hnd _
      (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x)
      (periodicOrbitsIn.apply_mem x))).trans ?_
    rw [hx, Int.cast_natCast]

end Complex

end TauCeti.SymplecticForm
