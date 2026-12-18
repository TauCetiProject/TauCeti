/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Index
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import TauCeti.Geometry.Symplectic.Floer.Plane.Continuation.Index
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Catenation

/-!
# The index of a PSS plane in terms of the Conley–Zehnder index of its orbit

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`). Let `H` be a period-one
Hamiltonian whose suspended vector field is globally Lipschitz and whose one-periodic orbits in a
compact set `K` are nondegenerate, and let `y` be such an orbit. This file proves that the
realization `D_u : W^{1,2}(ℂ, F) → L²(ℂ, F)` of the linearized Floer operator of the positive PSS
plane for `H` (`TauCeti.Floer.PSSPlane.perturbation`), along a map `u` whose end is the orbit `y`,
is Fredholm of index

`ind D_u = n + CZ(H, y)`

(`isFredholm_floerConformalSobolevOperator_and_index_eq_finrank_add_orbitConleyZehnderIndex`, in
the namespace `TauCeti.SymplecticForm`), for the Conley–Zehnder index
`TauCeti.SymplecticForm.orbitConleyZehnderIndex` of `y`. Here the end of `u` is read in the end
lift `φ(s, t) = exp (2π (s + i t))` of the plane: `u ∘ φ = y` beyond a height `T`. The almost
complex structures are the complex structure `i` on the end; over the disc they need only tame `ω`,
be `C³` along `u` and be compatible with `ω` along `u`. The Hamiltonian perturbation may be any
perturbation that is `C²` along `u` and agrees with that of the plane of `H` on the end. This is
the plane counterpart of the index formula of the pair of pants
(`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub`, in the
namespace `TauCeti.SymplecticForm`).

**The end of the plane.** Beyond the height `T`, the map `u ∘ φ` is the stationary cylinder over
the orbit `y`, which solves the Floer equation of the cylinder and has zero energy. So `u` solves
the Floer equation of the plane on the part `‖z‖ > exp (2π (T + 1))` of the end, for every almost
complex structure, and has zero energy there (in the namespace `TauCeti.SymplecticForm`,
`isComplexLinearMap_perturbedFDeriv_of_comp_realChart_cylindricalEndLift_eq` and
`setLIntegral_floerEnergyDensity_eq_zero_of_comp_realChart_cylindricalEndLift_eq`). These are the
hypotheses of the Fredholm theory of PSS planes and of the invariance of their index under the data
over the disc.

**The formula along one map.** Start from the quadratic model plane of `G = (π / 2) ‖y‖²` along
the constant map `0`, whose operator has index `0`
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`) while
its orbit, the origin, has Conley–Zehnder index `-n`
(`TauCeti.orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo`). The interpolating cylinder
`v(s, t) = β(s) y(t)` (`TauCeti.loopInterpolation`) from `0` to `y` need not solve any equation:
the linearized operator `D_v` of the continuation datum from `G` to `H` along it is Fredholm, of
index `CZ(H, y) - CZ(G, 0) = CZ(H, y) + n`
(`TauCeti.SymplecticForm.`
`exists_bound_and_isFredholm_and_index_floerSobolevOperator_loopInterpolation`). Gluing `v`
into the end of the model plane along a long neck adds the indices (in the namespace
`TauCeti.Floer.PSSPlane`,
`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation`), and far
out on the end the datum with the continuation neck is the perturbation of `H`
(`TauCeti.Floer.PSSPlane.continuationPerturbation_of_add_one_le`). The index of a PSS plane does not
see the perturbation over a disc
(`isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_perturbation`, in the namespace
`TauCeti.SymplecticForm`), so along the glued map `w`, whose end is `y`, the operator of the plane
of `H` has index `n + CZ(H, y)`.

**Every map with the end `y`.** The index of a PSS plane depends neither on the map, nor on the
almost complex structure, nor on the perturbation over the disc
(`isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_data`, in the namespace
`TauCeti.SymplecticForm`). Since `u` and `w` agree far out on the end, this carries the formula
from `w` to `u`, the structure `J` and the perturbation `(K_s, K_t)`.

**The negative plane.** On the negative plane, whose end at `∞` is an output end, the operator
along a map whose end is a nondegenerate orbit `y` of `H` has index

`ind D_u = n - CZ(H, y)`

(`isFredholm_floerConformalSobolevOperator_and_index_eq_finrank_sub_orbitConleyZehnderIndex`, in
the namespace `TauCeti.SymplecticForm`). The negative plane given by `H` is the positive plane
given by the reversed Hamiltonian `H∨(t, y) = -H(-t, y)`
(`TauCeti.Floer.PSSPlane.perturbation_negative`), whose end lift is that of the negative plane
after the reflection `z ↦ -z` (`TauCeti.Floer.PSSPlane.cylindricalEndLift_negative`). Read in it,
the end of `u` is the orbit `y∨(t) = y(-t)` of `H∨`. The hypotheses on `H` pass to `H∨`: its
suspension is Lipschitz
(`TauCeti.SymplecticForm.lipschitzWith_timeDependentHamiltonianSuspension_reverse`) and its orbits
in `K` are nondegenerate, being those of `H` run backwards
(`TauCeti.SymplecticForm.isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse`). So the
formula for the positive plane gives the index `n + CZ(H∨, y∨)`, and reversing time changes the
sign of the Conley–Zehnder index (`TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_neg`).

In both planes the end structures are the complex structure `i`. The two indices add up to `2n`.

## Main results

* `isFredholm_floerConformalSobolevOperator_and_index_eq_finrank_add_orbitConleyZehnderIndex`, in
  the namespace `TauCeti.SymplecticForm`: the operator of a positive PSS plane whose end is a
  nondegenerate orbit `y` is Fredholm of index `n + CZ(H, y)`.
* `isFredholm_floerConformalSobolevOperator_and_index_eq_finrank_sub_orbitConleyZehnderIndex`, in
  the namespace `TauCeti.SymplecticForm`: the operator of a negative PSS plane whose end is a
  nondegenerate orbit `y` is Fredholm of index `n - CZ(H, y)`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS planes, their Fredholm theory and their index.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of punctured spheres and the
  additivity of the index.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Chapter 10, on the index of glued Cauchy–Riemann operators.
-/

public section

noncomputable section

open Complex Real Function Set Filter MeasureTheory
open TauCeti.Complex (realChart)
open scoped Topology ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane

/-! ### The index formula -/

section Index

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

attribute [local instance] InnerProductSpace.complexToReal

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The quadratic model Hamiltonian `(π / 2) ‖y‖²` has period one. -/
private theorem periodic_pi_div_two_mul_norm_sq :
    Periodic (fun (_ : ℝ) (y : F) ↦ π / 2 * ‖y‖ ^ 2) 1 :=
  fun _ ↦ rfl

omit [FiniteDimensional ℂ F] in
/-- The quadratic model Hamiltonian `(π / 2) ‖y‖²` is jointly smooth. -/
private theorem contDiff_uncurry_pi_div_two_mul_norm_sq {n : WithTop ℕ∞} :
    ContDiff ℝ n (uncurry fun (_ : ℝ) (y : F) ↦ π / 2 * ‖y‖ ^ 2) :=
  contDiff_uncurry_div_two_mul_norm_sq ℂ contDiff_const

/-- `π` is not a multiple of `2π`, so the origin is a nondegenerate orbit of `(π / 2) ‖y‖²`. -/
private theorem pi_ne_two_pi_mul_intCast : ∀ k : ℤ, π ≠ 2 * π * k :=
  ne_mul_intCast_of_mem_Ioo two_pi_pos (m := 0)
    ⟨by simpa using pi_pos, by simpa using (by linarith [pi_pos] : π < 2 * π)⟩

/-- **The interpolating cylinder from the origin to an orbit.** Let `y` be a nondegenerate
one-periodic orbit of a period-one, jointly `C³` Hamiltonian `H` with globally Lipschitz suspended
vector field. Along the interpolating cylinder `v(s, t) = β(s) y(t)` from `0` to `y`, the
coefficient field of the continuation datum from `(π / 2) ‖y‖²` to `H` with the structure `i`
is bounded, and the realization `D_v : W^{1,2}(ℝ × S¹, F) → L²` of its linearized operator is
Fredholm, of index `CZ(H, y) - CZ(0) = n + CZ(H, y)`. -/
private theorem isFredholm_and_index_loopInterpolation_zero {H : ℝ → F → ℝ} (hH : Periodic H 1)
    (hHs : ContDiff ℝ 3 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension H))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (y t)) t)
    (hyp : Periodic y 1)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow H hL 0 1) (y 0)) :
    (∃ B, ∀ ζ, ‖(imInnerSymplecticForm F).floerJetCoeff
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy (fun _ y ↦ π / 2 * ‖y‖ ^ 2) H)
      (loopInterpolation (fun _ ↦ 0) y) ζ‖ ≤ B) ∧
    ((imInnerSymplecticForm F).floerSobolevOperator 2
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy (fun _ y ↦ π / 2 * ‖y‖ ^ 2) H)
      (loopInterpolation (fun _ ↦ 0) y)).IsFredholm ∧
    (((imInnerSymplecticForm F).floerSobolevOperator 2
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy (fun _ y ↦ π / 2 * ‖y‖ ^ 2) H)
      (loopInterpolation (fun _ ↦ 0) y)).index : ℝ) =
      Module.finrank ℂ F + (imInnerSymplecticForm F).orbitConleyZehnderIndex
        (hHs.of_le (by norm_num)) (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) := by
  have hx₀ (t : ℝ) : HasDerivAt (fun _ : ℝ ↦ (0 : F))
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y : F ↦ π / 2 * ‖y‖ ^ 2) 0) t :=
    hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq (π / 2) t
  obtain ⟨hB, hD, hind⟩ :=
    exists_bound_and_isFredholm_and_index_floerSobolevOperator_loopInterpolation _
      imInnerSymplecticForm_apply (lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq _)
      contDiff_uncurry_pi_div_two_mul_norm_sq periodic_pi_div_two_mul_norm_sq hL hHs hH hx₀
      (fun _ ↦ rfl)
      (isNondegenerateFixedPt_timeDependentHamiltonianFlow_div_two_mul_norm_sq_zero (G := F)
        (lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (π / 2))
        pi_ne_two_pi_mul_intCast) hy hyp hnd
  -- The origin has Conley–Zehnder index `-n`, since `0 < π / 2 < π`.
  have hCZ₀ : (imInnerSymplecticForm F).orbitConleyZehnderIndex
      (contDiff_uncurry_pi_div_two_mul_norm_sq (n := 2))
      (continuous_iff_continuousAt.2 fun t ↦ (hx₀ t).continuousAt) =
        -(Module.finrank ℂ F : ℝ) := by
    rw [orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo (k := 0)
      ⟨by simpa using pi_pos, by simpa using (by linarith [pi_pos] : π / 2 < π)⟩]
    simp
  refine ⟨hB, hD, ?_⟩
  rw [hind, hCZ₀]
  ring

/-- **Continuation necks far out.** Let `w` be a `C³` map of the plane with `w ∘ φ = y` beyond a
height `T ≥ 1`, for a one-periodic orbit `y` in `K` of `H`, whose orbits in `K` are nondegenerate.
Then along `w`, with the complex structure `i`, the operator of the datum with a continuation neck
from `G` to `H` at the height `Λ` has the index of the operator of the plane of `H`: far out on the
end the two data agree. -/
private theorem index_continuationPerturbation_eq_of_comp_realChart_eq {G H : ℝ → F → ℝ}
    (hG : Periodic G 1) (hH : Periodic H 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hHs : ContDiff ℝ 4 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension H))
    {K : Set F} (hK : IsCompact K)
    (hnd : ∀ x : ℝ → F, Periodic x 1 →
      (∀ t, HasDerivAt x ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (x t)) t) →
      (∀ t, x t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        ((imInnerSymplecticForm F).timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K) (Λ : ℝ) {w : ℝ × ℝ → F} (hw : ContDiff ℝ 3 w) {T : ℝ} (hT : 1 ≤ T)
    (hwy : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → w (realChart positive.cylindricalEndLift ζ) = y ζ.2) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.continuationPerturbation G H Λ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.continuationPerturbation G H Λ (equivRealProdCLM.symm z) x I) w).index =
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x I) w).index := by
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  have hHs₂ : ContDiff ℝ 2 (uncurry H) := hHs.of_le (by norm_num)
  -- Beyond the height `T' = max T (Λ + 1)` the map `w` is `y` and the neck lies below.
  set T' := max T (Λ + 1)
  have hwy' (ζ : ℝ × ℝ) (hζ : T' ≤ positive.endSign * ζ.1) :
      w (realChart positive.cylindricalEndLift ζ) = y ζ.2 :=
    hwy ζ ((le_max_left _ _).trans (by rwa [endSign_positive, one_mul] at hζ))
  have hT' : 1 ≤ T' := hT.trans (le_max_left _ _)
  have hneck (v : ℂ) (z : ℝ × ℝ)
      (hz : Real.exp (2 * π * (T' + 1)) < ‖equivRealProdCLM.symm z‖) :
      (fun x ↦ positive.continuationPerturbation G H Λ (equivRealProdCLM.symm z) x v) =
        fun x ↦ positive.perturbation H (equivRealProdCLM.symm z) x v := by
    funext x
    rw [continuationPerturbation_of_add_one_le]
    rw [endSign_positive, one_mul]
    refine le_re_endCoord_positive_of_le_norm ((Real.exp_le_exp.2 ?_).trans hz.le)
    nlinarith [pi_pos, le_max_right T (Λ + 1)]
  exact (isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_perturbation
    (imInnerSymplecticForm F) hH hHs hL hK
    (Jq := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const (fun _ ↦ rfl)
    (fun _ _ _ ↦ hi) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun _ ↦ contDiffAt_const) (fun _ _ ↦ rfl) hw (fun _ _ ↦ hi)
    (fun _ hz ↦ positive.mem_of_comp_realChart_cylindricalEndLift_eq hyK (T := T' + 1)
      (fun ζ hζ ↦ hwy' ζ (by linarith)) hz)
    (fun _ hz ↦ isComplexLinearMap_perturbedFDeriv_of_comp_realChart_cylindricalEndLift_eq hH
      (hHs.of_le (by norm_num)) hy (hw.of_le (by norm_num)) hT' hwy' hz _)
    ((setLIntegral_floerEnergyDensity_eq_zero_of_comp_realChart_cylindricalEndLift_eq hH
      (hHs.of_le (by norm_num)) hy (hw.of_le (by norm_num)) hT' hwy' le_rfl).trans_ne
        ENNReal.zero_ne_top) hnd
    (fun _ ↦ (contDiff_uncurry_continuationPerturbation (p := positive) hG hH hGs hHs₂ _
      1).contDiffAt)
    (fun _ ↦ (contDiff_uncurry_continuationPerturbation (p := positive) hG hH hGs hHs₂ _
      I).contDiffAt)
    (fun z hz ↦ hneck 1 z hz) (fun z hz ↦ hneck I z hz)).2

/-- **The index formula along one map.** For `H` and its orbit `y` as in
`isFredholm_floerConformalSobolevOperator_and_index_eq_finrank_add_orbitConleyZehnderIndex`, there
is a `C³` map `w` of the plane with `w ∘ φ = y` beyond a height `T ≥ 1`, along which the operator
of the positive PSS plane for `H` with the complex structure `i` has index `n + CZ(H, y)`. The map
`w` glues the interpolating cylinder from `0` to `y` into the end of the constant map `0` of the
quadratic model plane of `(π / 2) ‖y‖²`, along a long neck. -/
private theorem exists_index_floerConformalSobolevOperator_eq_finrank_add {H : ℝ → F → ℝ}
    (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension H))
    {K : Set F} (hK : IsCompact K)
    (hnd : ∀ x : ℝ → F, Periodic x 1 →
      (∀ t, HasDerivAt x ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (x t)) t) →
      (∀ t, x t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        ((imInnerSymplecticForm F).timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (y t)) t)
    (hyp : Periodic y 1) (hyK : ∀ t, y t ∈ K) :
    ∃ w : ℝ × ℝ → F, ContDiff ℝ 3 w ∧ ∃ T ≥ 1,
      (∀ ζ : ℝ × ℝ, T ≤ ζ.1 → w (realChart positive.cylindricalEndLift ζ) = y ζ.2) ∧
      (((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x I) w).index : ℝ) =
        Module.finrank ℂ F + (imInnerSymplecticForm F).orbitConleyZehnderIndex
          (hHs.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) := by
  have hHs₂ : ContDiff ℝ 2 (uncurry H) := hHs.of_le (by norm_num)
  have hGp : Periodic (fun (_ : ℝ) (y : F) ↦ π / 2 * ‖y‖ ^ 2) 1 := periodic_pi_div_two_mul_norm_sq
  have hGs₂ : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ π / 2 * ‖y‖ ^ 2) :=
    contDiff_uncurry_pi_div_two_mul_norm_sq
  have hyc : ContDiff ℝ 3 y :=
    contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2) (hHs.of_le (by norm_num)) hy
  have hv : ContDiff ℝ 3 (loopInterpolation (fun _ : ℝ ↦ (0 : F)) y) :=
    contDiff_loopInterpolation contDiff_const hyc
  have h0p : Periodic (fun _ : ℝ ↦ (0 : F)) 1 := fun _ ↦ rfl
  have hvp := periodic_loopInterpolation h0p hyp
  -- The quadratic model plane of `(π / 2) ‖y‖²` along the constant map `0` has index `0`.
  have hD₀ := isFredholm_floerConformalSobolevOperator_positive_div_two_mul_norm_sq (F := F)
    pi_ne_two_pi_mul_intCast
  have hind₀ := index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq (F := F) pi_pos
    (by linarith [pi_pos])
  have hM₀ := memLp_floerConformalJetCoeff_positive_div_two_mul_norm_sq (F := F) π
  obtain ⟨⟨Bv, hvB⟩, hDv, hindv⟩ := isFredholm_and_index_loopInterpolation_zero hH
    (hHs.of_le (by norm_num)) hL hy hyp (hnd y hyp hy hyK)
  -- Glue `v` into the end of the model plane along a long neck, which adds the indices.
  obtain ⟨R, ⟨-, hindw⟩, hR⟩ :=
    ((eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_continuation
      (imInnerSymplecticForm F) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (Je := fun _ ↦ AlmostComplexStructure.ofComplexModule F) (x := fun _ ↦ 0) (u := fun _ ↦ 0)
      hGp hH hGs₂ hHs₂ contDiff_const contDiff_const le_rfl (fun _ _ ↦ rfl) contDiff_const
      (fun _ _ ↦ rfl) (hv.of_le (by norm_num)) hvp
      (fun ⟨_, t⟩ hs ↦ loopInterpolation_of_nonpos _ _ hs t) hvB hM₀ hD₀ hDv).and
      (eventually_ge_atTop 1)).exists
  -- The glued map `w` is `y` beyond the height `2R + 1`.
  have hw : ContDiff ℝ 3
      (preglueEnd (fun _ ↦ 0) (fun _ ↦ 0) (loopInterpolation (fun _ : ℝ ↦ (0 : F)) y) R) :=
    contDiff_preglueEnd contDiff_const h0p contDiff_const hv hvp hR
  have hwy (ζ : ℝ × ℝ) (hζ : 2 * R + 1 ≤ ζ.1) :
      preglueEnd (fun _ ↦ 0) (fun _ ↦ 0) (loopInterpolation (fun _ : ℝ ↦ (0 : F)) y) R
        (realChart positive.cylindricalEndLift ζ) = y ζ.2 := by
    obtain ⟨s, t⟩ := ζ
    dsimp only at hζ
    rw [preglueEnd_realChart_of_add_one_le h0p hvp (by linarith) (by linarith),
      loopInterpolation_of_one_le _ _ (by linarith)]
  -- Far out on the end the datum with the continuation neck is the perturbation of `H`.
  have hindK := index_continuationPerturbation_eq_of_comp_realChart_eq hGp hH hGs₂ hHs hL hK hnd
    hy hyK (2 * R) hw (by linarith) hwy
  refine ⟨_, hw, 2 * R + 1, by linarith, hwy, ?_⟩
  rw [← hindK, hindw, Int.cast_add, hind₀, hindv]
  push_cast
  ring

/-- **The index of a PSS plane is given by the Conley–Zehnder index of its orbit.** Let `F` be a
finite-dimensional complex inner product space of complex dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫`. Let `H` be a period-one, jointly `C⁴` Hamiltonian with globally Lipschitz
suspended vector field, whose one-periodic orbits in a compact set `K` are nondegenerate, and let
`y` be a one-periodic orbit of `H` in `K`. Let `(J, K_s, K_t, u)` be data of the positive PSS plane
that agree on its end with those of the plane of `H` along `y`: `u ∘ φ = y` beyond a height `T` of
the end lift `φ(s, t) = exp (2π (s + i t))`, and on the part `‖w‖ > r` of the plane `J` is the
complex structure `i` and `(K_s, K_t)` is the perturbation of the positive PSS plane given by `H`.
Let `J` tame `ω`, be `C³` along `u` and compatible with `ω` along `u` over the disc `‖w‖ ≤ r`, let
`u` be `C³` and `(K_s, K_t)` be `C²` along `u`. Then the realization
`D_u : W^{1,2}(ℂ, F) → L²(ℂ, F)` of the linearized Floer operator of `(J, K_s, K_t)` along `u` is
Fredholm, of index

`ind D_u = n + CZ(H, y)`.

Neither `u`, nor the structure, nor the perturbation need solve or match anything over the disc.
For the quadratic model `(c / 2) ‖y‖²` with `0 < c < 2π`, whose orbit `0` has index `-n`, this is
the index `0` of
`isFredholm_floerConformalSobolevOperator_and_index_eq_zero_of_end_div_two_mul_norm_sq`. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq_finrank_add_orbitConleyZehnderIndex
    {H : ℝ → F → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension H))
    {K : Set F} (hK : IsCompact K)
    (hnd : ∀ x : ℝ → F, Periodic x 1 →
      (∀ t, HasDerivAt x ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (x t)) t) →
      (∀ t, x t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        ((imInnerSymplecticForm F).timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (y t)) t)
    (hyp : Periodic y 1) (hyK : ∀ t, y t ∈ K)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {r T : ℝ} {u : ℝ × ℝ → F}
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × F ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z, ‖equivRealProdCLM.symm z‖ ≤ r → (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiff ℝ 3 u)
    (hur : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = y ζ.2)
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKsr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      Ks z = fun x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
    (hKtr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      Kt z = fun x ↦ positive.perturbation H (equivRealProdCLM.symm z) x I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      Module.finrank ℂ F + (imInnerSymplecticForm F).orbitConleyZehnderIndex
        (hHs.of_le (by norm_num)) (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) := by
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  obtain ⟨w, hw, Tw, -, hwy, hindw⟩ :=
    exists_index_floerConformalSobolevOperator_eq_finrank_add hH hHs hL hK hnd hy hyp hyK
  -- A common height `T'` beyond which `u ∘ φ` and `w ∘ φ` are `y`, and a common radius `r'`
  -- beyond which `u` and `w` agree, `J` is `i` and `(K_s, K_t)` is the perturbation of `H`.
  set T' := max (max T Tw) 1
  set r' := max r (Real.exp (2 * π * (T' + 1)))
  have hT' : (1 : ℝ) ≤ T' := le_max_right _ _
  have hrr' : r ≤ r' := le_max_left _ _
  have hur' (ζ : ℝ × ℝ) (hζ : T' ≤ ζ.1) : u (realChart positive.cylindricalEndLift ζ) = y ζ.2 :=
    hur ζ (((le_max_left _ _).trans (le_max_left _ _)).trans hζ)
  have hwy' (ζ : ℝ × ℝ) (hζ : T' ≤ ζ.1) : w (realChart positive.cylindricalEndLift ζ) = y ζ.2 :=
    hwy ζ (((le_max_right _ _).trans (le_max_left _ _)).trans hζ)
  have hur'' (ζ : ℝ × ℝ) (hζ : T' ≤ positive.endSign * ζ.1) :
      u (realChart positive.cylindricalEndLift ζ) = y ζ.2 :=
    hur' ζ (by rwa [endSign_positive, one_mul] at hζ)
  have hwu (z : ℝ × ℝ) (hz : r' < ‖equivRealProdCLM.symm z‖) : w z = u z := by
    obtain ⟨ζ, hζ, -, rfl⟩ :=
      positive.exists_realChart_cylindricalEndLift_eq ((le_max_right r _).trans_lt hz)
    rw [endSign_positive, one_mul] at hζ
    rw [hwy' ζ (by linarith), hur' ζ (by linarith)]
  have hJr' (z : ℝ × ℝ) (hz : r' < ‖equivRealProdCLM.symm z‖) :
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F :=
    hJr z (hrr'.trans_lt hz)
  -- `J` is `i` on the end, so it is compatible with `ω` along all of `u`.
  have hJc' (z : ℝ × ℝ) : (imInnerSymplecticForm F).Compatible (J z (u z)) := by
    rcases le_or_gt ‖equivRealProdCLM.symm z‖ r with h | h
    · exact hJc z h
    · rw [hJr z h]
      exact hi
  -- On the end `u ∘ φ` is `y`: there `u` solves the Floer equation of the plane of `H`, has zero
  -- energy and takes values in `K`. So the data `(J, K_s, K_t, u)` are joined over the disc to the
  -- data of the plane of `H` along `w`, with the structure `i`.
  have h := isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_data _ hH hHs hL hK
    (Jq := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const (fun _ ↦ rfl)
    (fun _ _ _ ↦ hi) (J₀ := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun _ _ _ ↦ contDiffAt_const) hJ (fun _ _ ↦ hi.tames) hJt (fun _ _ ↦ rfl) hJr' hu hw hwu
    (fun _ _ _ _ ↦ hi) (fun z _ ↦ hJc' z)
    (fun _ hz ↦ positive.mem_of_comp_realChart_cylindricalEndLift_eq hyK (T := T' + 1)
      (fun ζ hζ ↦ hur'' ζ (by linarith)) ((le_max_right r _).trans_lt hz))
    (fun _ hz ↦ isComplexLinearMap_perturbedFDeriv_of_comp_realChart_cylindricalEndLift_eq hH
      (hHs.of_le (by norm_num)) hy (hu.of_le (by norm_num)) hT' hur''
      ((le_max_right r _).trans_lt hz) _)
    ((setLIntegral_floerEnergyDensity_eq_zero_of_comp_realChart_cylindricalEndLift_eq hH
      (hHs.of_le (by norm_num)) hy (hu.of_le (by norm_num)) hT' hur''
      (le_max_right r _)).trans_ne ENNReal.zero_ne_top) hnd hKs hKt
    (fun z hz ↦ hKsr z (hrr'.trans_lt hz)) (fun z hz ↦ hKtr z (hrr'.trans_lt hz))
  refine ⟨h.1, ?_⟩
  rw [h.2]
  exact hindw

/-- **The index of a negative PSS plane is given by the Conley–Zehnder index of its orbit.** Let
`F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫`. Let `H` be a period-one, jointly `C⁴` Hamiltonian with globally
Lipschitz suspended vector field, whose one-periodic orbits in a compact set `K` are
nondegenerate, and let `y` be a one-periodic orbit of `H` in `K`. Let `(J, K_s, K_t, u)` be data of
the negative PSS plane that agree on its end with those of the negative plane of `H` along `y`:
`u ∘ φ = y` for `s ≤ -T` in the end lift `φ(s, t) = exp (-2π (s + i t))` of the negative plane, and
on the part `‖w‖ > r` of the plane `J` is the complex structure `i` and `(K_s, K_t)` is the
perturbation of the negative PSS plane given by `H`. Let `J` tame `ω`, be `C³` along `u` and
compatible with `ω` along `u` over the disc `‖w‖ ≤ r`, let `u` be `C³` and `(K_s, K_t)` be `C²`
along `u`. Then the realization `D_u : W^{1,2}(ℂ, F) → L²(ℂ, F)` of the linearized Floer
operator of `(J, K_s, K_t)` along `u` is Fredholm, of index

`ind D_u = n - CZ(H, y)`.

The negative plane given by `H` is the positive plane given by the reversed Hamiltonian
`H∨(t, y) = -H(-t, y)` (`TauCeti.Floer.PSSPlane.perturbation_negative`), whose end lift is that of
the negative plane after the reflection `z ↦ -z`
(`TauCeti.Floer.PSSPlane.cylindricalEndLift_negative`), so that along it the end of `u` is the
reversed orbit `y∨(t) = y(-t)` of `H∨`. The suspension of `H∨` is Lipschitz
(`lipschitzWith_timeDependentHamiltonianSuspension_reverse`), and its orbits in `K` are
nondegenerate, being those of `H` run backwards
(`isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse`). So the index is `n + CZ(H∨, y∨)`
by
`isFredholm_floerConformalSobolevOperator_and_index_eq_finrank_add_orbitConleyZehnderIndex`, and
`CZ(H∨, y∨) = -CZ(H, y)` (`orbitConleyZehnderIndex_comp_neg`). The two plane indices add up to
`2n`, the index of the sphere obtained by gluing a positive and a negative plane along `y`. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq_finrank_sub_orbitConleyZehnderIndex
    {H : ℝ → F → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension H))
    {K : Set F} (hK : IsCompact K)
    (hnd : ∀ x : ℝ → F, Periodic x 1 →
      (∀ t, HasDerivAt x ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (x t)) t) →
      (∀ t, x t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        ((imInnerSymplecticForm F).timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (y t)) t)
    (hyp : Periodic y 1) (hyK : ∀ t, y t ∈ K)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {r T : ℝ} {u : ℝ × ℝ → F}
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × F ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z, ‖equivRealProdCLM.symm z‖ ≤ r → (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiff ℝ 3 u)
    (hur : ∀ ζ : ℝ × ℝ, T ≤ -ζ.1 → u (realChart negative.cylindricalEndLift ζ) = y ζ.2)
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKsr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      Ks z = fun x ↦ negative.perturbation H (equivRealProdCLM.symm z) x 1)
    (hKtr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      Kt z = fun x ↦ negative.perturbation H (equivRealProdCLM.symm z) x I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      Module.finrank ℂ F - (imInnerSymplecticForm F).orbitConleyZehnderIndex
        (hHs.of_le (by norm_num)) (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) := by
  -- The reversed Hamiltonian `H∨(t, y) = -H(-t, y)`, for which the negative plane is positive.
  have hH' : Periodic (fun t y ↦ -H (-t) y) 1 := fun t ↦ funext fun x ↦ by
    simp only [neg_add, ← sub_eq_add_neg, hH.sub_eq]
  have hHs' : ContDiff ℝ 4 (uncurry fun t y ↦ -H (-t) y) := hHs.uncurry_neg_comp_neg
  have hL' := (imInnerSymplecticForm F).lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  -- An orbit of `H∨` in `K` is an orbit of `H` in `K` run backwards, so it is nondegenerate.
  have hnd' (x : ℝ → F) (hxp : Periodic x 1)
      (hx : ∀ t, HasDerivAt x
        ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -H (-t) y) (x t)) t)
      (hxK : ∀ t, x t ∈ K) :
      IsNondegenerateFixedPt 𝓘(ℝ, F)
        ((imInnerSymplecticForm F).timeDependentHamiltonianFlow _ hL' 0 1) (x 0) :=
    isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse _ hL hL'
      (hHs.of_le (by norm_num)) hH hxp hx
      (by simpa only [neg_zero] using hnd (fun t ↦ x (-t)) hxp.comp_neg
            (hasDerivAt_comp_neg_of_hasDerivAt_hamiltonianVectorField_reverse _ hx)
            fun t ↦ hxK (-t))
  -- The orbit `y` of `H`, run backwards, is an orbit `y∨` of `H∨`.
  have hy' (t : ℝ) : HasDerivAt (fun t ↦ y (-t))
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun z ↦ -H (-t) z) (y (-t))) t :=
    hasDerivAt_comp_neg_of_hasDerivAt_hamiltonianVectorField_neg _
      (by simpa only [Pi.neg_def, neg_neg] using hy (-t))
  -- Read through the end lift of the positive plane, the end of `u` is `y∨`.
  have hur' (ζ : ℝ × ℝ) (hζ : T ≤ ζ.1) :
      u (realChart positive.cylindricalEndLift ζ) = y (-ζ.2) := by
    obtain ⟨s, t⟩ := ζ
    have hφ : realChart negative.cylindricalEndLift (-s, -t) =
        realChart positive.cylindricalEndLift (s, t) := by
      rw [TauCeti.Complex.realChart_mk, TauCeti.Complex.realChart_mk, cylindricalEndLift_negative]
      congr 2
      push_cast
      ring
    rw [← hφ]
    exact hur (-s, -t) (by simpa using hζ)
  obtain ⟨hD, hind⟩ :=
    isFredholm_floerConformalSobolevOperator_and_index_eq_finrank_add_orbitConleyZehnderIndex hH'
      hHs' hL' hK hnd' hy' hyp.comp_neg (fun t ↦ hyK (-t)) hJ hJt hJr hJc hu hur' hKs hKt
      (fun z hz ↦ by rw [hKsr z hz, perturbation_negative])
      (fun z hz ↦ by rw [hKtr z hz, perturbation_negative])
  -- Reversing time changes the sign of the Conley–Zehnder index.
  have hCZ : (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -H (-t) y)
      (hHs'.of_le (by norm_num)) (continuous_iff_continuousAt.2 fun t ↦ (hy' t).continuousAt) =
      -(imInnerSymplecticForm F).orbitConleyZehnderIndex (hHs.of_le (by norm_num))
        (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) :=
    orbitConleyZehnderIndex_comp_neg _ _ hH _ hyp
  refine ⟨hD, ?_⟩
  rw [hind, hCZ, sub_eq_add_neg]

end Index

end TauCeti.SymplecticForm
