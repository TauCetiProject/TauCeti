/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Fredholm
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Continuation.Path
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Invariance

/-!
# Orientation transport on spheres with moving input ends along paths of data and maps

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with
nonzero scales `a i`, and an output end at `∞`; its input ends are charted by
`ψ_i = realChart (z ↦ c i + a i φ₀(z))` and its output end by the positive end chart `φ'_∞`. These
are the domains of the associativity family of the pair-of-pants product. Let `u` be a map on it
into a finite-dimensional symplectic inner product space `(V, ω)`, converging along the ends to
nondegenerate one-periodic orbits, and let `D_u : W^{1,2}_0 → L²` be the realization
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the weight
`TauCeti.Floer.movingEndsWeight c`) of the linearized Floer operator of Floer data
`(J, K_s, K_t)` which beyond `s = 2` in every end chart are the end data: families `J_e i (t)` and
`J_out (t)` of almost complex structures and the datum
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout` of the moving input ends. Orienting the
moduli spaces of such spheres, hence counting them with signs, starts from orientations of the
determinant lines `det (ker D_u) ⊗ (det (coker D_u))^*`, which must be compared for different
choices of the data over the core.

Along a path `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of such data with fixed end data the operators depend
continuously on `μ`
(`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_movingEnds_family`), so
orientations of their determinant lines are transported along the path
(`TauCeti.detLineOrientationTransport`). This file proves, in the namespace
`TauCeti.SymplecticForm`, that the transport depends only on the endpoints of the path
(`detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_congr`), and that transport
around a loop of data is trivial
(`detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_eq_map`). So the
determinant lines are orientable over every loop of data with fixed end data, and the orientation
of one determinant line that transport assigns to an orientation of another does not depend on the
path of data joining them. These are the counterparts for spheres with moving input ends of the
statements in the same namespace for cylinders
(`detLineOrientationTransport_floerSobolevOperator_congr`) and for the pair of pants
(`detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_congr`).

The proof joins the two paths by a homotopy of data relative to the endpoints, whose almost
complex structures run along the path of Cayley coordinates relative to a structure compatible
with `ω` (`TauCeti.Floer.pathAlmostComplex`) and whose Hamiltonians run along the segment
(`TauCeti.Floer.pathHamiltonian`). On the ends both paths are the end data, hence so is every
member of the homotopy, and along `u` its structures stay compatible with `ω`. So every member is
Fredholm, by the Fredholm property on spheres with moving input ends
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_movingEnds`, which needs the
data `C³` with `C⁴` Hamiltonians along `u`), the members depend continuously on the homotopy
parameters, and orientation transport is invariant under such a homotopy
(`TauCeti.detLineOrientationTransport_eq_of_homotopy_of_eq`).

A moduli space of such spheres varies the map as well as the data. Along a path of maps
`u + d(μ, ·)`, where every `d(μ, ·)` vanishes near the ends, so that the maps keep the asymptotics
of `u` but need not solve the Floer equation over the core, transport again depends only on the
endpoints (`detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_fun_add_congr`)
and is trivial around loops
(`detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_fun_add_eq_map`). Moving
the map is moving the data
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`): along
`u + d(μ, ·)` the operator is that along `u` of the data read at the target point moved by
`d(μ, z)`, with `K_t` corrected by `-ω(∂t d(μ, z), ·)`. These moved data are the original data
near the ends, so the statements for paths of data apply to them. They are the counterparts of
`detLineOrientationTransport_floerConformalSobolevOperator_pairOfPants_fun_add_congr` for the pair
of pants.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_congr`: orientation
  transport along a path of data with fixed end data depends only on the data at the endpoints.
* `detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_eq_map`: orientation
  transport around a loop of data with fixed end data is trivial.
* `detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_fun_add_congr`:
  orientation transport along a path of data and maps with fixed end data depends only on the data
  and maps at the endpoints.
* `detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_fun_add_eq_map`:
  orientation transport around a loop of data and maps with fixed end data is trivial.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on orienting the determinant lines of the linearized
  Floer operators through the contractibility of the spaces of data with fixed asymptotics.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory and orientations of the operators of the
  pair-of-pants product and its associativity.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold Topology
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-- **On the ends, the path between two sets of data with the same end data is that end data.**
Let `(J, K_s, K_t)` and `(J', K'_s, K'_t)` be data on a space `Z`, read on the sphere with moving
input ends along a map `ι' : ℝ × ℝ → Z`, for instance the slice `w ↦ (μ, w)` of a family of data.
If beyond `s = 2` in every end chart both read along `ι'` are the same end data, then so is every
member `σ` of the path of data between them (`TauCeti.Floer.pathAlmostComplex`,
`TauCeti.Floer.pathHamiltonian`), read along `ι'`, and `u` solves its Floer equation there when it
solves that of `(J, K_s, K_t)`. -/
private theorem pathAlmostComplex_pathHamiltonian_eq_movingEnds_endData
    {J₀ : AlmostComplexStructure V} (ω : SymplecticForm V) (h₀ : ω.Compatible J₀)
    {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} {Je : ι → ℝ → V → AlmostComplexStructure V}
    {Jout : ℝ → V → AlmostComplexStructure V} {Z : Type*} {ι' : ℝ × ℝ → Z}
    {J J' : Z → V → AlmostComplexStructure V} (hJt : ∀ z y, ω.Tames (J z y))
    (hJt' : ∀ z y, ω.Tames (J' z y)) {Ks Kt Ks' Kt' : Z → V → ℝ} {u : ℝ × ℝ → V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (ι' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) = Je i ζ.2)
    (hJeq' : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J' (ι' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (ι' (positiveEndChart inf ζ)) = Jout ζ.2)
    (hJoutq' : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J' (ι' (positiveEndChart inf ζ)) = Jout ζ.2)
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (ι' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (ι' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hK' : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks' (ι' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt' (ι' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (ι' (positiveEndChart inf ζ)) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (ι' (positiveEndChart inf ζ)) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hKout' : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks' (ι' (positiveEndChart inf ζ)) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt' (ι' (positiveEndChart inf ζ)) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hF : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (ι' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ))
          (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv (fun w ↦ Ks (ι' w)) (fun w ↦ Kt (ι' w)) u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (ι' (positiveEndChart inf ζ)) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv (fun w ↦ Ks (ι' w)) (fun w ↦ Kt (ι' w)) u (positiveEndChart inf ζ) :
        ℝ × ℝ →ₗ[ℝ] V))
    (σ : ℝ) :
    (∀ i (ζ : ℝ × ℝ), 2 < ζ.1 → pathAlmostComplex h₀ hJt hJt'
      (σ, ι' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) = Je i ζ.2) ∧
    (∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      pathAlmostComplex h₀ hJt hJt' (σ, ι' (positiveEndChart inf ζ)) = Jout ζ.2) ∧
    (∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      pathHamiltonian Ks Ks' (σ, ι' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ))
          = (fun y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        pathHamiltonian Kt Kt'
          (σ, ι' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I) ∧
    (∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      pathHamiltonian Ks Ks' (σ, ι' (positiveEndChart inf ζ)) = (fun y ↦
          puncturedSpherePerturbation c a H Hout
            (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        pathHamiltonian Kt Kt' (σ, ι' (positiveEndChart inf ζ)) = fun y ↦
          puncturedSpherePerturbation c a H Hout
            (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I) ∧
    (∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (pathAlmostComplex h₀ hJt hJt'
          (σ, ι' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ))
          (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv (fun w ↦ pathHamiltonian Ks Ks' (σ, ι' w))
          (fun w ↦ pathHamiltonian Kt Kt' (σ, ι' w)) u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V)) ∧
    (∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (pathAlmostComplex h₀ hJt hJt' (σ, ι' (positiveEndChart inf ζ)) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv (fun w ↦ pathHamiltonian Ks Ks' (σ, ι' w))
        (fun w ↦ pathHamiltonian Kt Kt' (σ, ι' w)) u (positiveEndChart inf ζ) :
        ℝ × ℝ →ₗ[ℝ] V)) := by
  -- Where the two sets of data agree, the path between them is their common value.
  have hagree {w : ℝ × ℝ} (hJw : J (ι' w) = J' (ι' w)) (hsw : Ks (ι' w) = Ks' (ι' w))
      (htw : Kt (ι' w) = Kt' (ι' w)) :
      pathAlmostComplex h₀ hJt hJt' (σ, ι' w) = J (ι' w) ∧
        pathHamiltonian Ks Ks' (σ, ι' w) = Ks (ι' w) ∧
          pathHamiltonian Kt Kt' (σ, ι' w) = Kt (ι' w) :=
    ⟨funext fun y ↦ pathAlmostComplex_of_eq h₀ σ (congrFun hJw y), pathHamiltonian_of_eq σ hsw,
      pathHamiltonian_of_eq σ htw⟩
  have hin (i : ι) (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) := hagree
    ((hJeq i ζ hζ).trans (hJeq' i ζ hζ).symm) ((hK i ζ hζ).1.trans (hK' i ζ hζ).1.symm)
    ((hK i ζ hζ).2.trans (hK' i ζ hζ).2.symm)
  have hout (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) := hagree
    ((hJoutq ζ hζ).trans (hJoutq' ζ hζ).symm) ((hKout ζ hζ).1.trans (hKout' ζ hζ).1.symm)
    ((hKout ζ hζ).2.trans (hKout' ζ hζ).2.symm)
  refine ⟨fun i ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, fun i ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, fun i ζ hζ ↦ ?_,
    fun ζ hζ ↦ ?_⟩
  · rw [(hin i ζ hζ).1, hJeq i ζ hζ]
  · rw [(hout ζ hζ).1, hJoutq ζ hζ]
  · rw [(hin i ζ hζ).2.1, (hin i ζ hζ).2.2]
    exact hK i ζ hζ
  · rw [(hout ζ hζ).2.1, (hout ζ hζ).2.2]
    exact hKout ζ hζ
  · obtain ⟨hJz, hs, ht⟩ := hin i ζ hζ
    rw [hJz, ω.perturbedFDeriv_congr u (Ks' := fun w ↦ Ks (ι' w)) (Kt' := fun w ↦ Kt (ι' w)) hs ht]
    exact hF i ζ hζ
  · obtain ⟨hJz, hs, ht⟩ := hout ζ hζ
    rw [hJz, ω.perturbedFDeriv_congr u (Ks' := fun w ↦ Ks (ι' w)) (Kt' := fun w ↦ Kt (ι' w)) hs ht]
    exact hFout ζ hζ

/-- **Orientation transport on spheres with moving input ends depends only on the endpoints of the
path of data.** Let the discs `‖w - c i‖ < ‖a i‖ / 2` be pairwise disjoint and lie in the disc
`‖w‖ ≤ 2 exp (2π)`, with nonzero scales, and let the Hamiltonians `H i`, `Hout` be jointly `C²` of
period one. For each input end `i`, let `x i` be an orbit of `H i` starting at a nondegenerate
fixed point of its time-one map and `J_e i` a `C²` family of almost complex structures compatible
along `x i`; for the output end, let `x_out` and `J_out` be the same data for the Hamiltonian
`H'(t, y) = -Hout(-t, y)` of the output end read in its positive end chart. Let `u` be `C³` on the
sphere minus the centers, with loops in the end charts converging uniformly to the orbits and
slice defects tending uniformly to zero.

Let `μ ↦ (J_{k,μ}, K_{s,k,μ}, K_{t,k,μ})`, `k = 1, 2`, be two paths of Floer data on the sphere
minus the centers with `ω`-tame almost complex structures such that for `μ ∈ [[a₀, b₀]]` the data
are `C³` (with `C⁴` Hamiltonians) jointly in the parameter, the domain point and the target point
along the graph of `u`, are compatible with `ω` along `u`, and beyond `s = 2` in every end chart
are `J_e i (t)`, `J_out (t)` and the components of
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout`, where `u` solves the Floer equation of the
first path. Suppose the two paths have the same data at `μ = a₀` and at `μ = b₀`, and that their
operators `D_u` are continuous in `μ` and Fredholm on `[[a₀, b₀]]`, as orientation transport
requires; the continuity holds by
`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_movingEnds_family` and the
Fredholm property by
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_movingEnds`.
Then transporting an orientation of the determinant line of `D_u` for the data at `a₀` to `b₀`
along the first path, and along the second path, gives the same orientation of the determinant
line of `D_u` for the data at `b₀`, once the determinant lines of the equal operators of the two
paths at `a₀` and at `b₀` are identified by `LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_congr
    (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 2 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 2 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t)))
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {u : ℝ × ℝ → V} {a₀ b₀ : ℝ}
    (hJeq₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J₁ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJeq₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J₂ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J₁ (μ, positiveEndChart inf ζ) = Jout ζ.2)
    (hJoutq₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J₂ (μ, positiveEndChart inf ζ) = Jout ζ.2)
    (hK₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks₁ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt₁ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hK₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks₂ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt₂ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks₁ (μ, positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt₁ (μ, positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hKout₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks₂ (μ, positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt₂ (μ, positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hJ₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 3 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z))
    (hJ₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 3 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z))
    (hKs₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Ks₁) ((μ, z), u z))
    (hKt₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Kt₁) ((μ, z), u z))
    (hKs₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Ks₂) ((μ, z), u z))
    (hKt₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Kt₂) ((μ, z), u z))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hc₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J₁ (μ, z) (u z)))
    (hc₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J₂ (μ, z) (u z)))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3 u z)
    (hF₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₁ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Kt₁ (μ, w)) u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₁ (μ, positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
        (ω.perturbedFDeriv (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Kt₁ (μ, w)) u (positiveEndChart inf ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (x i)
      atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1))
    (hJa : ∀ w, J₁ (a₀, w) = J₂ (a₀, w)) (hKsa : ∀ w, Ks₁ (a₀, w) = Ks₂ (a₀, w))
    (hKta : ∀ w, Kt₁ (a₀, w) = Kt₂ (a₀, w)) (hJb : ∀ w, J₁ (b₀, w) = J₂ (b₀, w))
    (hKsb : ∀ w, Ks₁ (b₀, w) = Ks₂ (b₀, w)) (hKtb : ∀ w, Kt₁ (b₀, w) = Kt₂ (b₀, w))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) u) (uIcc a₀ b₀))
    (hFr₁ : ∀ μ ∈ uIcc a₀ b₀, (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) u).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) u) (uIcc a₀ b₀))
    (hFr₂ : ∀ μ ∈ uIcc a₀ b₀, (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) u).IsFredholm) :
    detLineOrientationTransport a₀ b₀ hT₂ hFr₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb])) ∘
        detLineOrientationTransport a₀ b₀ hT₁ hFr₁ := by
  funext o
  -- The homotopy is taken in Cayley coordinates relative to a structure compatible with `ω`, the
  -- structure of the first path at `a₀` at a point of the output end.
  have h₀ := hc₁ a₀ left_mem_uIcc (positiveEndChart inf (3, 0))
    (equivRealProdCLM_symm_positiveEndChart_inf_ne
      (fun i ↦ (le_add_of_nonneg_right (by positivity)).trans (hout i)) (by norm_num))
  -- Every member `p = (σ, μ)` of the homotopy is the end data on the ends, where `u` solves its
  -- Floer equation, and it is `C³` (with `C⁴` Hamiltonians) along `u`.
  have hdata (p : ℝ × ℝ) (hp : p ∈ uIcc (0 : ℝ) 1 ×ˢ uIcc a₀ b₀) :=
    pathAlmostComplex_pathHamiltonian_eq_movingEnds_endData ω h₀ (ι' := fun w ↦ (p.2, w)) hJt₁
      hJt₂ (hJeq₁ p.2 hp.2) (hJeq₂ p.2 hp.2) (hJoutq₁ p.2 hp.2) (hJoutq₂ p.2 hp.2) (hK₁ p.2 hp.2)
      (hK₂ p.2 hp.2) (hKout₁ p.2 hp.2) (hKout₂ p.2 hp.2) (hF₁ p.2 hp.2) (hFout₁ p.2 hp.2) p.1
  have hJreg (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a₀ b₀) (z : ℝ × ℝ) hz :=
    contDiffAt_pathAlmostComplex_comp_prodAssoc (μ := p.1) h₀ hJt₁ hJt₂
      (hJ₁ p.2 hp z hz) (hJ₂ p.2 hp z hz)
  have hKsreg (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a₀ b₀) (z : ℝ × ℝ) hz :=
    contDiffAt_pathHamiltonian_comp_prodAssoc (μ := p.1) (hKs₁ p.2 hp z hz) (hKs₂ p.2 hp z hz)
  have hKtreg (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a₀ b₀) (z : ℝ × ℝ) hz :=
    contDiffAt_pathHamiltonian_comp_prodAssoc (μ := p.1) (hKt₁ p.2 hp z hz) (hKt₂ p.2 hp z hz)
  refine detLineOrientationTransport_eq_of_homotopy_of_eq (s₀ := 0) (s₁ := 1)
    (H := fun p ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦
        (pathAlmostComplex h₀ hJt₁ hJt₂ (p.1, (p.2, z)) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ pathHamiltonian Ks₁ Ks₂ (p.1, (p.2, z)))
      (fun z ↦ pathHamiltonian Kt₁ Kt₂ (p.1, (p.2, z))) u)
    ?_ ?_ ?_ ?_ ?_ ?_ hT₁ hFr₁ hT₂ hFr₂ _ _ o
  -- The members depend continuously on `p`, as a family with fixed end data.
  · exact ω.continuousOn_floerConformalSobolevOperator_movingEnds_family hH hHs hHout hHouts ha
      hsep hout (fun i ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx i t).continuousAt).continuousOn)
      (fun i ↦ (hJe i).of_le one_le_two)
      (continuous_iff_continuousAt.2 fun t ↦ (hxout t).continuousAt).continuousOn
      (hJout.of_le one_le_two) (J := fun r ↦ pathAlmostComplex h₀ hJt₁ hJt₂ (r.1.1, (r.1.2, r.2)))
      (Ks := fun r ↦ pathHamiltonian Ks₁ Ks₂ (r.1.1, (r.1.2, r.2)))
      (Kt := fun r ↦ pathHamiltonian Kt₁ Kt₂ (r.1.1, (r.1.2, r.2)))
      (fun p hp ↦ (hdata p hp).1) (fun p hp ↦ (hdata p hp).2.1) (fun p hp ↦ (hdata p hp).2.2.1)
      (fun p hp ↦ (hdata p hp).2.2.2.1) (fun p hp z hz ↦ (hJreg p hp.2 z hz).of_le (by norm_num))
      (fun p hp z hz ↦ (hKsreg p hp.2 z hz).of_le (by norm_num))
      (fun p hp z hz ↦ (hKtreg p hp.2 z hz).of_le (by norm_num))
      (fun z hz ↦ (hu z hz).of_le (by norm_num)) (fun p hp ↦ (hdata p hp).2.2.2.2.1)
      (fun p hp ↦ (hdata p hp).2.2.2.2.2) hux hδ huxout hδout
  -- Every member is Fredholm, as data on a sphere with moving input ends.
  · exact fun p hp ↦ isFredholm_floerConformalSobolevOperator_of_movingEnds ω hH hHs hHout hHouts
      ha hsep hout hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx
      (hdata p hp).1 (hdata p hp).2.1 (hdata p hp).2.2.1 (hdata p hp).2.2.2.1
      (fun z hz ↦ (hJreg p hp.2 z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKsreg p hp.2 z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKtreg p hp.2 z hz).comp_prodMap_prodMk_right) hu
      (fun z hz ↦ compatible_pathAlmostComplex h₀ (hc₁ p.2 hp.2 z hz) (hc₂ p.2 hp.2 z hz))
      (hdata p hp).2.2.2.2.1 (hdata p hp).2.2.2.2.2 hux hδ huxout hδout
  · exact fun μ ↦ by simp only [pathAlmostComplex_zero, pathHamiltonian_zero]
  · exact fun μ ↦ by simp only [pathAlmostComplex_one, pathHamiltonian_one]
  · exact fun σ _ ↦ by simp only [pathAlmostComplex_of_eq h₀ _ (congrFun (hJa _) _),
      pathHamiltonian_of_eq _ (hKsa _), pathHamiltonian_of_eq _ (hKta _)]
  · exact fun σ _ ↦ by simp only [pathAlmostComplex_of_eq h₀ _ (congrFun (hJb _) _),
      pathHamiltonian_of_eq _ (hKsb _), pathHamiltonian_of_eq _ (hKtb _)]

/-- **Orientation transport around a loop of data on spheres with moving input ends is trivial.**
Under the hypotheses of
`TauCeti.SymplecticForm.detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_congr`
on a single path `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of data with fixed end data and the same data at
`μ = a₀` and at `μ = b₀`, transporting an orientation of the determinant line of `D_u` from `a₀` to
`b₀` along the path is the identification of the determinant lines of the equal operators at `a₀`
and at `b₀`. So the determinant lines of the operators on spheres with moving input ends are
orientable over every loop of data with fixed end data. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_eq_map
    (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 2 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 2 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t)))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ}
    {u : ℝ × ℝ → V} {a₀ b₀ : ℝ}
    (hJeq : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (μ, positiveEndChart inf ζ) = Jout ζ.2)
    (hK : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (μ, positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (μ, positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hJ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 3 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z))
    (hKs : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Ks) ((μ, z), u z))
    (hKt : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Kt) ((μ, z), u z))
    (hJt : ∀ p y, ω.Tames (J p y))
    (hc : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J (μ, z) (u z)))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3 u z)
    (hF : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (μ, positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
        (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u (positiveEndChart inf ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (x i)
      atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1))
    (hJab : ∀ w, J (a₀, w) = J (b₀, w)) (hKsab : ∀ w, Ks (a₀, w) = Ks (b₀, w))
    (hKtab : ∀ w, Kt (a₀, w) = Kt (b₀, w))
    (hT : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) u) (uIcc a₀ b₀))
    (hFr : ∀ μ ∈ uIcc a₀ b₀, (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) u).IsFredholm) :
    ∀ o, detLineOrientationTransport a₀ b₀ hT hFr o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hKsab, hKtab])) o := by
  intro o
  have ha₀ : a₀ ∈ uIcc a₀ b₀ := left_mem_uIcc
  -- Compare the path with the constant path at the data at `a₀`, along which transport is the
  -- identity: its operator at `μ` is that at `a₀`.
  have hconst (μ : ℝ) :
      ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c)
          (fun z y ↦ (J (a₀, (μ, z).2) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a₀, (μ, z).2)) (fun z ↦ Kt (a₀, (μ, z).2)) u =
        ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c) (fun z y ↦ (J (a₀, z) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a₀, z)) (fun z ↦ Kt (a₀, z)) u := by
    simp only
  have hg : ContDiff ℝ ⊤ fun p : (ℝ × (ℝ × ℝ)) × V ↦ ((a₀, p.1.2), p.2) :=
    (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd
  -- The constant path's data at `(μ, z)` are the data at `(a₀, z)` composed with the map `g` of
  -- `hg`. The empty ascriptions `(e :)` elaborate each composite `F ∘ g` on its own first; the
  -- result then matches the required map `((μ, z), y) ↦ F ((a₀, z), y)` because `Function.comp`
  -- unfolds definitionally.
  have key := detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_congr ω hH hHs
    hHout hHouts ha hsep hout hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx
    (J₂ := fun p ↦ J (a₀, p.2)) (Ks₂ := fun p ↦ Ks (a₀, p.2)) (Kt₂ := fun p ↦ Kt (a₀, p.2))
    hJeq (fun _ _ ↦ hJeq a₀ ha₀) hJoutq (fun _ _ ↦ hJoutq a₀ ha₀) hK (fun _ _ ↦ hK a₀ ha₀) hKout
    (fun _ _ ↦ hKout a₀ ha₀) hJ
    (fun μ _ z hz ↦ ((hJ a₀ ha₀ z hz).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :)) hKs hKt
    (fun μ _ z hz ↦ ((hKs a₀ ha₀ z hz).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    (fun μ _ z hz ↦ ((hKt a₀ ha₀ z hz).comp ((μ, z), u z) (hg.of_le le_top).contDiffAt :))
    hJt (fun p ↦ hJt (a₀, p.2)) hc (fun _ _ ↦ hc a₀ ha₀) hu hF hFout hux hδ huxout hδout
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun w ↦ (hJab w).symm) (fun w ↦ (hKsab w).symm)
    (fun w ↦ (hKtab w).symm) hT hFr (continuousOn_const.congr fun μ _ ↦ hconst μ)
    (fun μ _ ↦ by rw [hconst μ]; exact hFr a₀ ha₀)
  have := congrFun key o
  rw [Function.comp_apply, Function.comp_apply, detLineOrientationTransport_eq_map_of_forall_eq _ _
    fun μ _ ↦ (hconst μ).trans (hconst a₀).symm] at this
  rw [← (Equiv.symm_apply_eq _).2 this, Module.Ray.map_symm, LinearMap.detLineCongrOfEq_symm]
  simp only [LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq]

/-! ### Paths of data and maps -/

omit [FiniteDimensional ℝ V] in
/-- Where a family `d` of maps vanishes near `w` at the parameter `μ`, the data `(J, K_s, K_t)`
read at the target point moved by `d(μ, w)`, with `K_t` corrected by `-ω(∂t d(μ, w), ·)`, are the
original data at `(μ, w)`. -/
private theorem moved_eq_of_eventuallyEq_zero (ω : SymplecticForm V)
    (J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V) (Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ)
    {d : ℝ × (ℝ × ℝ) → V} {μ : ℝ} {w : ℝ × ℝ} (hd : (fun w' ↦ d (μ, w')) =ᶠ[𝓝 w] 0) :
    (fun y ↦ J (μ, w) (y + d (μ, w))) = J (μ, w) ∧
      (fun y ↦ Ks (μ, w) (y + d (μ, w))) = Ks (μ, w) ∧
      (fun y ↦ Kt (μ, w) (y + d (μ, w)) -
        ω (fderiv ℝ (fun w' ↦ d (μ, w')) w stdComplexLineImag) y) = Kt (μ, w) := by
  have h₀ : d (μ, w) = 0 := hd.eq_of_nhds
  have h₁ : fderiv ℝ (fun w' ↦ d (μ, w')) w = 0 := by
    rw [hd.fderiv_eq, Pi.zero_def, fderiv_const_apply]
  refine ⟨funext fun y ↦ ?_, funext fun y ↦ ?_, funext fun y ↦ ?_⟩ <;> simp [h₀, h₁]

/-- Where a family `d` of maps vanishes near `w` at the parameter `μ`, a map `u` solving the Floer
equation of the data `(J, K_s, K_t)` at `(μ, w)` solves that of the data read at the target point
moved by `d(μ, ·)`, with `K_t` corrected by `-ω(∂t d(μ, ·), ·)`, at the moved point `u w + d(μ, w)`.
-/
private theorem isComplexLinearMap_moved (ω : SymplecticForm V)
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ}
    {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V} {μ : ℝ} {w : ℝ × ℝ}
    (hd : (fun w' ↦ d (μ, w')) =ᶠ[𝓝 w] 0)
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (μ, w) (u w))
      (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u w : ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (μ, w) (u w + d (μ, w)))
      (ω.perturbedFDeriv (fun w y ↦ Ks (μ, w) (y + d (μ, w)))
        (fun w y ↦ Kt (μ, w) (y + d (μ, w)) -
          ω (fderiv ℝ (fun w' ↦ d (μ, w')) w stdComplexLineImag) y) u w : ℝ × ℝ →ₗ[ℝ] V) := by
  have hmv := moved_eq_of_eventuallyEq_zero ω J Ks Kt hd
  have h₀ : d (μ, w) = 0 := hd.eq_of_nhds
  rw [h₀, add_zero,
    ω.perturbedFDeriv_congr u (Ks' := fun w ↦ Ks (μ, w)) (Kt' := fun w ↦ Kt (μ, w)) hmv.2.1
      hmv.2.2]
  exact hF

/-- **Moving the maps of a path on a sphere with moving input ends is moving its data.** Let
`μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` be a path of data on the sphere minus the centers and `d` a family of
maps, jointly `C⁵`, with every `d(μ, ·)` vanishing near every point beyond `s = 2` of every end.
Along `u`, the data read at the target point moved by `d(μ, z)`, with `K_t` corrected by
`-ω(∂t d(μ, z), ·)`, have the operators of the original data along `u + d(μ, ·)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`). Beyond `s = 2`
on every end they are the original data, hence the end data. They are `C³` (with `C⁴` Hamiltonians)
and compatible with `ω` along `u` when the original data are along `u + d(μ, ·)`. These are the
hypotheses of `detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_congr` on the
moved path. -/
private theorem movingEnds_moved (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ}
    {Hout : ℝ → V → ℝ} {Je : ι → ℝ → V → AlmostComplexStructure V}
    {Jout : ℝ → V → AlmostComplexStructure V} {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ} {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V} {I : Set ℝ}
    (hJeq : ∀ μ ∈ I, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ μ ∈ I, ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (μ, positiveEndChart inf ζ) = Jout ζ.2)
    (hK : ∀ μ ∈ I, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ μ ∈ I, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (μ, positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (μ, positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hd : ∀ μ ∈ I, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 5 d (μ, z))
    (hd₀ : ∀ μ ∈ I, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      (fun w ↦ d (μ, w)) =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] 0)
    (hd₀out : ∀ μ ∈ I, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      (fun w ↦ d (μ, w)) =ᶠ[𝓝 (positiveEndChart inf ζ)] 0)
    (hJ : ∀ μ ∈ I, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 3 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d (μ, z)))
    (hKs : ∀ μ ∈ I, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Ks) ((μ, z), u z + d (μ, z)))
    (hKt : ∀ μ ∈ I, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Kt) ((μ, z), u z + d (μ, z)))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3 u z) :
    (∀ μ ∈ I, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      (fun y ↦ J (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (y + d (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ))) = Je i ζ.2) ∧
    (∀ μ ∈ I, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      (fun y ↦ J (μ, positiveEndChart inf ζ) (y + d (μ, positiveEndChart inf ζ))) = Jout ζ.2) ∧
    (∀ μ ∈ I, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      (fun y ↦ Ks (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (y + d (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ))) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        (fun y ↦ Kt (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (y + d (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) -
          ω (fderiv ℝ (fun w ↦ d (μ, w))
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) stdComplexLineImag) y) =
          fun y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I) ∧
    (∀ μ ∈ I, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      (fun y ↦ Ks (μ, positiveEndChart inf ζ) (y + d (μ, positiveEndChart inf ζ))) = (fun y ↦
          puncturedSpherePerturbation c a H Hout
            (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        (fun y ↦ Kt (μ, positiveEndChart inf ζ) (y + d (μ, positiveEndChart inf ζ)) -
          ω (fderiv ℝ (fun w ↦ d (μ, w)) (positiveEndChart inf ζ) stdComplexLineImag) y) =
          fun y ↦ puncturedSpherePerturbation c a H Hout
            (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I) ∧
    (∀ μ ∈ I, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 3 (fun p : (ℝ × (ℝ × ℝ)) × V ↦
        (J p.1 (p.2 + d p.1)).toLinearMap.toContinuousLinearMap) ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry fun p y ↦ Ks p (y + d p)) ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry fun p y ↦ Kt p (y + d p) -
        ω (fderiv ℝ (fun w ↦ d (p.1, w)) p.2 stdComplexLineImag) y) ((μ, z), u z)) ∧
    (∀ μ ∈ I, ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) (fun w ↦ u w + d (μ, w)) =
      ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)
        (fun z y ↦ (J (μ, z) (y + d (μ, z))).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ Ks (μ, z) (y + d (μ, z)))
        (fun z y ↦ Kt (μ, z) (y + d (μ, z)) -
          ω (fderiv ℝ (fun w ↦ d (μ, w)) z stdComplexLineImag) y) u) := by
  have hmv {μ : ℝ} {w : ℝ × ℝ} (hw : (fun w' ↦ d (μ, w')) =ᶠ[𝓝 w] 0) :=
    moved_eq_of_eventuallyEq_zero ω J Ks Kt hw
  refine ⟨fun μ hμ i ζ hζ ↦ ?_, fun μ hμ ζ hζ ↦ ?_, fun μ hμ i ζ hζ ↦ ?_, fun μ hμ ζ hζ ↦ ?_,
    fun μ hμ z hz ↦ ?_, fun μ hμ z hz ↦ ?_, fun μ hμ z hz ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [(hmv (hd₀ μ hμ i ζ hζ)).1, hJeq μ hμ i ζ hζ]
  · rw [(hmv (hd₀out μ hμ ζ hζ)).1, hJoutq μ hμ ζ hζ]
  · rw [(hmv (hd₀ μ hμ i ζ hζ)).2.1, (hmv (hd₀ μ hμ i ζ hζ)).2.2]
    exact hK μ hμ i ζ hζ
  · rw [(hmv (hd₀out μ hμ ζ hζ)).2.1, (hmv (hd₀out μ hμ ζ hζ)).2.2]
    exact hKout μ hμ ζ hζ
  · exact ContDiffAt.comp_prodMk_add (g := fun p : (ℝ × (ℝ × ℝ)) × V ↦
      (J p.1 p.2).toLinearMap.toContinuousLinearMap) (hJ μ hμ z hz)
      ((hd μ hμ z hz).of_le (by norm_num))
  · exact ContDiffAt.comp_prodMk_add (g := uncurry Ks) (hKs μ hμ z hz)
      ((hd μ hμ z hz).of_le (by norm_num))
  · exact (ContDiffAt.comp_prodMk_add (g := uncurry Kt) (hKt μ hμ z hz)
      ((hd μ hμ z hz).of_le (by norm_num))).sub
      (ω.contDiffAt_apply_clm_apply stdComplexLineImag (u z)
        ((hd μ hμ z hz).fderiv_slice (m := 4) (by norm_num)))
  · -- Along `u + d(μ, ·)` the operator is that of the moved data along `u`.
    refine ω.floerConformalSobolevOperator_fun_add_eq_comp_add_right
      (isWeight_movingEndsWeight c).isOpen.measurableSet _ _ _
      (fun z hz ↦ (hu z hz).differentiableAt (by norm_num))
      (fun z hz ↦ ((hd μ hμ z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by norm_num)) fun z hz ↦ ?_
    exact ((((hKt μ hμ z hz).comp (u z + d (μ, z))
      (contDiffAt_const.prodMk contDiffAt_id)).eventually (by simp)).mono
        fun y hy ↦ hy.differentiableAt (by norm_num))

/-- **Orientation transport on spheres with moving input ends depends only on the endpoints of the
path of data and maps.** Let the centers, scales, end Hamiltonians, orbits and end structures be
as in `detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_congr`, and let `u` be
`C³` on the sphere minus the centers, with loops in the end charts converging uniformly to the
orbits and slice defects tending uniformly to zero.

Let `μ ↦ (J_{k,μ}, K_{s,k,μ}, K_{t,k,μ})`, `k = 1, 2`, be two paths of Floer data on the sphere
minus the centers with `ω`-tame almost complex structures which for `μ ∈ [[a₀, b₀]]` are, beyond
`s = 2` in every end chart, `J_e i (t)`, `J_out (t)` and the components of
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout`, where `u` solves the Floer equation of the
first path. Let `d_k` be two families of maps, jointly `C⁵` in `(μ, z)` off the centers, with every
`d_k(μ, ·)` vanishing near every point beyond `s = 2` of every end, and consider the paths of maps
`u + d_k(μ, ·)`, which need not solve the Floer equation over the core. Suppose that along them the
data are `C³` (with `C⁴` Hamiltonians) jointly in the parameter, the domain point and the target
point, and compatible with `ω`, that the two paths have the same data and the same maps at
`μ = a₀` and at `μ = b₀`, and that the operators `D_{u + d_k(μ, ·)}` of the paths are continuous in
`μ` and Fredholm on `[[a₀, b₀]]`. Then transporting an orientation of the determinant line of the
operator at `a₀` to `b₀` along the first path, and along the second path, gives the same
orientation of the determinant line of the operator at `b₀`, once the determinant lines of the
equal operators of the two paths at `a₀` and at `b₀` are identified by
`LinearMap.detLineCongrOfEq`.

Moving the map is moving the data
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_comp_add_right`): along
`u + d(μ, ·)` the operator is that along `u` of the data read at the target point moved by
`d(μ, z)`, with `K_t` corrected by `-ω(∂t d(μ, z), ·)`. So this is the statement along `u` for the
two moved paths of data. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_fun_add_congr
    (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 2 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 2 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t)))
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V}
    {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → V → ℝ} {u : ℝ × ℝ → V} {d₁ d₂ : ℝ × (ℝ × ℝ) → V}
    {a₀ b₀ : ℝ}
    (hJeq₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J₁ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJeq₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J₂ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J₁ (μ, positiveEndChart inf ζ) = Jout ζ.2)
    (hJoutq₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J₂ (μ, positiveEndChart inf ζ) = Jout ζ.2)
    (hK₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks₁ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt₁ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hK₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks₂ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt₂ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks₁ (μ, positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt₁ (μ, positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hKout₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks₂ (μ, positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt₂ (μ, positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hd₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 5 d₁ (μ, z))
    (hd₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 5 d₂ (μ, z))
    (hd₁₀ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      (fun w ↦ d₁ (μ, w)) =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] 0)
    (hd₂₀ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      (fun w ↦ d₂ (μ, w)) =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] 0)
    (hd₁₀out : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      (fun w ↦ d₁ (μ, w)) =ᶠ[𝓝 (positiveEndChart inf ζ)] 0)
    (hd₂₀out : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      (fun w ↦ d₂ (μ, w)) =ᶠ[𝓝 (positiveEndChart inf ζ)] 0)
    (hJ₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 3 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d₁ (μ, z)))
    (hJ₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 3 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d₂ (μ, z)))
    (hKs₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Ks₁) ((μ, z), u z + d₁ (μ, z)))
    (hKt₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Kt₁) ((μ, z), u z + d₁ (μ, z)))
    (hKs₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Ks₂) ((μ, z), u z + d₂ (μ, z)))
    (hKt₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Kt₂) ((μ, z), u z + d₂ (μ, z)))
    (hJt₁ : ∀ p y, ω.Tames (J₁ p y)) (hJt₂ : ∀ p y, ω.Tames (J₂ p y))
    (hc₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J₁ (μ, z) (u z + d₁ (μ, z))))
    (hc₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J₂ (μ, z) (u z + d₂ (μ, z))))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3 u z)
    (hF₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₁ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Kt₁ (μ, w)) u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₁ (μ, positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
        (ω.perturbedFDeriv (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Kt₁ (μ, w)) u (positiveEndChart inf ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (x i)
      atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1))
    (hJa : ∀ w, J₁ (a₀, w) = J₂ (a₀, w)) (hKsa : ∀ w, Ks₁ (a₀, w) = Ks₂ (a₀, w))
    (hKta : ∀ w, Kt₁ (a₀, w) = Kt₂ (a₀, w)) (hda : ∀ w, d₁ (a₀, w) = d₂ (a₀, w))
    (hJb : ∀ w, J₁ (b₀, w) = J₂ (b₀, w)) (hKsb : ∀ w, Ks₁ (b₀, w) = Ks₂ (b₀, w))
    (hKtb : ∀ w, Kt₁ (b₀, w) = Kt₂ (b₀, w)) (hdb : ∀ w, d₁ (b₀, w) = d₂ (b₀, w))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) fun w ↦ u w + d₁ (μ, w)) (uIcc a₀ b₀))
    (hFr₁ : ∀ μ ∈ uIcc a₀ b₀, (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₁ (μ, z)) (fun z ↦ Kt₁ (μ, z)) fun w ↦ u w + d₁ (μ, w)).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) fun w ↦ u w + d₂ (μ, w)) (uIcc a₀ b₀))
    (hFr₂ : ∀ μ ∈ uIcc a₀ b₀, (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks₂ (μ, z)) (fun z ↦ Kt₂ (μ, z)) fun w ↦ u w + d₂ (μ, w)).IsFredholm) :
    detLineOrientationTransport a₀ b₀ hT₂ hFr₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta, hda])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb, hdb])) ∘
        detLineOrientationTransport a₀ b₀ hT₁ hFr₁ := by
  obtain ⟨hJeq₁', hJoutq₁', hK₁', hKout₁', hJ₁', hKs₁', hKt₁', heq₁⟩ :=
    movingEnds_moved ω hJeq₁ hJoutq₁ hK₁ hKout₁ hd₁ hd₁₀ hd₁₀out hJ₁ hKs₁ hKt₁ hu
  obtain ⟨hJeq₂', hJoutq₂', hK₂', hKout₂', hJ₂', hKs₂', hKt₂', heq₂⟩ :=
    movingEnds_moved ω hJeq₂ hJoutq₂ hK₂ hKout₂ hd₂ hd₂₀ hd₂₀out hJ₂ hKs₂ hKt₂ hu
  -- Along `u`, transport along the two moved paths of data agrees.
  have key := detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_congr ω hH hHs
    hHout hHouts ha hsep hout hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx
    (J₁ := fun p y ↦ J₁ p (y + d₁ p)) (J₂ := fun p y ↦ J₂ p (y + d₂ p))
    (Ks₁ := fun p y ↦ Ks₁ p (y + d₁ p))
    (Kt₁ := fun p y ↦ Kt₁ p (y + d₁ p) -
      ω (fderiv ℝ (fun w ↦ d₁ (p.1, w)) p.2 stdComplexLineImag) y)
    (Ks₂ := fun p y ↦ Ks₂ p (y + d₂ p))
    (Kt₂ := fun p y ↦ Kt₂ p (y + d₂ p) -
      ω (fderiv ℝ (fun w ↦ d₂ (p.1, w)) p.2 stdComplexLineImag) y)
    hJeq₁' hJeq₂' hJoutq₁' hJoutq₂' hK₁' hK₂' hKout₁' hKout₂' hJ₁' hJ₂' hKs₁' hKt₁' hKs₂' hKt₂'
    (fun p y ↦ hJt₁ p _) (fun p y ↦ hJt₂ p _) hc₁ hc₂ hu
    (fun μ hμ i ζ hζ ↦ isComplexLinearMap_moved ω (hd₁₀ μ hμ i ζ hζ) (hF₁ μ hμ i ζ hζ))
    (fun μ hμ ζ hζ ↦ isComplexLinearMap_moved ω (hd₁₀out μ hμ ζ hζ) (hFout₁ μ hμ ζ hζ))
    hux hδ huxout hδout (fun w ↦ by simp only [hJa, hda]) (fun w ↦ by simp only [hKsa, hda])
    (fun w ↦ by simp only [hKta, hda]) (fun w ↦ by simp only [hJb, hdb])
    (fun w ↦ by simp only [hKsb, hdb]) (fun w ↦ by simp only [hKtb, hdb])
    (hT₁.congr fun μ hμ ↦ (heq₁ μ hμ).symm) (fun μ hμ ↦ heq₁ μ hμ ▸ hFr₁ μ hμ)
    (hT₂.congr fun μ hμ ↦ (heq₂ μ hμ).symm) (fun μ hμ ↦ heq₂ μ hμ ▸ hFr₂ μ hμ)
  -- Transport along each path of maps is transport along its moved path of data.
  funext o
  have h₂ := detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn heq₂ hT₂ hFr₂
    (hT₂.congr fun μ hμ ↦ (heq₂ μ hμ).symm) (fun μ hμ ↦ heq₂ μ hμ ▸ hFr₂ μ hμ)
    (Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta, hda])) o)
  have h₁ := congrFun key (Module.Ray.map
    (LinearMap.detLineCongrOfEq (congrArg _ (heq₁ a₀ left_mem_uIcc))) o)
  rw [Function.comp_apply, Function.comp_apply,
    detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn heq₁ hT₁ hFr₁] at h₁
  simp only [LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq] at h₁ h₂
  rw [h₂] at h₁
  apply (Module.Ray.map
    (LinearMap.detLineCongrOfEq (congrArg _ (heq₂ b₀ right_mem_uIcc)))).injective
  simp only [Function.comp_apply, h₁, LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq]

/-- **Orientation transport around a loop of data and maps on spheres with moving input ends is
trivial.** Under the hypotheses of
`detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_fun_add_congr` on a single
path of data `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` and maps `μ ↦ u + d(μ, ·)`, with the same data and the
same map at `μ = a₀` and at `μ = b₀`, transporting an orientation of the determinant line of the
operator at `a₀` to `b₀` along the path is the identification of the determinant lines of the
equal operators at `a₀` and at `b₀`. So the determinant lines of the operators on spheres with
moving input ends are orientable over every loop of data and maps with fixed end data. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_fun_add_eq_map
    (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 2 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 2 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t)))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ}
    {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V} {a₀ b₀ : ℝ}
    (hJeq : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (μ, positiveEndChart inf ζ) = Jout ζ.2)
    (hK : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (μ, positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (μ, positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hd : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 5 d (μ, z))
    (hd₀ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      (fun w ↦ d (μ, w)) =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] 0)
    (hd₀out : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      (fun w ↦ d (μ, w)) =ᶠ[𝓝 (positiveEndChart inf ζ)] 0)
    (hJ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 3 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d (μ, z)))
    (hKs : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Ks) ((μ, z), u z + d (μ, z)))
    (hKt : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Kt) ((μ, z), u z + d (μ, z)))
    (hJt : ∀ p y, ω.Tames (J p y))
    (hc : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J (μ, z) (u z + d (μ, z))))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3 u z)
    (hF : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (μ, positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
        (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u (positiveEndChart inf ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t))) (x i)
      atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) 0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1))
    (hJab : ∀ w, J (a₀, w) = J (b₀, w)) (hKsab : ∀ w, Ks (a₀, w) = Ks (b₀, w))
    (hKtab : ∀ w, Kt (a₀, w) = Kt (b₀, w)) (hdab : ∀ w, d (a₀, w) = d (b₀, w))
    (hT : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) fun w ↦ u w + d (μ, w)) (uIcc a₀ b₀))
    (hFr : ∀ μ ∈ uIcc a₀ b₀, (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) fun w ↦ u w + d (μ, w)).IsFredholm) :
    ∀ o, detLineOrientationTransport a₀ b₀ hT hFr o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hKsab, hKtab, hdab])) o := by
  intro o
  have ha₀ : a₀ ∈ uIcc a₀ b₀ := left_mem_uIcc
  -- Compare the path with the constant path at the data and the map at `a₀`, along which
  -- transport is the identity. Its data and map at `(μ, z)` are those at `(a₀, z)` composed with
  -- the maps `g` and `g'`; the empty ascriptions `(e :)` elaborate each composite `F ∘ g` on its
  -- own first, and the result then matches the required map because `Function.comp` unfolds
  -- definitionally.
  have hconst (μ : ℝ) :
      ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c)
          (fun z y ↦ (J (a₀, (μ, z).2) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a₀, (μ, z).2)) (fun z ↦ Kt (a₀, (μ, z).2))
          (fun w ↦ u w + d (a₀, (μ, w).2)) =
        ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c) (fun z y ↦ (J (a₀, z) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (a₀, z)) (fun z ↦ Kt (a₀, z)) fun w ↦ u w + d (a₀, w) := by
    simp only
  have hg : ContDiff ℝ ⊤ fun p : ℝ × (ℝ × ℝ) ↦ (a₀, p.2) := contDiff_const.prodMk contDiff_snd
  have hg' : ContDiff ℝ ⊤ fun p : (ℝ × (ℝ × ℝ)) × V ↦ ((a₀, p.1.2), p.2) :=
    (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd
  have key :=
    detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_fun_add_congr ω hH hHs
    hHout hHouts ha hsep hout hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx
    (J₂ := fun p ↦ J (a₀, p.2)) (Ks₂ := fun p ↦ Ks (a₀, p.2)) (Kt₂ := fun p ↦ Kt (a₀, p.2))
    (d₂ := fun p ↦ d (a₀, p.2)) hJeq (fun _ _ ↦ hJeq a₀ ha₀) hJoutq (fun _ _ ↦ hJoutq a₀ ha₀) hK
    (fun _ _ ↦ hK a₀ ha₀) hKout (fun _ _ ↦ hKout a₀ ha₀) hd
    (fun μ _ z hz ↦ ((hd a₀ ha₀ z hz).comp (μ, z) (hg.of_le le_top).contDiffAt :)) hd₀
    (fun _ _ ↦ hd₀ a₀ ha₀) hd₀out (fun _ _ ↦ hd₀out a₀ ha₀) hJ
    (fun μ _ z hz ↦
      ((hJ a₀ ha₀ z hz).comp ((μ, z), u z + d (a₀, z)) (hg'.of_le le_top).contDiffAt :)) hKs hKt
    (fun μ _ z hz ↦
      ((hKs a₀ ha₀ z hz).comp ((μ, z), u z + d (a₀, z)) (hg'.of_le le_top).contDiffAt :))
    (fun μ _ z hz ↦
      ((hKt a₀ ha₀ z hz).comp ((μ, z), u z + d (a₀, z)) (hg'.of_le le_top).contDiffAt :))
    hJt (fun p ↦ hJt (a₀, p.2)) hc (fun _ _ ↦ hc a₀ ha₀) hu hF hFout hux hδ huxout hδout
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun w ↦ (hJab w).symm)
    (fun w ↦ (hKsab w).symm) (fun w ↦ (hKtab w).symm) (fun w ↦ (hdab w).symm) hT hFr
    (continuousOn_const.congr fun μ _ ↦ hconst μ) (fun μ _ ↦ by rw [hconst μ]; exact hFr a₀ ha₀)
  exact detLineOrientationTransport_eq_map_of_comp_eq_of_forall_eq hT hFr _ _
    (fun μ _ ↦ (hconst μ).trans (hconst a₀).symm) _ _ key o

end TauCeti.SymplecticForm
