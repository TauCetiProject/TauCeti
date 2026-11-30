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
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart

/-!
# Orientation transport on spheres with moving input ends along paths of data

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

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `continuousOn_floerConformalSobolevOperator_movingEnds_family`: the operators of a family of
  data with fixed end data depend continuously on the parameter.
* `detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_congr`: orientation
  transport along a path of data with fixed end data depends only on the data at the endpoints.
* `detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_eq_map`: orientation
  transport around a loop of data with fixed end data is trivial.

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
open scoped NNReal Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-- **Continuity of the operators along a family of data with fixed end data.** Let the discs
`‖w - c i‖ < ‖a i‖ / 2` be pairwise disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`, with nonzero
scales, and let the Hamiltonians be jointly `C²` of period one. Let `(J_p, K_{s,p}, K_{t,p})`, for
`p` in a subset `s` of a normed space `P`, be a family of Floer data on the sphere minus the
centers which beyond `s = 2` in every end chart are the same end data: `C¹` families `J_e i (t)`
and `J_out (t)` of almost complex structures and the components of the datum
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout`. Suppose that the data are `C¹` (with `C²`
Hamiltonians) jointly in the parameter, the domain point and the target point along the graph of a
map `u` which is `C¹` on the sphere minus the centers, at every parameter of `s`, and that beyond
`s = 2` on each end `u` solves the Floer equation of every member, with loops converging uniformly
to loops continuous on `[0, 1]` and slice defects tending uniformly to zero. Then the realizations
`D_u : W^{1,2}_0 → L²` (weight `movingEndsWeight c`) of the linearized Floer operators of the
members depend continuously on `p ∈ s` in the operator norm. -/
theorem continuousOn_floerConformalSobolevOperator_movingEnds_family (ω : SymplecticForm V)
    {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {x : ι → ℝ → V}
    (hx : ∀ i, ContinuousOn (x i) (Icc 0 1)) {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    {xout : ℝ → V} (hxout : ContinuousOn xout (Icc 0 1)) {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : P × (ℝ × ℝ) → V → ℝ}
    (hJeq : ∀ p ∈ s, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (p, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ p ∈ s, ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (p, positiveEndChart inf ζ) = Jout ζ.2)
    (hK : ∀ p ∈ s, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (p, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (p, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ p ∈ s, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (p, positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (p, positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ p ∈ s, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun q : (P × (ℝ × ℝ)) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) ((p, z), u z))
    (hKs : ∀ p ∈ s, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) ((p, z), u z))
    (hKt : ∀ p ∈ s, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) ((p, z), u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hF : ∀ p ∈ s, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv (fun w ↦ Ks (p, w)) (fun w ↦ Kt (p, w)) u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ p ∈ s, ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (p, positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv (fun w ↦ Ks (p, w)) (fun w ↦ Kt (p, w)) u (positiveEndChart inf ζ) :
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
      0 atTop (Icc 0 1)) :
    ContinuousOn (fun p ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (p, z)) (fun z ↦ Kt (p, z)) u) s := by
  have hρ := isWeight_movingEndsWeight c
  -- The data change only over the compact truncation `Σ_2`, a subset of the sphere.
  have hsub := preimage_puncturedSphereTruncation_subset (c := c) ha 2
  refine ω.continuousOn_floerConformalSobolevOperator_family hρ.isOpen.measurableSet
    (isCompact_preimage_puncturedSphereTruncation c a 2)
    (J := fun p y ↦ (J p y).toLinearMap.toContinuousLinearMap)
    (fun p hp z hz ↦ hJ p hp z (hsub hz)) (fun p hp z hz ↦ hKs p hp z (hsub hz))
    (fun p hp z hz ↦ hKt p hp z (hsub hz)) (fun z hz ↦ hu z (hsub hz))
    (fun z hz ↦ hρ.continuousOn.continuousAt (hρ.isOpen.mem_nhds (hsub hz)))
    (fun z hz ↦ hρ.pos z (hsub hz)) (fun p hp p' hp' z hz hzK ↦ ?_) fun p hp ↦ ?_
  -- Off `Σ_2` every point lies beyond `s = 2` on an end, where every member is the end data.
  · rcases subset_preimage_puncturedSphereTruncation_union ha 2 hz with hzK' | hz' | hz'
    · exact absurd hzK' hzK
    · obtain ⟨i, ζ, ⟨hζ, -⟩, rfl⟩ : ∃ i ζ, ζ ∈ Ioi 2 ×ˢ Ico 0 1 ∧
          realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ = z := by
        simpa only [mem_iUnion, mem_image] using hz'
      have hJz := (hJeq p hp i ζ hζ).trans (hJeq p' hp' i ζ hζ).symm
      exact ⟨by rw [hJz], (hK p hp i ζ hζ).1.trans (hK p' hp' i ζ hζ).1.symm,
        (hK p hp i ζ hζ).2.trans (hK p' hp' i ζ hζ).2.symm⟩
    · obtain ⟨ζ, ⟨hζ, -⟩, rfl⟩ := hz'
      have hJz := (hJoutq p hp ζ hζ).trans (hJoutq p' hp' ζ hζ).symm
      exact ⟨by rw [hJz], (hKout p hp ζ hζ).1.trans (hKout p' hp' ζ hζ).1.symm,
        (hKout p hp ζ hζ).2.trans (hKout p' hp' ζ hζ).2.symm⟩
  · exact ω.memLp_floerConformalJetCoeff_of_movingEnds hH hHs hHout hHouts ha hsep hout hx hJe
      hxout hJout (J := fun z ↦ J (p, z)) (Ks := fun z ↦ Ks (p, z)) (Kt := fun z ↦ Kt (p, z))
      (hJeq p hp) (hJoutq p hp) (hK p hp) (hKout p hp)
      (fun z hz ↦ (hJ p hp z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKs p hp z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKt p hp z hz).comp_prodMap_prodMk_right) hu (hF p hp) (hFout p hp) hux hδ
      huxout hδout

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
    contDiffAt_pathAlmostComplex_family h₀ hJt₁ hJt₂ (p := p) (hJ₁ p.2 hp z hz) (hJ₂ p.2 hp z hz)
  have hKsreg (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a₀ b₀) (z : ℝ × ℝ) hz :=
    contDiffAt_pathHamiltonian_family (p := p) (hKs₁ p.2 hp z hz) (hKs₂ p.2 hp z hz)
  have hKtreg (p : ℝ × ℝ) (hp : p.2 ∈ uIcc a₀ b₀) (z : ℝ × ℝ) hz :=
    contDiffAt_pathHamiltonian_family (p := p) (hKt₁ p.2 hp z hz) (hKt₂ p.2 hp z hz)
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

end TauCeti.SymplecticForm
