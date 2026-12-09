/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Orientation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Invariance

/-!
# Orientation transport along the associativity family where its configuration is fixed

The associativity of the pair-of-pants product counts the members of the family
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `τ ∈ ℝ`, of Floer data on spheres
with three moving input ends, whose centers `c_τ = TauCeti.Floer.associativityCenter` and scales
`a_τ = TauCeti.Floer.associativityScale` follow the associativity path of plumbing factor
`e^{-2πL} / 4`. Orienting the one-dimensional moduli spaces over the family, hence counting their
boundaries with signs, starts from orientations of the determinant lines of the realizations
`D_u : W^{1,2}_0 → L²` (`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the weight
`TauCeti.Floer.movingEndsWeight c_τ`) of the linearized Floer operators of the members,
transported along the parameter.

The configuration `(c_τ, a_τ)` does not move for `τ ≤ 0`, where it is the plumbed configuration
of `(x₁ x₂) x₃` (`TauCeti.Floer.associativityCenter_of_nonpos`,
`TauCeti.Floer.associativityScale_of_nonpos`), nor for `τ ≥ 1`, where it is that of `x₁ (x₂ x₃)`
(`TauCeti.Floer.associativityCenter_of_one_le`, `TauCeti.Floer.associativityScale_of_one_le`).
There only the neck data of the two compositions are switched on, so the operators of the members
act between the same spaces. This file proves, in the namespace `TauCeti.SymplecticForm`, for
paths `μ ↦ (τ(μ), J_μ)` of parameters and almost complex structures along which the configuration
is a fixed `(c, a)`:

* the operators `D_u` of the members `(J_p, K_{τ(p)})` depend continuously on the parameter `p`
  (`continuousOn_floerConformalSobolevOperator_associativityPerturbation_family`), which is the
  continuity that orientation transport along the path requires; each member is Fredholm by
  `isFredholm_floerConformalSobolevOperator_associativityPerturbation`;
* orientation transport of the determinant lines of these operators along such a path depends
  only on the data at its endpoints
  (`detLineOrientationTransport_floerConformalSobolevOperator_associativityPerturbation_congr`),
  and transport around a loop is trivial
  (`detLineOrientationTransport_floerConformalSobolevOperator_associativityPerturbation_eq_map`).

A moduli space of the family varies the map as well as the member. Along paths of maps
`u + d(μ, ·)`, where every `d(μ, ·)` vanishes near the ends, so that the maps keep the asymptotics
of `u` but need not solve the Floer equation over the core:

* the operators `D_{u + d(p, ·)}` of the members `(J_p, K_{τ(p)})` depend continuously on the
  parameter `p`
  (`continuousOn_floerConformalSobolevOperator_associativityPerturbation_fun_add_family`);
* orientation transport along such a path of data and maps depends only on the data and maps at
  its endpoints, and transport around a loop of data and maps is trivial: these are
`detLineOrientationTransport_floerConformalSobolevOperator_associativityPerturbation_fun_add_congr`
  and
`detLineOrientationTransport_floerConformalSobolevOperator_associativityPerturbation_fun_add_eq_map`
  respectively.

These are the moving-ends statements
`detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_congr` and
`detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_eq_map`, and for paths of
maps `continuousOn_floerConformalSobolevOperator_movingEnds_fun_add_family`,
`detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_fun_add_congr` and
`detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_fun_add_eq_map`, for the
data of the family: far out on every end each member is the datum
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout` of the moving input ends
(`TauCeti.Floer.associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq`,
`TauCeti.Floer.associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq`), and
the family is smooth jointly in the parameter
(`TauCeti.Floer.contDiffAt_uncurry_associativityPerturbation_comp`).

On `0 < τ < 1` the centers move, the members act on different spaces, and transport along `τ`
there is not treated here.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on orienting the determinant lines of the linearized
  Floer operators through the contractibility of the spaces of data with fixed asymptotics.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through families of
  four-punctured spheres.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
-/

public section

noncomputable section

open Set Function Filter Real TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold Topology
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer

/-- Where the configuration of the associativity path at `τ` is `(c, a)`, the member `K_τ` of the
associativity family is, beyond `s = 2` in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of
every input end and in the positive end chart `φ'_∞` of the output end, the datum
`puncturedSpherePerturbation c a H Hout` of the moving input ends. -/
private theorem associativityPerturbation_eq_endData_of_eq {M : Type*} {H : Fin 3 → ℝ → M → ℝ}
    {Hout G G' : ℝ → M → ℝ} (hH : ∀ i, Periodic (H i) 1) (hHout : Periodic Hout 1) {L τ : ℝ}
    (hL : 2 < L) {c a : Fin 3 → ℂ}
    (hc : associativityCenter (Real.exp (-(2 * π * L)) / 4) τ = c)
    (ha : associativityScale (Real.exp (-(2 * π * L)) / 4) τ = a) :
    (∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I) ∧
    ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      (fun y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) =
        (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      (fun y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I) =
        fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I := by
  subst hc ha
  exact ⟨fun i ζ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq hL hH i
      (by linarith),
    fun ζ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq hL hHout
      (by linarith)⟩

/-- Where the configuration of the associativity path at `τ` is `(c, a)`, the scales `a i` are
nonzero, the disks of radii `‖a i‖ / 2` about the centers `c i` are disjoint, and they lie in the
disk of radius `2 e^{2π}`: the configuration hypotheses of the analysis on spheres with moving
input ends. -/
private theorem associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le_of_eq
    {L τ : ℝ} (hL : 0 ≤ L) {c a : Fin 3 → ℂ}
    (hc : associativityCenter (Real.exp (-(2 * π * L)) / 4) τ = c)
    (ha : associativityScale (Real.exp (-(2 * π * L)) / 4) τ = a) :
    (∀ i, a i ≠ 0) ∧ (Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) ∧
      ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π) := by
  subst hc ha
  exact associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le hL τ

/-- Along parameters `τ p`, `C^n` at every `p ∈ s`, where the configuration of the associativity
path is a fixed `(c, a)`, the component `K_{τ p}(z)(v)` of the associativity family is `C^n` jointly
in the parameter, the domain point and the target point at `((p, z), u z)` for `z` off the
centers `c i`. -/
private theorem contDiffAt_uncurry_associativityPerturbation_comp_of_eq {n : ℕ∞}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Fin 3 → ℝ → V → ℝ}
    {Hout G G' : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ n (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ n (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ n (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ n (uncurry G')) {L : ℝ} (hL : 4 < L)
    {c : Fin 3 → ℂ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {τ : P → ℝ} (hτ : ∀ p ∈ s, ContDiffAt ℝ n τ p)
    (hτc : ∀ p ∈ s, associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ p) = c)
    (u : ℝ × ℝ → V) (v : ℂ) :
    ∀ p ∈ s, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ n (uncurry fun (r : P × (ℝ × ℝ)) y ↦
        associativityPerturbation H Hout G G' L (τ r.1) (Complex.equivRealProdCLM.symm r.2) y v)
        ((p, z), u z) :=
  fun p hp z hz ↦ contDiffAt_uncurry_associativityPerturbation_comp hH hHs hHout hHouts hG hGs
    hG' hG's hL (hτ p hp) (by rwa [hτc p hp]) (u z) v

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Continuity of the operators along the associativity family where its configuration is
fixed.** Let the Hamiltonians `H i`, `Hout`, `G` and `G'` be jointly `C²` of period one, let
`L > 4`, and let `τ(p)` be parameters of the associativity family depending on `p` in a subset
`s` of a normed space, `C²` at every point of `s`, along which the configuration of the
associativity path of plumbing factor `e^{-2πL} / 4` is a fixed `(c, a)`; for instance any
`τ(p) ≤ 0`, or any `τ(p) ≥ 1`. Let `J_p` be almost complex structures on the sphere minus the
centers, `C¹` jointly in the parameter, the domain point and the target point along the graph of
a map `u` which is `C¹` off the centers, and equal beyond `s = 2` to `C¹` families `J_e i (t)` in
the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of every input end and `J_out (t)` in the
positive end chart `φ'_∞` of the output end. Suppose that beyond `s = 2` the map `u` solves the
Floer equation of every member `(J_p, K_{τ(p)})`, its loops in the end charts converging
uniformly to loops continuous on `[0, 1]`, with slice defects tending uniformly to zero. Then the
realizations `D_u : W^{1,2}_0 → L²` of the linearized Floer operators of `(J_p, K_{τ(p)})`, for
the weight `movingEndsWeight c`, depend continuously on `p ∈ s` in the operator norm. -/
theorem continuousOn_floerConformalSobolevOperator_associativityPerturbation_family
    (ω : SymplecticForm V) {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {L : ℝ} (hL : 4 < L) {c a : Fin 3 → ℂ} {x : Fin 3 → ℝ → V}
    (hx : ∀ i, ContinuousOn (x i) (Icc 0 1)) {Je : Fin 3 → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    {xout : ℝ → V} (hxout : ContinuousOn xout (Icc 0 1)) {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P} {τ : P → ℝ}
    (hτ : ∀ p ∈ s, ContDiffAt ℝ 2 τ p)
    (hτc : ∀ p ∈ s, associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ p) = c)
    (hτa : ∀ p ∈ s, associativityScale (Real.exp (-(2 * π * L)) / 4) (τ p) = a)
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V}
    (hJeq : ∀ p ∈ s, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (p, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ p ∈ s, ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (p, positiveEndChart inf ζ) = Jout ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ p ∈ s, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun q : (P × (ℝ × ℝ)) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) ((p, z), u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hF : ∀ p ∈ s, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦
            associativityPerturbation H Hout G G' L (τ p) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ p)
            (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ p ∈ s, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p, positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦
            associativityPerturbation H Hout G G' L (τ p) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ p)
            (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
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
      (fun z x ↦
        associativityPerturbation H Hout G G' L (τ p) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L (τ p) (Complex.equivRealProdCLM.symm z) x
        Complex.I) u) s := by
  intro p hp
  -- The fixed configuration is the configuration at `τ p`, which satisfies the hypotheses of the
  -- analysis on spheres with moving input ends.
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le_of_eq (by linarith)
      (hτc p hp) (hτa p hp)
  have hend (p' : P) (hp' : p' ∈ s) := associativityPerturbation_eq_endData_of_eq (G := G)
    (G' := G') hH hHout (by linarith) (hτc p' hp') (hτa p' hp')
  exact ω.continuousOn_floerConformalSobolevOperator_movingEnds_family hH hHs hHout hHouts ha hsep
    hout hx hJe hxout hJout
    (Ks := fun r y ↦
      associativityPerturbation H Hout G G' L (τ r.1) (Complex.equivRealProdCLM.symm r.2) y 1)
    (Kt := fun r y ↦
      associativityPerturbation H Hout G G' L (τ r.1) (Complex.equivRealProdCLM.symm r.2) y
        Complex.I)
    hJeq hJoutq (fun p' hp' ↦ (hend p' hp').1) (fun p' hp' ↦ (hend p' hp').2) hJ
    (contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts hG hGs hG' hG's
      hL hτ hτc u 1)
    (contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts hG hGs hG' hG's
      hL hτ hτc u Complex.I)
    hu hF hFout hux hδ huxout hδout p hp

/-- **Orientation transport along the associativity family where its configuration is fixed
depends only on the endpoints.** Let the Hamiltonians `H i`, `Hout`, `G` and `G'` be jointly `C⁴`
of period one and let `L > 4`. For each input end `i`, let `x i` be an orbit of `H i` starting at
a nondegenerate fixed point of its time-one map and let `J_e i` be a `C²` family of almost complex
structures compatible along `x i`; for the output end, let `x_out` and `J_out` be the same data for
the Hamiltonian `H'(t, y) = -Hout(-t, y)` of the output end read in its positive end chart. Let `u`
be `C³` on the plane minus the centers `c i`, with loops in the end charts converging uniformly to
the orbits and slice defects tending uniformly to zero.

Let `μ ↦ (τ_k(μ), J_{k,μ})`, `k = 1, 2`, be two paths of parameters of the associativity family
and `ω`-tame almost complex structures such that for `μ ∈ [[a₀, b₀]]` the configuration of the
associativity path at `τ_k(μ)` is a fixed `(c, a)` (for instance `τ_k(μ) ≤ 0` throughout, or
`τ_k(μ) ≥ 1` throughout), `τ_k` is `C⁴` at `μ`, and the structures are `C³` jointly in the
parameter, the domain point and the target point along the graph of `u`, compatible with `ω` along
`u`, and beyond `s = 2` equal to `J_e i (t)` in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))`
of every input end and to `J_out (t)` in the positive end chart `φ'_∞`, where `u` solves the Floer
equation of `(J_{1,μ}, K_{τ₁(μ)})`. Suppose the two paths have the same parameters and structures
at `μ = a₀` and at `μ = b₀`, and that their operators `D_u` are continuous in `μ` and Fredholm on
`[[a₀, b₀]]`, as orientation transport requires; the continuity holds by
`continuousOn_floerConformalSobolevOperator_associativityPerturbation_family` and the Fredholm
property by `isFredholm_floerConformalSobolevOperator_associativityPerturbation`. Then
transporting an orientation of the determinant line of `D_u` for the data at `a₀` to `b₀` along
the first path, and along the second path, gives the same orientation of the determinant line of
`D_u` for the data at `b₀`, once the determinant lines of the equal operators of the two paths at
`a₀` and at `b₀` are identified by `LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_associativityPerturbation_congr
    (ω : SymplecticForm V) {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 4 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 4 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 4 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 4 (uncurry G'))
    {L : ℝ} (hL : 4 < L) {c a : Fin 3 → ℂ} {Λ : Fin 3 → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : Fin 3 → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : Fin 3 → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 2 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 2 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t))) {τ₁ τ₂ : ℝ → ℝ}
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {a₀ b₀ : ℝ}
    (hτ₁ : ∀ μ ∈ uIcc a₀ b₀, ContDiffAt ℝ 4 τ₁ μ) (hτ₂ : ∀ μ ∈ uIcc a₀ b₀, ContDiffAt ℝ 4 τ₂ μ)
    (hτc₁ : ∀ μ ∈ uIcc a₀ b₀, associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ₁ μ) = c)
    (hτa₁ : ∀ μ ∈ uIcc a₀ b₀, associativityScale (Real.exp (-(2 * π * L)) / 4) (τ₁ μ) = a)
    (hτc₂ : ∀ μ ∈ uIcc a₀ b₀, associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ₂ μ) = c)
    (hτa₂ : ∀ μ ∈ uIcc a₀ b₀, associativityScale (Real.exp (-(2 * π * L)) / 4) (τ₂ μ) = a)
    (hJeq₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J₁ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJeq₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J₂ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J₁ (μ, positiveEndChart inf ζ) = Jout ζ.2)
    (hJoutq₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J₂ (μ, positiveEndChart inf ζ) = Jout ζ.2)
    (hJ₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 3 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z))
    (hJ₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 3 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z))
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
        (ω.perturbedFDeriv
          (fun z x ↦
            associativityPerturbation H Hout G G' L (τ₁ μ) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ₁ μ)
            (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₁ (μ, positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦
            associativityPerturbation H Hout G G' L (τ₁ μ) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ₁ μ)
            (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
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
    (hJa : ∀ w, J₁ (a₀, w) = J₂ (a₀, w)) (hτa : τ₁ a₀ = τ₂ a₀)
    (hJb : ∀ w, J₁ (b₀, w) = J₂ (b₀, w)) (hτb : τ₁ b₀ = τ₂ b₀)
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        associativityPerturbation H Hout G G' L (τ₁ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L (τ₁ μ) (Complex.equivRealProdCLM.symm z) x
        Complex.I) u) (uIcc a₀ b₀))
    (hFr₁ : ∀ μ ∈ uIcc a₀ b₀, (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        associativityPerturbation H Hout G G' L (τ₁ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L (τ₁ μ) (Complex.equivRealProdCLM.symm z) x
        Complex.I) u).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        associativityPerturbation H Hout G G' L (τ₂ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L (τ₂ μ) (Complex.equivRealProdCLM.symm z) x
        Complex.I) u) (uIcc a₀ b₀))
    (hFr₂ : ∀ μ ∈ uIcc a₀ b₀, (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        associativityPerturbation H Hout G G' L (τ₂ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L (τ₂ μ) (Complex.equivRealProdCLM.symm z) x
        Complex.I) u).IsFredholm) :
    detLineOrientationTransport a₀ b₀ hT₂ hFr₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hτa])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hτb])) ∘
        detLineOrientationTransport a₀ b₀ hT₁ hFr₁ := by
  -- The fixed configuration is the configuration at `τ₁ a₀`, which satisfies the hypotheses of the
  -- analysis on spheres with moving input ends.
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le_of_eq (by linarith)
      (hτc₁ a₀ left_mem_uIcc) (hτa₁ a₀ left_mem_uIcc)
  -- Far out on the ends every member of either path is the datum of the moving input ends.
  have hend₁ (μ : ℝ) (hμ : μ ∈ uIcc a₀ b₀) := associativityPerturbation_eq_endData_of_eq (G := G)
    (G' := G') hH hHout (by linarith) (hτc₁ μ hμ) (hτa₁ μ hμ)
  have hend₂ (μ : ℝ) (hμ : μ ∈ uIcc a₀ b₀) := associativityPerturbation_eq_endData_of_eq (G := G)
    (G' := G') hH hHout (by linarith) (hτc₂ μ hμ) (hτa₂ μ hμ)
  exact detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_congr ω hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) ha hsep hout hX hx
    hnd hJe hJex hXout hxout hndout hJout hJoutx
    (Ks₁ := fun r y ↦
      associativityPerturbation H Hout G G' L (τ₁ r.1) (Complex.equivRealProdCLM.symm r.2) y 1)
    (Kt₁ := fun r y ↦
      associativityPerturbation H Hout G G' L (τ₁ r.1) (Complex.equivRealProdCLM.symm r.2) y
        Complex.I)
    (Ks₂ := fun r y ↦
      associativityPerturbation H Hout G G' L (τ₂ r.1) (Complex.equivRealProdCLM.symm r.2) y 1)
    (Kt₂ := fun r y ↦
      associativityPerturbation H Hout G G' L (τ₂ r.1) (Complex.equivRealProdCLM.symm r.2) y
        Complex.I)
    hJeq₁ hJeq₂ hJoutq₁ hJoutq₂ (fun μ hμ ↦ (hend₁ μ hμ).1) (fun μ hμ ↦ (hend₂ μ hμ).1)
    (fun μ hμ ↦ (hend₁ μ hμ).2) (fun μ hμ ↦ (hend₂ μ hμ).2) hJ₁ hJ₂
    (contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts hG hGs hG' hG's
      hL hτ₁ hτc₁ u 1)
    (contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts hG hGs hG' hG's
      hL hτ₁ hτc₁ u Complex.I)
    (contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts hG hGs hG' hG's
      hL hτ₂ hτc₂ u 1)
    (contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts hG hGs hG' hG's
      hL hτ₂ hτc₂ u Complex.I)
    hJt₁ hJt₂ hc₁ hc₂ hu hF₁ hFout₁ hux hδ huxout hδout hJa (fun _ ↦ by simp only [hτa])
    (fun _ ↦ by simp only [hτa]) hJb (fun _ ↦ by simp only [hτb]) (fun _ ↦ by simp only [hτb])
    hT₁ hFr₁ hT₂ hFr₂

/-- **Orientation transport around a loop of the associativity family where its configuration is
fixed is trivial.** Under the hypotheses of
`detLineOrientationTransport_floerConformalSobolevOperator_associativityPerturbation_congr` on a
single path `μ ↦ (τ(μ), J_μ)` of parameters and almost complex structures, along which the
configuration of the associativity path is a fixed `(c, a)`, with the same parameter and structures
at `μ = a₀` and at `μ = b₀`, transporting an orientation of the determinant line of `D_u` from `a₀`
to `b₀` along the path is the identification of the determinant lines of the equal operators at
`a₀` and at `b₀`. So the determinant lines are orientable over every such loop. -/
theorem detLineOrientationTransport_floerConformalSobolevOperator_associativityPerturbation_eq_map
    (ω : SymplecticForm V) {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 4 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 4 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 4 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 4 (uncurry G'))
    {L : ℝ} (hL : 4 < L) {c a : Fin 3 → ℂ} {Λ : Fin 3 → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : Fin 3 → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : Fin 3 → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 2 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 2 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t))) {τ : ℝ → ℝ}
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {a₀ b₀ : ℝ}
    (hτ : ∀ μ ∈ uIcc a₀ b₀, ContDiffAt ℝ 4 τ μ)
    (hτc : ∀ μ ∈ uIcc a₀ b₀, associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ μ) = c)
    (hτa : ∀ μ ∈ uIcc a₀ b₀, associativityScale (Real.exp (-(2 * π * L)) / 4) (τ μ) = a)
    (hJeq : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (μ, positiveEndChart inf ζ) = Jout ζ.2)
    (hJ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 3 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z))
    (hJt : ∀ p y, ω.Tames (J p y))
    (hc : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J (μ, z) (u z)))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3 u z)
    (hF : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦
            associativityPerturbation H Hout G G' L (τ μ) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ μ)
            (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (μ, positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦
            associativityPerturbation H Hout G G' L (τ μ) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ μ)
            (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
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
    (hJab : ∀ w, J (a₀, w) = J (b₀, w)) (hτab : τ a₀ = τ b₀)
    (hT : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        associativityPerturbation H Hout G G' L (τ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L (τ μ) (Complex.equivRealProdCLM.symm z) x
        Complex.I) u) (uIcc a₀ b₀))
    (hFr : ∀ μ ∈ uIcc a₀ b₀, (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        associativityPerturbation H Hout G G' L (τ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L (τ μ) (Complex.equivRealProdCLM.symm z) x
        Complex.I) u).IsFredholm) :
    ∀ o, detLineOrientationTransport a₀ b₀ hT hFr o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hτab])) o := by
  -- The fixed configuration is the configuration at `τ a₀`, which satisfies the hypotheses of the
  -- analysis on spheres with moving input ends.
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le_of_eq (by linarith)
      (hτc a₀ left_mem_uIcc) (hτa a₀ left_mem_uIcc)
  -- Far out on the ends every member of the path is the datum of the moving input ends.
  have hend (μ : ℝ) (hμ : μ ∈ uIcc a₀ b₀) := associativityPerturbation_eq_endData_of_eq (G := G)
    (G' := G') hH hHout (by linarith) (hτc μ hμ) (hτa μ hμ)
  exact detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_eq_map ω hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) ha hsep hout hX hx
    hnd hJe hJex hXout hxout hndout hJout hJoutx
    (Ks := fun r y ↦
      associativityPerturbation H Hout G G' L (τ r.1) (Complex.equivRealProdCLM.symm r.2) y 1)
    (Kt := fun r y ↦
      associativityPerturbation H Hout G G' L (τ r.1) (Complex.equivRealProdCLM.symm r.2) y
        Complex.I)
    hJeq hJoutq (fun μ hμ ↦ (hend μ hμ).1) (fun μ hμ ↦ (hend μ hμ).2) hJ
    (contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts hG hGs hG' hG's
      hL hτ hτc u 1)
    (contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts hG hGs hG' hG's
      hL hτ hτc u Complex.I)
    hJt hc hu hF hFout hux hδ huxout hδout hJab (fun _ ↦ by simp only [hτab])
    (fun _ ↦ by simp only [hτab]) hT hFr

/-! ### Paths of data and maps -/

/-- **Continuity of the operators along the associativity family and a family of maps where its
configuration is fixed.** Let the Hamiltonians, the parameters `τ(p)` with fixed configuration
`(c, a)`, the end structures and the almost complex structures `J_p` be as in
`continuousOn_floerConformalSobolevOperator_associativityPerturbation_family`, and let `d` be a
family of maps, jointly `C³` in `(p, z)` off the centers, with every `d(p, ·)` vanishing near every
point beyond `s = 2` of every end. Suppose that the structures are `C¹` jointly in the parameter,
the domain point and the target point along the graphs of the maps `u + d(p, ·)`, and that `u` is
`C¹` off the centers and, on the ends, solves the Floer equation of every member with the
asymptotics of `continuousOn_floerConformalSobolevOperator_associativityPerturbation_family`. Then
the realizations `D_{u + d(p, ·)}` of the linearized Floer operators of the members
`(J_p, K_{τ(p)})` along the maps `u + d(p, ·)`, which need not solve the Floer equation over the
core, depend continuously on `p ∈ s` in the operator norm. -/
theorem continuousOn_floerConformalSobolevOperator_associativityPerturbation_fun_add_family
    (ω : SymplecticForm V) {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {L : ℝ} (hL : 4 < L) {c a : Fin 3 → ℂ} {x : Fin 3 → ℝ → V}
    (hx : ∀ i, ContinuousOn (x i) (Icc 0 1)) {Je : Fin 3 → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    {xout : ℝ → V} (hxout : ContinuousOn xout (Icc 0 1)) {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P} {τ : P → ℝ}
    (hτ : ∀ p ∈ s, ContDiffAt ℝ 2 τ p)
    (hτc : ∀ p ∈ s, associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ p) = c)
    (hτa : ∀ p ∈ s, associativityScale (Real.exp (-(2 * π * L)) / 4) (τ p) = a)
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V}
    (hJeq : ∀ p ∈ s, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (p, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ p ∈ s, ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (p, positiveEndChart inf ζ) = Jout ζ.2)
    {u : ℝ × ℝ → V} {d : P × (ℝ × ℝ) → V}
    (hd : ∀ p ∈ s, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 3 d (p, z))
    (hd₀ : ∀ p ∈ s, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      (fun w ↦ d (p, w)) =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] 0)
    (hd₀out : ∀ p ∈ s, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      (fun w ↦ d (p, w)) =ᶠ[𝓝 (positiveEndChart inf ζ)] 0)
    (hJ : ∀ p ∈ s, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun q : (P × (ℝ × ℝ)) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
      ((p, z), u z + d (p, z)))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hF : ∀ p ∈ s, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦
            associativityPerturbation H Hout G G' L (τ p) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ p)
            (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ p ∈ s, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p, positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦
            associativityPerturbation H Hout G G' L (τ p) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ p)
            (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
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
      (fun z x ↦
        associativityPerturbation H Hout G G' L (τ p) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L (τ p) (Complex.equivRealProdCLM.symm z) x
        Complex.I) fun w ↦ u w + d (p, w)) s := by
  intro p hp
  -- The fixed configuration is the configuration at `τ p`, which satisfies the hypotheses of the
  -- analysis on spheres with moving input ends.
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le_of_eq (by linarith)
      (hτc p hp) (hτa p hp)
  have hend (p' : P) (hp' : p' ∈ s) := associativityPerturbation_eq_endData_of_eq (G := G)
    (G' := G') hH hHout (by linarith) (hτc p' hp') (hτa p' hp')
  exact ω.continuousOn_floerConformalSobolevOperator_movingEnds_fun_add_family hH hHs hHout hHouts
    ha hsep hout hx hJe hxout hJout
    (Ks := fun r y ↦
      associativityPerturbation H Hout G G' L (τ r.1) (Complex.equivRealProdCLM.symm r.2) y 1)
    (Kt := fun r y ↦
      associativityPerturbation H Hout G G' L (τ r.1) (Complex.equivRealProdCLM.symm r.2) y
        Complex.I)
    hJeq hJoutq (fun p' hp' ↦ (hend p' hp').1) (fun p' hp' ↦ (hend p' hp').2) hd hd₀ hd₀out hJ
    (fun p' hp' z hz ↦ contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts
      hG hGs hG' hG's hL hτ hτc (fun w ↦ u w + d (p', w)) 1 p' hp' z hz)
    (fun p' hp' z hz ↦ contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts
      hG hGs hG' hG's hL hτ hτc (fun w ↦ u w + d (p', w)) Complex.I p' hp' z hz)
    hu hF hFout hux hδ huxout hδout p hp

/-- **Orientation transport along the associativity family and paths of maps where its
configuration is fixed depends only on the endpoints.** Let the Hamiltonians, orbits and end
structures be as in
`detLineOrientationTransport_floerConformalSobolevOperator_associativityPerturbation_congr`, let
`u` be `C³` on the plane minus the centers, with loops in the end charts converging uniformly to
the orbits and slice defects tending uniformly to zero, and let `μ ↦ (τ_k(μ), J_{k,μ})`,
`k = 1, 2`, be two paths of parameters and `ω`-tame almost complex structures as there, along which
the configuration of the associativity path is a fixed `(c, a)` for `μ ∈ [[a₀, b₀]]`, where `u`
solves the Floer equation of `(J_{1,μ}, K_{τ₁(μ)})` on the ends.

Let `d_k` be two families of maps, jointly `C⁵` in `(μ, z)` off the centers, with every
`d_k(μ, ·)` vanishing near every point beyond `s = 2` of every end, and consider the paths of maps
`u + d_k(μ, ·)`, which need not solve the Floer equation over the core. Suppose that along them
the structures are `C³` jointly in the parameter, the domain point and the target point and
compatible with `ω`, that the two paths have the same parameters, structures and maps at `μ = a₀`
and at `μ = b₀`, and that the operators `D_{u + d_k(μ, ·)}` of the members are continuous in `μ`
and Fredholm on `[[a₀, b₀]]`; the continuity holds by
`continuousOn_floerConformalSobolevOperator_associativityPerturbation_fun_add_family`. Then
transporting an orientation of the determinant line of the operator at `a₀` to `b₀` along the
first path, and along the second path, gives the same orientation of the determinant line of the
operator at `b₀`, once the determinant lines of the equal operators of the two paths at `a₀` and
at `b₀` are identified by `LinearMap.detLineCongrOfEq`. -/
theorem
detLineOrientationTransport_floerConformalSobolevOperator_associativityPerturbation_fun_add_congr
    (ω : SymplecticForm V) {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 4 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 4 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 4 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 4 (uncurry G'))
    {L : ℝ} (hL : 4 < L) {c a : Fin 3 → ℂ} {Λ : Fin 3 → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : Fin 3 → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : Fin 3 → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 2 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 2 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t))) {τ₁ τ₂ : ℝ → ℝ}
    {J₁ J₂ : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {u : ℝ × ℝ → V}
    {d₁ d₂ : ℝ × (ℝ × ℝ) → V} {a₀ b₀ : ℝ}
    (hτ₁ : ∀ μ ∈ uIcc a₀ b₀, ContDiffAt ℝ 4 τ₁ μ) (hτ₂ : ∀ μ ∈ uIcc a₀ b₀, ContDiffAt ℝ 4 τ₂ μ)
    (hτc₁ : ∀ μ ∈ uIcc a₀ b₀, associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ₁ μ) = c)
    (hτa₁ : ∀ μ ∈ uIcc a₀ b₀, associativityScale (Real.exp (-(2 * π * L)) / 4) (τ₁ μ) = a)
    (hτc₂ : ∀ μ ∈ uIcc a₀ b₀, associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ₂ μ) = c)
    (hτa₂ : ∀ μ ∈ uIcc a₀ b₀, associativityScale (Real.exp (-(2 * π * L)) / 4) (τ₂ μ) = a)
    (hJeq₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J₁ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJeq₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J₂ (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J₁ (μ, positiveEndChart inf ζ) = Jout ζ.2)
    (hJoutq₂ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J₂ (μ, positiveEndChart inf ζ) = Jout ζ.2)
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
        (ω.perturbedFDeriv
          (fun z x ↦
            associativityPerturbation H Hout G G' L (τ₁ μ) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ₁ μ)
            (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout₁ : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J₁ (μ, positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦
            associativityPerturbation H Hout G G' L (τ₁ μ) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ₁ μ)
            (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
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
    (hJa : ∀ w, J₁ (a₀, w) = J₂ (a₀, w)) (hτa : τ₁ a₀ = τ₂ a₀)
    (hda : ∀ w, d₁ (a₀, w) = d₂ (a₀, w))
    (hJb : ∀ w, J₁ (b₀, w) = J₂ (b₀, w)) (hτb : τ₁ b₀ = τ₂ b₀)
    (hdb : ∀ w, d₁ (b₀, w) = d₂ (b₀, w))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        associativityPerturbation H Hout G G' L (τ₁ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L (τ₁ μ) (Complex.equivRealProdCLM.symm z) x
        Complex.I) fun w ↦ u w + d₁ (μ, w)) (uIcc a₀ b₀))
    (hFr₁ : ∀ μ ∈ uIcc a₀ b₀, (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₁ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        associativityPerturbation H Hout G G' L (τ₁ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L (τ₁ μ) (Complex.equivRealProdCLM.symm z) x
        Complex.I) fun w ↦ u w + d₁ (μ, w)).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        associativityPerturbation H Hout G G' L (τ₂ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L (τ₂ μ) (Complex.equivRealProdCLM.symm z) x
        Complex.I) fun w ↦ u w + d₂ (μ, w)) (uIcc a₀ b₀))
    (hFr₂ : ∀ μ ∈ uIcc a₀ b₀, (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J₂ (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        associativityPerturbation H Hout G G' L (τ₂ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L (τ₂ μ) (Complex.equivRealProdCLM.symm z) x
        Complex.I) fun w ↦ u w + d₂ (μ, w)).IsFredholm) :
    detLineOrientationTransport a₀ b₀ hT₂ hFr₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hτa, hda])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hτb, hdb])) ∘
        detLineOrientationTransport a₀ b₀ hT₁ hFr₁ := by
  -- The fixed configuration is the configuration at `τ₁ a₀`, which satisfies the hypotheses of the
  -- analysis on spheres with moving input ends.
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le_of_eq (by linarith)
      (hτc₁ a₀ left_mem_uIcc) (hτa₁ a₀ left_mem_uIcc)
  -- Far out on the ends every member of either path is the datum of the moving input ends.
  have hend₁ (μ : ℝ) (hμ : μ ∈ uIcc a₀ b₀) := associativityPerturbation_eq_endData_of_eq (G := G)
    (G' := G') hH hHout (by linarith) (hτc₁ μ hμ) (hτa₁ μ hμ)
  have hend₂ (μ : ℝ) (hμ : μ ∈ uIcc a₀ b₀) := associativityPerturbation_eq_endData_of_eq (G := G)
    (G' := G') hH hHout (by linarith) (hτc₂ μ hμ) (hτa₂ μ hμ)
  exact detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_fun_add_congr ω hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) ha hsep hout hX hx
    hnd hJe hJex hXout hxout hndout hJout hJoutx
    (Ks₁ := fun r y ↦
      associativityPerturbation H Hout G G' L (τ₁ r.1) (Complex.equivRealProdCLM.symm r.2) y 1)
    (Kt₁ := fun r y ↦
      associativityPerturbation H Hout G G' L (τ₁ r.1) (Complex.equivRealProdCLM.symm r.2) y
        Complex.I)
    (Ks₂ := fun r y ↦
      associativityPerturbation H Hout G G' L (τ₂ r.1) (Complex.equivRealProdCLM.symm r.2) y 1)
    (Kt₂ := fun r y ↦
      associativityPerturbation H Hout G G' L (τ₂ r.1) (Complex.equivRealProdCLM.symm r.2) y
        Complex.I)
    hJeq₁ hJeq₂ hJoutq₁ hJoutq₂ (fun μ hμ ↦ (hend₁ μ hμ).1) (fun μ hμ ↦ (hend₂ μ hμ).1)
    (fun μ hμ ↦ (hend₁ μ hμ).2) (fun μ hμ ↦ (hend₂ μ hμ).2) hd₁ hd₂ hd₁₀ hd₂₀ hd₁₀out hd₂₀out
    hJ₁ hJ₂
    (fun μ hμ z hz ↦ contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts
      hG hGs hG' hG's hL hτ₁ hτc₁ (fun w ↦ u w + d₁ (μ, w)) 1 μ hμ z hz)
    (fun μ hμ z hz ↦ contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts
      hG hGs hG' hG's hL hτ₁ hτc₁ (fun w ↦ u w + d₁ (μ, w)) Complex.I μ hμ z hz)
    (fun μ hμ z hz ↦ contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts
      hG hGs hG' hG's hL hτ₂ hτc₂ (fun w ↦ u w + d₂ (μ, w)) 1 μ hμ z hz)
    (fun μ hμ z hz ↦ contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts
      hG hGs hG' hG's hL hτ₂ hτc₂ (fun w ↦ u w + d₂ (μ, w)) Complex.I μ hμ z hz)
    hJt₁ hJt₂ hc₁ hc₂ hu hF₁ hFout₁ hux hδ huxout hδout hJa (fun _ ↦ by simp only [hτa])
    (fun _ ↦ by simp only [hτa]) hda hJb (fun _ ↦ by simp only [hτb]) (fun _ ↦ by simp only [hτb])
    hdb hT₁ hFr₁ hT₂ hFr₂

/-- **Orientation transport around a loop of the associativity family and maps where its
configuration is fixed is trivial.** Under the hypotheses of
`detLineOrientationTransport_floerConformalSobolevOperator_associativityPerturbation_fun_add_congr`
on a single path `μ ↦ (τ(μ), J_μ)` of parameters and almost complex structures, along which the
configuration of the associativity path is a fixed `(c, a)`, and a single path of maps
`μ ↦ u + d(μ, ·)`, with the same parameter, structures and map at `μ = a₀` and at `μ = b₀`,
transporting an orientation of the determinant line of the operator at `a₀` to `b₀` along the path
is the identification of the determinant lines of the equal operators at `a₀` and at `b₀`. So the
determinant lines are orientable over every such loop of data and maps. -/
theorem
detLineOrientationTransport_floerConformalSobolevOperator_associativityPerturbation_fun_add_eq_map
    (ω : SymplecticForm V) {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 4 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 4 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 4 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 4 (uncurry G'))
    {L : ℝ} (hL : 4 < L) {c a : Fin 3 → ℂ} {Λ : Fin 3 → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : Fin 3 → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : Fin 3 → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 2 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 2 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t))) {τ : ℝ → ℝ}
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {d : ℝ × (ℝ × ℝ) → V}
    {a₀ b₀ : ℝ}
    (hτ : ∀ μ ∈ uIcc a₀ b₀, ContDiffAt ℝ 4 τ μ)
    (hτc : ∀ μ ∈ uIcc a₀ b₀, associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ μ) = c)
    (hτa : ∀ μ ∈ uIcc a₀ b₀, associativityScale (Real.exp (-(2 * π * L)) / 4) (τ μ) = a)
    (hJeq : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (μ, positiveEndChart inf ζ) = Jout ζ.2)
    (hd : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 5 d (μ, z))
    (hd₀ : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      (fun w ↦ d (μ, w)) =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] 0)
    (hd₀out : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      (fun w ↦ d (μ, w)) =ᶠ[𝓝 (positiveEndChart inf ζ)] 0)
    (hJ : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 3 (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d (μ, z)))
    (hJt : ∀ p y, ω.Tames (J p y))
    (hc : ∀ μ ∈ uIcc a₀ b₀, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J (μ, z) (u z + d (μ, z))))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3 u z)
    (hF : ∀ μ ∈ uIcc a₀ b₀, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦
            associativityPerturbation H Hout G G' L (τ μ) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ μ)
            (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ μ ∈ uIcc a₀ b₀, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (μ, positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦
            associativityPerturbation H Hout G G' L (τ μ) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ μ)
            (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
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
    (hJab : ∀ w, J (a₀, w) = J (b₀, w)) (hτab : τ a₀ = τ b₀) (hdab : ∀ w, d (a₀, w) = d (b₀, w))
    (hT : ContinuousOn (fun μ ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        associativityPerturbation H Hout G G' L (τ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L (τ μ) (Complex.equivRealProdCLM.symm z) x
        Complex.I) fun w ↦ u w + d (μ, w)) (uIcc a₀ b₀))
    (hFr : ∀ μ ∈ uIcc a₀ b₀, (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦
        associativityPerturbation H Hout G G' L (τ μ) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L (τ μ) (Complex.equivRealProdCLM.symm z) x
        Complex.I) fun w ↦ u w + d (μ, w)).IsFredholm) :
    ∀ o, detLineOrientationTransport a₀ b₀ hT hFr o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hτab, hdab])) o := by
  -- The fixed configuration is the configuration at `τ a₀`, which satisfies the hypotheses of the
  -- analysis on spheres with moving input ends.
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le_of_eq (by linarith)
      (hτc a₀ left_mem_uIcc) (hτa a₀ left_mem_uIcc)
  -- Far out on the ends every member of the path is the datum of the moving input ends.
  have hend (μ : ℝ) (hμ : μ ∈ uIcc a₀ b₀) := associativityPerturbation_eq_endData_of_eq (G := G)
    (G' := G') hH hHout (by linarith) (hτc μ hμ) (hτa μ hμ)
  exact detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_fun_add_eq_map ω hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) ha hsep hout hX hx
    hnd hJe hJex hXout hxout hndout hJout hJoutx
    (Ks := fun r y ↦
      associativityPerturbation H Hout G G' L (τ r.1) (Complex.equivRealProdCLM.symm r.2) y 1)
    (Kt := fun r y ↦
      associativityPerturbation H Hout G G' L (τ r.1) (Complex.equivRealProdCLM.symm r.2) y
        Complex.I)
    hJeq hJoutq (fun μ hμ ↦ (hend μ hμ).1) (fun μ hμ ↦ (hend μ hμ).2) hd hd₀ hd₀out hJ
    (fun μ hμ z hz ↦ contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts
      hG hGs hG' hG's hL hτ hτc (fun w ↦ u w + d (μ, w)) 1 μ hμ z hz)
    (fun μ hμ z hz ↦ contDiffAt_uncurry_associativityPerturbation_comp_of_eq hH hHs hHout hHouts
      hG hGs hG' hG's hL hτ hτc (fun w ↦ u w + d (μ, w)) Complex.I μ hμ z hz)
    hJt hc hu hF hFout hux hδ huxout hδout hJab (fun _ ↦ by simp only [hτab])
    (fun _ ↦ by simp only [hτab]) hdab hT hFr

end TauCeti.SymplecticForm
