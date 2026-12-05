/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.SemiFredholm
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Path
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart

/-!
# The index of the operator on spheres with moving input ends does not depend on the core data

A sphere with moving input ends has input ends with centers `c i` and nonzero scales `a i`, and an
output end at `∞`; it carries the Hamiltonian perturbation
`TauCeti.Floer.puncturedSpherePerturbation c a H Hout`, and the sphere minus its input punctures is
the plane minus the centers, `U = ℂ ∖ {c i}`. The members of the associativity family of the
pair-of-pants product are Floer data equal to this datum on the ends and different from it over a
compact core.

Let `u` be a `C¹` map on `U` into a finite-dimensional symplectic inner product space `(V, ω)`, and
let `(J, K_s, K_t)` and `(J', K'_s, K'_t)` be two sets of Floer data on `U` with the same end data:
beyond `s = 2` in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of each input end `i` and in
the positive end chart `φ'_∞` of the output end, both are `C¹` families `J_e i (t)` and
`J_out (t)` of almost complex structures, compatible along nondegenerate asymptotic orbits, together
with the components of `puncturedSpherePerturbation c a H Hout`, and `u` solves the Floer equation
there and converges to these orbits. Over the compact core the two sets of data are arbitrary:
`ω`-tame almost complex structures, compatible with `ω` along `u`, and `C¹` (with `C²`
Hamiltonians) along it. This file proves that the realizations `D_u : W^{1,2}_0(U, V) → L²(U, V)`
of the linearized Floer operators of the two sets of data, for the weight
`TauCeti.Floer.movingEndsWeight c`, are Fredholm together
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_movingEnds_data`), and
then have the same index
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_movingEnds_data`). So the index
of the operator along a member of the associativity family is the index of the operator of any
convenient data with the same end data, for instance the perturbation
`puncturedSpherePerturbation c a H Hout` itself, with any structures equal to `J_e i` and `J_out`
on the ends.

The proof follows the route of the pair of pants
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_data`). The two sets
of data are joined by the path of data `(J_μ, K_{s,μ}, K_{t,μ})`, `0 ≤ μ ≤ 1`, whose almost complex
structures run along the path of Cayley coordinates relative to a fixed compatible structure
(`TauCeti.Floer.pathAlmostComplex`) and whose Hamiltonians run along the segment
(`TauCeti.Floer.pathHamiltonian`). Every member is compatible along `u` and is the end data on the
ends, so its operator has finite-dimensional kernel and closed range
(`TauCeti.SymplecticForm.finiteDimensional_ker_floerConformalSobolevOperator_of_movingEnds`,
`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_of_movingEnds`). Since the
sphere is covered by the compact truncation `Σ_2` and the bands of its ends beyond `s = 2`
(`TauCeti.Floer.subset_preimage_puncturedSphereTruncation_union`), the members differ only over
`Σ_2`, and their operators depend continuously on the parameter
(`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_movingEnds_family`). Along a
continuous path of operators with finite-dimensional kernel and closed range the Fredholm property
and the index are constant (`ContinuousOn.isFredholm_of_isPreconnected`,
`ContinuousOn.index_eq_of_isPreconnected`).

The operators also depend continuously on the parameter along a family of maps `u + d(p, ·)` whose
every `d(p, ·)` vanishes near the ends, so that the maps keep the asymptotics of `u` but need not
solve the Floer equation over the core
(`TauCeti.SymplecticForm.continuousOn_floerConformalSobolevOperator_movingEnds_fun_add_family`):
along `u + d(p, ·)` the operator is that along `u` of the data moved by `d(p, ·)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_moved`), and the moved data have
the same end data and the regularity of the original data
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_movingEnds_fun_add_eq_moved_and_endData`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm index of `∂s + J ∂t + S(s, t)`, which depends
  only on the asymptotic operators.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and the associativity of
  the product through families of four-punctured spheres.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold Topology
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ}

omit [Fintype ι] in
/-- Two functions on the plane that agree beyond `s = 2` in the chart of every input end and in the
positive end chart of the output end agree at every point of the plane minus the centers off the
truncation `Σ_2`. -/
private theorem eq_of_notMem_preimage_puncturedSphereTruncation {X : Type*}
    (ha : ∀ i, a i ≠ 0) {f f' : ℝ × ℝ → X}
    (hf : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      f (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) =
        f' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ))
    (hfout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → f (positiveEndChart inf ζ) = f' (positiveEndChart inf ζ))
    {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i)
    (hzK : z ∉ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a 2) :
    f z = f' z := by
  rcases subset_preimage_puncturedSphereTruncation_union ha 2 hz with hK | (hin | hout)
  · exact absurd hK hzK
  · obtain ⟨i, ζ, hζ, rfl⟩ := mem_iUnion.1 hin
    exact hf i ζ hζ.1
  · obtain ⟨ζ, hζ, rfl⟩ := hout
    exact hfout ζ hζ.1

/-- **Continuity of the operators on a sphere with moving input ends along a family of data with
fixed end data.** Let the discs `‖w - c i‖ < ‖a i‖ / 2` of the input ends be pairwise disjoint and
lie in the disc `‖w‖ ≤ 2 exp (2π)`, with nonzero scales, and let the Hamiltonians be jointly `C²`
of period one. Let `(J_p, K_{s,p}, K_{t,p})`, for `p` in a subset `s` of a normed space `P`, be a
family of Floer data on the plane minus the centers which beyond `s = 2` in every end chart are the
same end data: `C¹` families `J_e i (t)` in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of
each input end and `J_out (t)` in the positive end chart `φ'_∞` of the output end, and the
components of `TauCeti.Floer.puncturedSpherePerturbation c a H Hout`. Suppose that the data are `C¹`
(with `C²` Hamiltonians) jointly in the parameter, the domain point and the target point along the
graph of a map `u` which is `C¹` off the centers, at every parameter of `s`, and that beyond `s = 2`
on every end `u` solves the Floer equation of every member, its loops converging uniformly to loops
continuous on `[0, 1]`, with slice defects tending uniformly to zero. Then the realizations
`D_u : W^{1,2}_0 → L²` of the linearized Floer operators of the members, for the weight
`TauCeti.Floer.movingEndsWeight c`, depend continuously on `p ∈ s` in the operator norm. -/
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
    (hFout : ∀ p ∈ s, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p, positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
        (ω.perturbedFDeriv (fun w ↦ Ks (p, w)) (fun w ↦ Kt (p, w)) u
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
      (fun z ↦ Ks (p, z)) (fun z ↦ Kt (p, z)) u) s := by
  have hρ := movingEndsDomain_def c ▸ isWeight_movingEndsWeight c
  -- The data change only over the compact truncation `Σ_2`, a subset of the plane minus the
  -- centers.
  have hKU := preimage_puncturedSphereTruncation_subset (c := c) ha 2
  refine ω.continuousOn_floerConformalSobolevOperator_family hρ.isOpen.measurableSet
    (isCompact_preimage_puncturedSphereTruncation c a 2)
    (J := fun p y ↦ (J p y).toLinearMap.toContinuousLinearMap)
    (fun p hp z hz ↦ hJ p hp z (hKU hz)) (fun p hp z hz ↦ hKs p hp z (hKU hz))
    (fun p hp z hz ↦ hKt p hp z (hKU hz)) (fun z hz ↦ hu z (hKU hz))
    (fun z hz ↦ hρ.continuousOn.continuousAt (hρ.isOpen.mem_nhds (hKU hz)))
    (fun z _ ↦ movingEndsWeight_pos c z) (fun p hp p' hp' z hz hzK ↦ ?_) fun p hp ↦ ?_
  -- Off the truncation `Σ_2` every member is the end data.
  · have hJz : J (p, z) = J (p', z) :=
      eq_of_notMem_preimage_puncturedSphereTruncation (f := fun w ↦ J (p, w))
        (f' := fun w ↦ J (p', w)) ha
        (fun i ζ hζ ↦ (hJeq p hp i ζ hζ).trans (hJeq p' hp' i ζ hζ).symm)
        (fun ζ hζ ↦ (hJoutq p hp ζ hζ).trans (hJoutq p' hp' ζ hζ).symm) hz hzK
    refine ⟨by rw [hJz], ?_, ?_⟩
    · exact eq_of_notMem_preimage_puncturedSphereTruncation (f := fun w ↦ Ks (p, w))
        (f' := fun w ↦ Ks (p', w)) ha
        (fun i ζ hζ ↦ (hK p hp i ζ hζ).1.trans (hK p' hp' i ζ hζ).1.symm)
        (fun ζ hζ ↦ (hKout p hp ζ hζ).1.trans (hKout p' hp' ζ hζ).1.symm) hz hzK
    · exact eq_of_notMem_preimage_puncturedSphereTruncation (f := fun w ↦ Kt (p, w))
        (f' := fun w ↦ Kt (p', w)) ha
        (fun i ζ hζ ↦ (hK p hp i ζ hζ).2.trans (hK p' hp' i ζ hζ).2.symm)
        (fun ζ hζ ↦ (hKout p hp ζ hζ).2.trans (hKout p' hp' ζ hζ).2.symm) hz hzK
  · exact ω.memLp_floerConformalJetCoeff_of_movingEnds hH hHs hHout hHouts ha hsep hout hx hJe
      hxout hJout (J := fun z ↦ J (p, z)) (hJeq p hp) (hJoutq p hp) (hK p hp) (hKout p hp)
      (fun z hz ↦ (hJ p hp z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKs p hp z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKt p hp z hz).comp_prodMap_prodMk_right) hu (hF p hp) (hFout p hp) hux hδ
      huxout hδout

/-- **Moving the maps of a family of data on a sphere with moving input ends is moving its data.**
Let `p ↦ (J_p, K_{s,p}, K_{t,p})`, `p ∈ I`, be a family of data on the sphere minus the centers
and `d` a family of maps, jointly `C^{n+2}` off the centers, with every `d(p, ·)` vanishing near
every point beyond `s = 2` of every end, and let `u` be differentiable off the centers. Along `u`,
the data read at the target point moved by `d(p, z)`, with `K_t` corrected by `-ω(∂t d(p, z), ·)`,
have the operators of the original data along `u + d(p, ·)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_moved`). Beyond `s = 2` on every
end they are the original data, hence the end data. They are `C^n` (with `C^{n+1}` Hamiltonians)
along `u` when the original data are along `u + d(p, ·)`. These are the end, regularity and
operator hypotheses of `continuousOn_floerConformalSobolevOperator_movingEnds_family` and of
`detLineOrientationTransport_floerConformalSobolevOperator_movingEnds_congr` on the moved family. -/
theorem floerConformalSobolevOperator_movingEnds_fun_add_eq_moved_and_endData
    (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ}
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    {Jout : ℝ → V → AlmostComplexStructure V} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : P × (ℝ × ℝ) → V → ℝ} {u : ℝ × ℝ → V}
    {d : P × (ℝ × ℝ) → V} {I : Set P} {n : WithTop ℕ∞}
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
      ContDiffAt ℝ (n + 1 + 1) d (μ, z))
    (hd₀ : ∀ μ ∈ I, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      (fun w ↦ d (μ, w)) =ᶠ[𝓝 (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)] 0)
    (hd₀out : ∀ μ ∈ I, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      (fun w ↦ d (μ, w)) =ᶠ[𝓝 (positiveEndChart inf ζ)] 0)
    (hJ : ∀ μ ∈ I, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ n (fun p : (P × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
        ((μ, z), u z + d (μ, z)))
    (hKs : ∀ μ ∈ I, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ (n + 1) (uncurry Ks) ((μ, z), u z + d (μ, z)))
    (hKt : ∀ μ ∈ I, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ (n + 1) (uncurry Kt) ((μ, z), u z + d (μ, z)))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → DifferentiableAt ℝ u z) :
    (∀ μ ∈ I, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      movedAlmostComplex J d (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) =
        Je i ζ.2) ∧
    (∀ μ ∈ I, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      movedAlmostComplex J d (μ, positiveEndChart inf ζ) = Jout ζ.2) ∧
    (∀ μ ∈ I, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      movedHamiltonian Ks d (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) =
          (fun y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        movedTimeHamiltonian ω Kt d
          (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) =
          fun y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I) ∧
    (∀ μ ∈ I, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      movedHamiltonian Ks d (μ, positiveEndChart inf ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout
            (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        movedTimeHamiltonian ω Kt d (μ, positiveEndChart inf ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout
            (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I) ∧
    (∀ μ ∈ I, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ n (fun p : (P × (ℝ × ℝ)) × V ↦
        (movedAlmostComplex J d p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ (n + 1) (uncurry (movedHamiltonian Ks d)) ((μ, z), u z)) ∧
    (∀ μ ∈ I, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ (n + 1) (uncurry (movedTimeHamiltonian ω Kt d)) ((μ, z), u z)) ∧
    (∀ μ ∈ I, ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (μ, z)) (fun z ↦ Kt (μ, z)) (fun w ↦ u w + d (μ, w)) =
      ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)
        (fun z y ↦ (movedAlmostComplex J d (μ, z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ movedHamiltonian Ks d (μ, z)) (fun z ↦ movedTimeHamiltonian ω Kt d (μ, z)) u) := by
  refine ⟨fun μ hμ i ζ hζ ↦ ?_, fun μ hμ ζ hζ ↦ ?_, fun μ hμ i ζ hζ ↦ ?_, fun μ hμ ζ hζ ↦ ?_,
    fun μ hμ z hz ↦ ?_, fun μ hμ z hz ↦ ?_, fun μ hμ z hz ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [movedAlmostComplex_eq_of_eq_zero J (hd₀ μ hμ i ζ hζ).eq_of_nhds, hJeq μ hμ i ζ hζ]
  · rw [movedAlmostComplex_eq_of_eq_zero J (hd₀out μ hμ ζ hζ).eq_of_nhds, hJoutq μ hμ ζ hζ]
  · rw [movedHamiltonian_eq_of_eq_zero Ks (hd₀ μ hμ i ζ hζ).eq_of_nhds,
      ω.movedTimeHamiltonian_eq_of_eventuallyEq_zero Kt (hd₀ μ hμ i ζ hζ)]
    exact hK μ hμ i ζ hζ
  · rw [movedHamiltonian_eq_of_eq_zero Ks (hd₀out μ hμ ζ hζ).eq_of_nhds,
      ω.movedTimeHamiltonian_eq_of_eventuallyEq_zero Kt (hd₀out μ hμ ζ hζ)]
    exact hKout μ hμ ζ hζ
  · exact contDiffAt_movedAlmostComplex (hJ μ hμ z hz)
      ((hd μ hμ z hz).of_le (le_self_add.trans le_self_add))
  · exact contDiffAt_movedHamiltonian (hKs μ hμ z hz) ((hd μ hμ z hz).of_le le_self_add)
  · exact ω.contDiffAt_movedTimeHamiltonian (hKt μ hμ z hz) (hd μ hμ z hz)
  · -- Along `u + d(μ, ·)` the operator is that of the moved data along `u`.
    refine ω.floerConformalSobolevOperator_fun_add_eq_moved
      (movingEndsDomain_def c ▸ isWeight_movingEndsWeight c).isOpen.measurableSet _ _ _ μ hu
      (fun z hz ↦ ((hd μ hμ z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)) fun z hz ↦ ?_
    exact (((((hKt μ hμ z hz).of_le le_add_self).comp (u z + d (μ, z))
      (contDiffAt_const.prodMk contDiffAt_id)).eventually (by simp)).mono
        fun y hy ↦ hy.differentiableAt (by simp))

/-- **Continuity of the operators on a sphere with moving input ends along a family of data and
maps with fixed end data.** Let the centers, scales, end Hamiltonians, end structures and the
family of data `(J_p, K_{s,p}, K_{t,p})`, `p ∈ s`, be as in
`continuousOn_floerConformalSobolevOperator_movingEnds_family`, and let `d` be a family of maps,
jointly `C³` in `(p, z)` off the centers, with every `d(p, ·)` vanishing near every point beyond
`s = 2` of every end. Suppose that the data are `C¹` (with `C²` Hamiltonians) jointly in the
parameter, the domain point and the target point along the graphs of the maps `u + d(p, ·)`, and
that `u` is `C¹` off the centers and, on the ends, solves the Floer equation of every member with
the asymptotics of `continuousOn_floerConformalSobolevOperator_movingEnds_family`. Then the
realizations `D_{u + d(p, ·)}` of the linearized Floer operators of the members along the maps
`u + d(p, ·)`, which need not solve the Floer equation over the core, depend continuously on
`p ∈ s` in the operator norm.

Along `u + d(p, ·)` the operator is that along `u` of the data moved by `d(p, ·)`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator_fun_add_eq_moved`), and these moved data
are the original data, hence the end data, wherever `d(p, ·)` vanishes nearby. -/
theorem continuousOn_floerConformalSobolevOperator_movingEnds_fun_add_family
    (ω : SymplecticForm V) {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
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
    (hKs : ∀ p ∈ s, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) ((p, z), u z + d (p, z)))
    (hKt : ∀ p ∈ s, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) ((p, z), u z + d (p, z)))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hF : ∀ p ∈ s, ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv (fun w ↦ Ks (p, w)) (fun w ↦ Kt (p, w)) u
          (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ p ∈ s, ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p, positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
        (ω.perturbedFDeriv (fun w ↦ Ks (p, w)) (fun w ↦ Kt (p, w)) u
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
      (fun z ↦ Ks (p, z)) (fun z ↦ Kt (p, z)) fun w ↦ u w + d (p, w)) s := by
  obtain ⟨hJeq', hJoutq', hK', hKout', hJ', hKs', hKt', heq⟩ :=
    floerConformalSobolevOperator_movingEnds_fun_add_eq_moved_and_endData ω (n := 1) hJeq hJoutq hK
      hKout hd hd₀ hd₀out hJ hKs hKt fun z hz ↦ (hu z hz).differentiableAt one_ne_zero
  -- Along `u + d(p, ·)` the operator is that along `u` of the moved data, which have the same end
  -- data and depend continuously on the parameter.
  exact (ω.continuousOn_floerConformalSobolevOperator_movingEnds_family hH hHs hHout hHouts ha hsep
    hout hx hJe hxout hJout hJeq' hJoutq' hK' hKout' hJ' hKs' hKt' hu
    (fun p hp i ζ hζ ↦ isComplexLinearMap_movedAlmostComplex_of_eventuallyEq_zero
      (hd₀ p hp i ζ hζ) (hF p hp i ζ hζ))
    (fun p hp ζ hζ ↦ isComplexLinearMap_movedAlmostComplex_of_eventuallyEq_zero
      (hd₀out p hp ζ hζ) (hFout p hp ζ hζ)) hux hδ huxout hδout).congr heq

/-- **The Fredholm property and the index along a family of data on a sphere with moving input
ends.** Let `(J_μ, K_{s,μ}, K_{t,μ})` be a family of Floer data on the plane minus the centers,
`C¹` (with `C²` Hamiltonians) jointly in the parameter `μ`, the domain point and the target point
along the graph of `u`, compatible with `ω` along `u`, and all equal to the same end data beyond
`s = 2` in every end chart, along which `u` solves the Floer equation and converges to
nondegenerate orbits. If the operator of the data at `μ = 0` is Fredholm, then so is the operator
of the data at `μ = 1`, with the same index. -/
private theorem isFredholm_and_index_eq_of_movingEnds_family (ω : SymplecticForm V)
    {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t)))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ}
    (hJeq : ∀ μ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ μ (ζ : ℝ × ℝ), 2 < ζ.1 → J (μ, positiveEndChart inf ζ) = Jout ζ.2)
    (hK : ∀ μ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ μ (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (μ, positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (μ, positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ μ, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun q : (ℝ × (ℝ × ℝ)) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs : ∀ μ, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) ((μ, z), u z))
    (hKt : ∀ μ, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) ((μ, z), u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hc : ∀ μ, ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J (μ, z) (u z)))
    (hF : ∀ μ i (ζ : ℝ × ℝ), 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ μ (ζ : ℝ × ℝ), 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (μ, positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u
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
    (h : (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (0, z) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks (0, w))
      (fun w ↦ Kt (0, w)) u).IsFredholm) :
    (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (1, z) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks (1, w))
      (fun w ↦ Kt (1, w)) u).IsFredholm ∧
      (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (1, z) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks (1, w))
      (fun w ↦ Kt (1, w)) u).index =
        (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (0, z) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks (0, w))
      (fun w ↦ Kt (0, w)) u).index := by
  -- The operators of the family.
  set T : ℝ → _ := fun μ ↦ ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks (μ, w))
      (fun w ↦ Kt (μ, w)) u
  have hker (μ : ℝ) (_ : μ ∈ Icc (0 : ℝ) 1) : FiniteDimensional ℝ (T μ).ker :=
    finiteDimensional_ker_floerConformalSobolevOperator_of_movingEnds ω hH hHs hHout hHouts ha
      hsep hout hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx (J := fun w ↦ J (μ, w))
      (Ks := fun w ↦ Ks (μ, w)) (Kt := fun w ↦ Kt (μ, w)) (hJeq μ) (hJoutq μ) (hK μ) (hKout μ)
      (fun z hz ↦ (hJ μ z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKs μ z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKt μ z hz).comp_prodMap_prodMk_right) hu (hc μ) (hF μ) (hFout μ) hux hδ
      huxout hδout
  have hrange (μ : ℝ) (_ : μ ∈ Icc (0 : ℝ) 1) : IsClosed ((T μ).range :
      Set (Lp V 2 (volume.restrict {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))) :=
    isClosed_range_floerConformalSobolevOperator_of_movingEnds ω hH hHs hHout hHouts ha
      hsep hout hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx (J := fun w ↦ J (μ, w))
      (Ks := fun w ↦ Ks (μ, w)) (Kt := fun w ↦ Kt (μ, w)) (hJeq μ) (hJoutq μ) (hK μ) (hKout μ)
      (fun z hz ↦ (hJ μ z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKs μ z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKt μ z hz).comp_prodMap_prodMk_right) hu (hc μ) (hF μ) (hFout μ) hux hδ
      huxout hδout
  have hcont : ContinuousOn T (Icc 0 1) :=
    continuousOn_floerConformalSobolevOperator_movingEnds_family ω hH hHs hHout hHouts ha hsep
      hout (fun i ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx i t).continuousAt).continuousOn)
      hJe (continuous_iff_continuousAt.2 fun t ↦ (hxout t).continuousAt).continuousOn hJout
      (fun μ _ ↦ hJeq μ) (fun μ _ ↦ hJoutq μ) (fun μ _ ↦ hK μ) (fun μ _ ↦ hKout μ)
      (fun μ _ ↦ hJ μ) (fun μ _ ↦ hKs μ) (fun μ _ ↦ hKt μ) hu (fun μ _ ↦ hF μ)
      (fun μ _ ↦ hFout μ) hux hδ huxout hδout
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hFred (μ : ℝ) (hμ : μ ∈ Icc (0 : ℝ) 1) : (T μ).IsFredholm :=
    hcont.isFredholm_of_isPreconnected hker hrange isPreconnected_Icc h0 h hμ
  exact ⟨hFred 1 h1, hcont.index_eq_of_isPreconnected hFred isPreconnected_Icc h1 h0⟩

/-- The Fredholm property and the index pass from the data `(J, K_s, K_t)` to the data
`(J', K'_s, K'_t)` with the same end data, along the path of data joining them. -/
private theorem isFredholm_and_index_eq_of_movingEnds_data (ω : SymplecticForm V)
    {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t)))
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    (hJeq' : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq' : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J' (positiveEndChart inf ζ) = Jout ζ.2)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hK' : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout' : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks' (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt' (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hJ' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks') (z, u z))
    (hKt' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt') (z, u z))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJ't : ∀ z y, ω.Tames (J' z y))
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J z (u z)))
    (hc' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J' z (u z)))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hF : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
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
    (h : (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm) :
    (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).IsFredholm ∧
      (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).index =
        (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index := by
  -- The path of data from `(J, K_s, K_t)` at `μ = 0` to `(J', K'_s, K'_t)` at `μ = 1`, in
  -- Cayley coordinates relative to a structure compatible with `ω`.
  have h₀ := hJoutx 0
  -- On the ends both sets of data are the end data, hence so is every member of the path.
  have hin (μ : ℝ) (i : ι) (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) :
      pathAlmostComplex h₀ hJt hJ't (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          = J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) ∧
        pathHamiltonian Ks Ks' (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          = Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) ∧
        pathHamiltonian Kt Kt' (μ, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
          = Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) :=
    ⟨funext fun y ↦ pathAlmostComplex_of_eq h₀ μ
        (congrFun ((hJeq i ζ hζ).trans (hJeq' i ζ hζ).symm) y),
      pathHamiltonian_of_eq μ ((hK i ζ hζ).1.trans (hK' i ζ hζ).1.symm),
      pathHamiltonian_of_eq μ ((hK i ζ hζ).2.trans (hK' i ζ hζ).2.symm)⟩
  have hinf (μ : ℝ) (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) :
      pathAlmostComplex h₀ hJt hJ't (μ, positiveEndChart inf ζ) = J (positiveEndChart inf ζ) ∧
        pathHamiltonian Ks Ks' (μ, positiveEndChart inf ζ) = Ks (positiveEndChart inf ζ) ∧
        pathHamiltonian Kt Kt' (μ, positiveEndChart inf ζ) = Kt (positiveEndChart inf ζ) :=
    ⟨funext fun y ↦ pathAlmostComplex_of_eq h₀ μ
        (congrFun ((hJoutq ζ hζ).trans (hJoutq' ζ hζ).symm) y),
      pathHamiltonian_of_eq μ ((hKout ζ hζ).1.trans (hKout' ζ hζ).1.symm),
      pathHamiltonian_of_eq μ ((hKout ζ hζ).2.trans (hKout' ζ hζ).2.symm)⟩
  have key := isFredholm_and_index_eq_of_movingEnds_family ω hH hHs hHout hHouts ha hsep hout hX
    hx hnd hJe hJex hXout hxout hndout hJout hJoutx (J := pathAlmostComplex h₀ hJt hJ't)
    (Ks := pathHamiltonian Ks Ks') (Kt := pathHamiltonian Kt Kt')
    (fun μ i ζ hζ ↦ (hin μ i ζ hζ).1.trans (hJeq i ζ hζ))
    (fun μ ζ hζ ↦ (hinf μ ζ hζ).1.trans (hJoutq ζ hζ))
    (fun μ i ζ hζ ↦ ⟨(hin μ i ζ hζ).2.1.trans (hK i ζ hζ).1,
      (hin μ i ζ hζ).2.2.trans (hK i ζ hζ).2⟩)
    (fun μ ζ hζ ↦ ⟨(hinf μ ζ hζ).2.1.trans (hKout ζ hζ).1,
      (hinf μ ζ hζ).2.2.trans (hKout ζ hζ).2⟩)
    (fun μ z hz ↦ contDiffAt_pathAlmostComplex h₀ hJt hJ't (p := (μ, z)) (hJ z hz) (hJ' z hz))
    (fun μ z hz ↦ contDiffAt_pathHamiltonian (p := (μ, z)) (hKs z hz) (hKs' z hz))
    (fun μ z hz ↦ contDiffAt_pathHamiltonian (p := (μ, z)) (hKt z hz) (hKt' z hz)) hu
    (fun μ z hz ↦ compatible_pathAlmostComplex h₀ (hc z hz) (hc' z hz))
    (fun μ i ζ hζ ↦ by
      obtain ⟨hJz, hs, ht⟩ := hin μ i ζ hζ
      rw [hJz, ω.perturbedFDeriv_congr u (Ks' := Ks) (Kt' := Kt) hs ht]
      exact hF i ζ hζ)
    (fun μ ζ hζ ↦ by
      obtain ⟨hJz, hs, ht⟩ := hinf μ ζ hζ
      rw [hJz, ω.perturbedFDeriv_congr u (Ks' := Ks) (Kt' := Kt) hs ht]
      exact hFout ζ hζ)
    hux hδ huxout hδout
    (by simpa only [pathAlmostComplex_zero, pathHamiltonian_zero] using h)
  simpa only [pathAlmostComplex_zero, pathAlmostComplex_one, pathHamiltonian_zero,
    pathHamiltonian_one] using key

/-- **The Fredholm property of the operator on a sphere with moving input ends does not depend on
the data over the core.** Let the discs `‖w - c i‖ < ‖a i‖ / 2` of the input ends be pairwise
disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`, with nonzero scales, and let the Hamiltonians
`H i` and `Hout` be jointly `C²` of period one. For each input end `i`, let `x i` be an orbit of
`H i` starting at a nondegenerate fixed point of its time-one map and let `J_e i` be a `C¹` family
of almost complex structures compatible along `x i`; for the output end, let `x_out` and `J_out` be
the same data for the Hamiltonian `H'(t, y) = -Hout(-t, y)` of the output end read in its positive
end chart. Let `(J, K_s, K_t)` and `(J', K'_s, K'_t)` be Floer data on the plane minus the centers
`c i`, with `ω`-tame almost complex structures, `C¹` (with `C²` Hamiltonians) along the graph of a
map `u` which is `C¹` there, and `ω`-compatible along it. Suppose that beyond `s = 2` in the chart
`ψ_i = realChart (z ↦ c i + a i φ₀(z))` of each input end and in the positive end chart `φ'_∞` of
the output end both sets of data are the end data: the structures are `J_e i (t)` and `J_out (t)`
and the perturbation is `TauCeti.Floer.puncturedSpherePerturbation c a H Hout`. Suppose also that
`u` solves the Floer equation of `(J, K_s, K_t)` there, with loops converging uniformly to the
orbits and slice defects tending uniformly to zero. Then the realization `D_u : W^{1,2}_0 → L²` of
the linearized Floer operator of the first data, for the weight `TauCeti.Floer.movingEndsWeight c`,
is Fredholm if and only if that of the second data is. -/
theorem isFredholm_floerConformalSobolevOperator_iff_of_movingEnds_data (ω : SymplecticForm V)
    {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t)))
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    (hJeq' : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq' : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J' (positiveEndChart inf ζ) = Jout ζ.2)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hK' : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout' : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks' (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt' (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hJ' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks') (z, u z))
    (hKt' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt') (z, u z))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJ't : ∀ z y, ω.Tames (J' z y))
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J z (u z)))
    (hc' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J' z (u z)))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hF : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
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
    (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ↔
      (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).IsFredholm := by
  refine ⟨fun h ↦ (isFredholm_and_index_eq_of_movingEnds_data ω hH hHs hHout hHouts ha hsep hout
    hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx hJeq hJoutq hJeq' hJoutq' hK hKout hK'
    hKout' hJ hKs hKt hJ' hKs' hKt' hJt hJ't hc hc' hu hF hFout hux hδ huxout hδout
    h).1, fun h ↦ ?_⟩
  -- On the ends the two sets of data agree, so `u` solves the Floer equation of the second data
  -- there.
  refine (isFredholm_and_index_eq_of_movingEnds_data ω hH hHs hHout hHouts ha hsep hout hX hx hnd
    hJe hJex hXout hxout hndout hJout hJoutx hJeq' hJoutq' hJeq hJoutq hK' hKout' hK hKout hJ' hKs'
    hKt' hJ hKs hKt hJ't hJt hc' hc hu (fun i ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_) hux hδ huxout hδout h).1
  · rw [(hJeq' i ζ hζ).trans (hJeq i ζ hζ).symm, ω.perturbedFDeriv_congr u (Ks' := Ks) (Kt' := Kt)
      ((hK' i ζ hζ).1.trans (hK i ζ hζ).1.symm) ((hK' i ζ hζ).2.trans (hK i ζ hζ).2.symm)]
    exact hF i ζ hζ
  · rw [(hJoutq' ζ hζ).trans (hJoutq ζ hζ).symm, ω.perturbedFDeriv_congr u (Ks' := Ks) (Kt' := Kt)
      ((hKout' ζ hζ).1.trans (hKout ζ hζ).1.symm) ((hKout' ζ hζ).2.trans (hKout ζ hζ).2.symm)]
    exact hFout ζ hζ

/-- **The index of the operator on a sphere with moving input ends does not depend on the data
over the core.** Under the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_movingEnds_data`, if the
realization `D_u : W^{1,2}_0 → L²` of the linearized Floer operator of the first data is Fredholm,
then that of the second data has the same index. -/
theorem index_floerConformalSobolevOperator_eq_of_movingEnds_data (ω : SymplecticForm V)
    {H : ι → ℝ → V → ℝ} {Hout : ℝ → V → ℝ} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {L : ι → ℝ≥0}
    (hX : ∀ i, LipschitzWith (L i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : ι → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : ι → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Lout : ℝ≥0}
    (hXout : LipschitzWith Lout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t)))
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    (hJeq' : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Je i ζ.2)
    (hJoutq' : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J' (positiveEndChart inf ζ) = Jout ζ.2)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hK : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    (hK' : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = (fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = fun y ↦
          puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm
            (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout' : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks' (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt' (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation c a H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hJ' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Ks') (z, u z))
    (hKt' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 2 (uncurry Kt') (z, u z))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJ't : ∀ z y, ω.Tames (J' z y))
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J z (u z)))
    (hc' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ω.Compatible (J' z (u z)))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 1 u z)
    (hF : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv Ks Kt u
        (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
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
    (h : (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm) :
    (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).index =
      (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index :=
  (isFredholm_and_index_eq_of_movingEnds_data ω hH hHs hHout hHouts ha hsep hout hX hx hnd hJe
    hJex hXout hxout hndout hJout hJoutx hJeq hJoutq hJeq' hJoutq' hK hKout hK' hKout' hJ hKs hKt
    hJ' hKs' hKt' hJt hJ't hc hc' hu hF hFout hux hδ huxout hδout h).2

end TauCeti.SymplecticForm
