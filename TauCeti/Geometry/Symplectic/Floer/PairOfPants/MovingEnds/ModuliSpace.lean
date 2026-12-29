/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
import TauCeti.Analysis.Complex.ThricePuncturedSphere.Exchange
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds.LoopLimit
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# Floer solutions on spheres with moving input ends

The operations of Floer homology with several inputs, and the homotopies between their composites,
count solutions of the Floer equation on spheres with one output end at `∞` and input ends at
finitely many points `c i` of the plane, read through end lifts `z ↦ c i + a i φ₀(z)` with scales
`a i ≠ 0`. The positions and scales vary with the member of a family of such spheres, as in the
family between the two composites of the pair-of-pants product.

Let `K` be a perturbation on the sphere `S = ℂ ∖ {c i}` with values in the functions on a manifold
`M` with a nondegenerate two-form `ω`, and `J(z, ·)`, `z ∈ S`, almost complex structures on `M`. A
**Floer solution** on `S` with asymptotic loops `x i` at the inputs and `xout` at the output
(`TauCeti.SmoothTwoForm.IsFloerPuncturedSphere`) is a `C¹` map `u : S → M` which solves
`(du - X_K)^{0,1} = 0`, has finite energy, and whose loops along every end converge to the loop of
this end. The inputs are read at the height `s → ∞` and the output at the height `s → -∞`, both with
the time of the end, so the output loop is not reversed.

If `M` is closed, `K` is `H_i(t) dt` far out on the input end `i` and `Hout(t) dt` far out on the
output end, and `J` is tamed by `ω` and does not depend on the height far out on the ends, then the
asymptotic loops are one-periodic orbits of the `H_i` and of `Hout`, and the convergence holds in
`C¹`. Nothing is assumed of the orbits, neither that they are nondegenerate nor that they are
contractible.

## Main definitions

* `TauCeti.SmoothTwoForm.IsFloerPuncturedSphere ω c a K J x xout u`: `u` is a Floer solution on the
  sphere with input ends `(c i, a i)`, with asymptotic loops `x i` and `xout`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsFloerPuncturedSphere`:

* `congr`: only the values of the map on the sphere matter.
* `tendsto_input_orbitLoop` and `tendsto_output_orbitLoop`: when the asymptotic loops are
  contractible orbits, the loops along the ends converge to the loops of the orbits.
* `contMDiffOn`: Floer solutions are smooth, for smooth `K` and `J`.
* `mem_periodicSolutions_and_hasLoopLimit_input` and
  `mem_periodicSolutions_and_hasLoopLimit_output`: the asymptotic loops are orbits, and the loops
  along the ends converge to them with their velocities.
* `setIntegral_floerEnergyDensity_nonneg`: the energy is nonnegative, for tamed `J`.

In the namespace `TauCeti.SmoothTwoForm`:

* `isFloerPuncturedSphere_iff_isFloerPairOfPants`: for the two input ends of the pair of pants these
  are the Floer pairs of pants, with the output loop run forwards.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of punctured spheres with cylindrical ends and their
  families.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the convergence of finite-energy solutions to orbits.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

/-- **Floer solutions on a sphere with moving input ends.** Let `S` be the plane minus the centers
`c i` of the input ends, read in real coordinates. The map `u : ℝ × ℝ → M` is a Floer solution on
`S` with asymptotic loops `x i` at the inputs and `xout` at the output, for the perturbation `K` and
the almost complex structures `J(z, ·)`, if on `S` it is `C¹`, solves the Floer equation
`(du - X_K)^{0,1} = 0`, and has finite energy; if along the input end `i`, read through its end lift
`z ↦ c i + a i φ₀(z)`, the loops at height `s` converge to `x i` as `s → ∞`; and if along the output
end, read in its end chart, the loops at height `s` converge to `xout` as `s → -∞`, all locally
uniformly in the time `t`. The values of `u` off `S` play no role. -/
structure IsFloerPuncturedSphere (ω : SmoothTwoForm I M) (c a : ι → ℂ) (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (x : ι → ℝ → M)
    (xout : ℝ → M) (u : ℝ × ℝ → M) : Prop where
  /-- The map is `C¹` on the sphere. -/
  contMDiffOn_one : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (movingEndsDomain c)
  /-- The map solves the Floer equation, `(du - X_K)^{0,1} = 0`, on the sphere. -/
  isComplexLinearMap : ∀ z ∈ movingEndsDomain c,
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap
  /-- The energy density is integrable over the sphere. -/
  integrableOn : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u) (movingEndsDomain c)
  /-- Along every input end the loops converge to the loop of this end, locally uniformly in `t`. -/
  tendsto_input : ∀ i t, Tendsto (u ∘ realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z))
    (atTop ×ˢ 𝓝 t) (𝓝 (x i t))
  /-- Along the output end the loops converge to its loop, locally uniformly in `t`. -/
  tendsto_output : ∀ t, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 t) (𝓝 (xout t))

namespace IsFloerPuncturedSphere

variable {ω : SmoothTwoForm I M} {c a : ι → ℂ} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {x : ι → ℝ → M}
  {xout : ℝ → M} {u u' : ℝ × ℝ → M}

/-- Being a Floer solution on a sphere with moving input ends only depends on the values of the map
on the sphere, if the scales of the input ends are nonzero. -/
theorem congr [Finite ι] (hu : IsFloerPuncturedSphere ω c a K J x xout u) (ha : ∀ i, a i ≠ 0)
    (h : EqOn u u' (movingEndsDomain c)) : IsFloerPuncturedSphere ω c a K J x xout u' := by
  have hS := isOpen_movingEndsDomain c
  refine ⟨hu.contMDiffOn_one.congr h.symm, fun z hz ↦ ?_, ?_, fun i t ↦ ?_, fun t ↦ ?_⟩
  · exact ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _
      (h.symm.eventuallyEq_of_mem (hS.mem_nhds hz)) (hu.isComplexLinearMap z hz)
  · exact hu.integrableOn.congr_fun (fun z hz ↦ ω.floerEnergyDensity_congr_of_eventuallyEq _ _
      (h.eventuallyEq_of_mem (hS.mem_nhds hz))) hS.measurableSet
  · -- The input end lies in the sphere beyond some height.
    obtain ⟨b, hb⟩ := exists_forall_realChart_add_mul_positiveEndChart_mem_sdiff .zero (ha i)
      (c' := c i) c ∅
    refine (hu.tendsto_input i t).congr' ?_
    filter_upwards [(eventually_gt_atTop b).prod_inl (𝓝 t)] with w hw
    have := (hb w hw).1
    rw [realChart_add_mul_positiveEndChart_zero] at this
    exact h this
  · -- So does the output end.
    obtain ⟨b, hb⟩ := exists_forall_realChart_add_mul_positiveEndChart_mem_sdiff .inf one_ne_zero
      (c' := 0) c ∅
    refine (hu.tendsto_output t).congr' ?_
    filter_upwards [(eventually_lt_atBot (-b)).prod_inl (𝓝 t)] with w hw
    have := (hb (-w.1, -w.2) (lt_neg.1 hw)).1
    rw [TauCeti.Complex.realChart_zero_add_one_mul, positiveEndChart_inf] at this
    exact h (by simpa using this)

/-- The energy of a Floer solution on a sphere with moving input ends is nonnegative, for tamed
almost complex structures. -/
theorem setIntegral_floerEnergyDensity_nonneg [Finite ι]
    (hu : IsFloerPuncturedSphere ω c a K J x xout u) (hω : ω.IsNondegenerate)
    (hJt : ∀ z ∈ movingEndsDomain c, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) :
    0 ≤ ∫ z in movingEndsDomain c, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z :=
  setIntegral_nonneg (isOpen_movingEndsDomain c).measurableSet fun z hz ↦
    floerEnergyDensity_nonneg hω (hJt z hz _) (hu.isComplexLinearMap z hz)

/-- Along an input end, a Floer solution whose asymptotic loops are contractible orbits converges to
the loop of its orbit. -/
theorem tendsto_input_orbitLoop {X : ι → ℝ → (x : M) → TangentSpace I x}
    {Xout : ℝ → (x : M) → TangentSpace I x} {x : ∀ i, contractiblePeriodicSolutions (X i) 1}
    {y : contractiblePeriodicSolutions Xout 1}
    (hu : IsFloerPuncturedSphere ω c a K J (fun i ↦ (x i).val) y.val u) (i : ι)
    (t : unitInterval) :
    Tendsto (u ∘ realChart (fun w ↦ c i + a i * zero.cylindricalEndLift w)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (orbitLoop (x i) t)) := by
  simpa only [orbitLoop_apply] using hu.tendsto_input i t

/-- Along the output end, a Floer solution whose asymptotic loops are contractible orbits converges
to the loop of its orbit. -/
theorem tendsto_output_orbitLoop {X : ι → ℝ → (x : M) → TangentSpace I x}
    {Xout : ℝ → (x : M) → TangentSpace I x} {x : ∀ i, contractiblePeriodicSolutions (X i) 1}
    {y : contractiblePeriodicSolutions Xout 1}
    (hu : IsFloerPuncturedSphere ω c a K J (fun i ↦ (x i).val) y.val u) (t : unitInterval) :
    Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop y t)) := by
  simpa only [orbitLoop_apply] using hu.tendsto_output t

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **Floer solutions on a sphere with moving input ends are smooth**, for smooth `K` and `J`, by
elliptic regularity. -/
theorem contMDiffOn [Finite ι] (hu : IsFloerPuncturedSphere ω c a K J x xout u)
    (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ movingEndsDomain c, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (movingEndsDomain c ×ˢ (extChartAt I α).target)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u (movingEndsDomain c) :=
  have hX (v : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤)
    (fun z hz x ↦ hK z hz x v) α
  ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv (isOpen_movingEndsDomain c) hJ
    (hX 1) (hX Complex.I) hu.contMDiffOn_one hu.isComplexLinearMap

variable [T2Space M] [CompactSpace M] {T₀ : ℝ}

/-- **The input ends of a Floer solution.** Let `u` be a Floer solution on a sphere with moving
input ends, with values in a closed manifold, for smooth `K` and smooth tamed `J`. Suppose that on
the input end `i`, of nonzero scale, `K` is `Hq(t) dt` and `J` is a structure `Jq(t, x)` beyond the
height `T₀`, for a smooth Hamiltonian `Hq` of period one. Then the asymptotic loop of this end is a
one-periodic orbit of `Hq`, and the loops of `u` along the end converge to it together with their
velocities. -/
theorem mem_periodicSolutions_and_hasLoopLimit_input [Finite ι]
    (hu : IsFloerPuncturedSphere ω c a K J x xout u) (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ movingEndsDomain c, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (movingEndsDomain c ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ movingEndsDomain c, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {i : ι} (ha : a i ≠ 0) {Hq : ℝ → M → ℝ}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hKi : ∀ z x v, T₀ ≤ z.re → K (c i + a i * zero.cylindricalEndLift z) x
      (a i * (deriv zero.cylindricalEndLift z * v)) = v.im * Hq z.im x)
    (hH : Periodic Hq 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hq))
    (hJi : ∀ s t x, T₀ ≤ s →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) x = Jq t x) :
    x i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hq t)) 1 ∧
      HasLoopLimit I (u ∘ realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z)) (x i) := by
  obtain ⟨b, hb⟩ := exists_forall_realChart_add_mul_positiveEndChart_mem_sdiff .zero ha
    (c' := c i) c ∅
  have hT₀ : T₀ ≤ max (max T₀ 1) b := (le_max_left _ _).trans (le_max_left _ _)
  have h := hω.mem_periodicSolutions_and_hasLoopLimit_realChart_add_mul_endChart
    (H := fun _ ↦ Hq) (q := .zero) ha (T := max (max T₀ 1) b)
    (fun w x hw ↦ comp_mul_eq_smul_endAngularForm_of_cylindricalEndLift_zero hKi
      (one_pos.trans_le ((le_max_right _ _).trans (le_max_left _ _))) hT₀ hw x) hH hHs
    (isOpen_movingEndsDomain c) (fun ζ hζ ↦ (hb ζ ((le_max_right _ _).trans_lt hζ)).1)
    (hu.contMDiffOn hω hK hJ) hJ hJt (Jq := Jq)
    (fun s t x hs ↦ by
      rw [realChart_add_mul_positiveEndChart_zero]
      exact hJi s t x (hT₀.trans hs))
    hu.isComplexLinearMap hu.integrableOn (y := x i) (fun t ↦
      ((hu.tendsto_input i t).comp (tendsto_id.prodMk tendsto_const_nhds)).congr fun s ↦ by
        simp [realChart_add_mul_endChart_zero])
  simpa only [endSign_zero, one_mul, Prod.mk.eta, realChart_add_mul_endChart_zero, comp_def]
    using h

/-- **The output end of a Floer solution.** Let `u` be a Floer solution on a sphere with moving
input ends, with values in a closed manifold, for smooth `K` and smooth tamed `J`. Suppose that on
the output end `K` is `Hout(t) dt` and `J` is a structure `Jout(t, x)` beyond the height `T₀`, for a
smooth Hamiltonian `Hout` of period one. Then the asymptotic loop of the output is a one-periodic
orbit of `Hout`, and the loops of `u` along the output end converge to it together with their
velocities. -/
theorem mem_periodicSolutions_and_hasLoopLimit_output [Finite ι]
    (hu : IsFloerPuncturedSphere ω c a K J x xout u) (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ movingEndsDomain c, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (movingEndsDomain c ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ movingEndsDomain c, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Hout : ℝ → M → ℝ} {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hKout : ∀ z x v, z.re ≤ -T₀ →
      K (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout))
    (hJout : ∀ s t x, T₀ ≤ s → J (endChart inf (-s, t)) x = Jout t x) :
    xout ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1 ∧
      HasLoopLimit I (fun z ↦ u (endChart inf (-z.1, z.2))) xout := by
  obtain ⟨b, hb⟩ := exists_forall_realChart_add_mul_positiveEndChart_mem_sdiff .inf one_ne_zero
    (c' := 0) c ∅
  have hT₀ : T₀ ≤ max (max T₀ 1) b := (le_max_left _ _).trans (le_max_left _ _)
  have h := hω.mem_periodicSolutions_and_hasLoopLimit_realChart_add_mul_endChart
    (H := fun _ ↦ Hout) (q := .inf) one_ne_zero (c := 0) (T := max (max T₀ 1) b)
    (fun w x hw ↦ comp_mul_eq_smul_endAngularForm_of_cylindricalEndLift_inf hKout
      (one_pos.trans_le ((le_max_right _ _).trans (le_max_left _ _))) hT₀ hw x) hHout hHouts
    (isOpen_movingEndsDomain c) (fun ζ hζ ↦ (hb ζ ((le_max_right _ _).trans_lt hζ)).1)
    (hu.contMDiffOn hω hK hJ) hJ hJt (Jq := fun t ↦ Jout (-t))
    (fun s t x hs ↦ by
      rw [TauCeti.Complex.realChart_zero_add_one_mul, positiveEndChart_inf]
      exact hJout s (-t) x (hT₀.trans hs))
    hu.isComplexLinearMap hu.integrableOn (y := xout) (fun t ↦
      ((hu.tendsto_output t).comp (tendsto_neg_atTop_atBot.prodMk tendsto_const_nhds)).congr
        fun s ↦ by rw [TauCeti.Complex.realChart_zero_add_one_mul]; simp)
  rw [TauCeti.Complex.realChart_zero_add_one_mul_eq_id] at h
  simpa only [endSign_inf, neg_mul, one_mul, id_eq] using h

end IsFloerPuncturedSphere

/-- **Floer pairs of pants are Floer solutions on a sphere with two input ends.** The pair of pants
`ℂ ∖ {0, 1}` is the sphere with input ends centered at `0` and `1`, of scales `1` and `-1`, and a
Floer pair of pants with asymptotic loops `x_q`, read in the positive end charts, is a Floer
solution on this sphere whose output loop is `x_∞` run backwards. -/
theorem isFloerPuncturedSphere_iff_isFloerPairOfPants {ω : SmoothTwoForm I M}
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {x : Puncture → ℝ → M} {u : ℝ × ℝ → M} :
    IsFloerPuncturedSphere ω ![0, 1] ![1, -1] K J ![x .zero, x .one] (fun t ↦ x .inf (-t)) u ↔
      IsFloerPairOfPants ω K J x u := by
  have hS : movingEndsDomain ![0, 1] = thricePuncturedSphereReal := by
    ext z
    simp [movingEndsDomain, mem_thricePuncturedSphereReal_iff]
  have h₀ : realChart (fun z ↦ 0 + 1 * zero.cylindricalEndLift z) = positiveEndChart .zero := by
    funext z
    simp [TauCeti.Complex.realChart_apply, positiveEndChart_apply, endChart_apply]
  have h₁ : realChart (fun z ↦ 1 + -1 * zero.cylindricalEndLift z) = positiveEndChart .one := by
    funext z
    simp [TauCeti.Complex.realChart_apply, positiveEndChart_apply, endChart_apply,
      ← one_sub_cylindricalEndLift_zero, ← sub_eq_add_neg, -cylindricalEndLift_zero,
      -cylindricalEndLift_one]
  -- The half-plane `s → -∞` of the output end is that of the positive end chart turned by `π`.
  have hinf (t : ℝ) : Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (-t)) (𝓝 (x .inf t)) ↔
      Tendsto (u ∘ positiveEndChart .inf) (atTop ×ˢ 𝓝 t) (𝓝 (x .inf t)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (h.comp (tendsto_neg_atTop_atBot.prodMap (continuous_neg.tendsto t))).congr
        fun ⟨s, t⟩ ↦ by simp [positiveEndChart_inf]
    · have hn := continuous_neg.tendsto (-t)
      rw [neg_neg] at hn
      exact (h.comp (tendsto_neg_atBot_atTop.prodMap hn)).congr fun ⟨s, t⟩ ↦ by
        simp [positiveEndChart_inf]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [hS] at h1 h2 h3
    refine ⟨h1, h2, h3, fun q t ↦ ?_⟩
    cases q
    · exact h₀ ▸ h4 0 t
    · exact h₁ ▸ h4 1 t
    · exact (hinf t).1 (by simpa using h5 (-t))
  · rintro ⟨h1, h2, h3, h4⟩
    rw [← hS] at h1 h2 h3
    refine ⟨h1, h2, h3, fun i t ↦ ?_, fun t ↦ by simpa using (hinf (-t)).2 (h4 .inf (-t))⟩
    fin_cases i
    exacts [h₀.symm ▸ h4 .zero t, h₁.symm ▸ h4 .one t]

end TauCeti.SmoothTwoForm
