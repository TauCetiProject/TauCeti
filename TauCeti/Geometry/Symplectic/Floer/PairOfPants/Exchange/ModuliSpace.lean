/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds.LoopLimit

/-!
# Floer pairs of pants with a recentred output end

The pair-of-pants product is graded commutative because the product of `a` and `b` and the product
of `b` and `a` are joined by a family of Floer data on `S = ℂ ∖ {0, 1}` whose output end moves: the
member `c ∈ [0, 1]` of the input-exchange family (`TauCeti.Floer.exchangePerturbation`) is
`H_∞(t) dt` far out in the end chart `z ↦ c + φ_∞(z)` of `∞`, centred at `c`. The chain homotopy
counts pairs of a parameter `c` and a solution of the Floer equation of the member `c`.

This file introduces these solutions, for every perturbation `K` on `S`. A **Floer pair of pants
recentred at `c`** with asymptotic loops `x_q`
(`TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants`) is a `C¹` map `u : S → M` which solves
`(du - X_K)^{0,1} = 0`, has finite energy, and whose loops converge to `x_0` and `x_1` along the
input ends and to `x_∞` along the output end recentred at `c`.
Every loop is read with the time of its end, so all three loops are orbits of the Hamiltonians `H_q`
themselves, and the output loop is not reversed. For `c = 0` these are the Floer pairs of pants
`TauCeti.SmoothTwoForm.IsFloerPairOfPants`, up to the reversal of the output loop in the definition
of the latter.

If `M` is closed, `K` is `H_q(t) dt` far out on the ends, and `J` is tame and does not depend on the
height far out on the ends, then the asymptotic loops are one-periodic orbits of the `H_q` and the
loops of `u` converge to them together with their velocities. The orbits need not be nondegenerate.

## Main definitions

* `TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants ω c K J x u`: `u` is a Floer pair of pants
  with the output end recentred at `c` and asymptotic loops `x_q`.

## Main results

* `TauCeti.SmoothTwoForm.isRecenteredFloerPairOfPants_zero_iff`: at `c = 0` these are the Floer
  pairs of pants.

In the namespace `TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants`:

* `congr`: only the values of the map on `S` matter.
* `contMDiffOn`: the solutions are smooth, for smooth `K` and `J`.
* `setIntegral_floerEnergyDensity_nonneg`: the energy is nonnegative, for tame `J`.
* `mem_periodicSolutions_input` and `mem_periodicSolutions_output`: the asymptotic loops are orbits.
* `hasLoopLimit_input` and `hasLoopLimit_output`: the loops of the solution converge to them in
  `C¹`.

The statements about one end only assume that `K` and `J` are cylindrical on that end.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the convergence of finite-energy solutions to orbits.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

/-- **Floer pairs of pants with a recentred output end.** Let `S = ℂ ∖ {0, 1}`, read in real
coordinates, and `c ∈ ℝ`. The map `u : ℝ × ℝ → M` is a Floer pair of pants recentred at `c` with
asymptotic loops `x_q`, for the perturbation `K` and the almost complex structures `J(z, ·)`, if on
`S` it is `C¹`, solves the Floer equation `(du - X_K)^{0,1} = 0`, and has finite energy; if along
each input end `q` the loops `t ↦ u(φ_q(s, t))` converge to `x_q` as `s → ∞`; and if along the
output end the loops `t ↦ u(φ_∞(s, t) + c)` converge to `x_∞` as `s → -∞`, all locally uniformly
in `t`. The values of `u` off `S` play no role. -/
structure IsRecenteredFloerPairOfPants (ω : SmoothTwoForm I M) (c : ℝ) (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (x : Puncture → ℝ → M)
    (u : ℝ × ℝ → M) : Prop where
  /-- The map is `C¹` on the pair of pants. -/
  contMDiffOn_one : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal
  /-- The map solves the Floer equation, `(du - X_K)^{0,1} = 0`, on the pair of pants. -/
  isComplexLinearMap : ∀ z ∈ thricePuncturedSphereReal,
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap
  /-- The energy density is integrable over the pair of pants. -/
  integrableOn : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal
  /-- Along an input end the loops converge to the loop of this end, locally uniformly in `t`. -/
  tendsto_input : ∀ q ≠ .inf, ∀ t, Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 t) (𝓝 (x q t))
  /-- Along the output end recentred at `c` the loops converge to its loop, locally uniformly in
  `t`. -/
  tendsto_output : ∀ t, Tendsto (fun z ↦ u (endChart .inf z + (c, 0))) (atBot ×ˢ 𝓝 t)
    (𝓝 (x .inf t))

variable {ω : SmoothTwoForm I M} {c : ℝ} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {x : Puncture → ℝ → M}
  {u u' : ℝ × ℝ → M}

/-- **Without recentring these are the Floer pairs of pants.** The asymptotic loops of
`TauCeti.SmoothTwoForm.IsFloerPairOfPants` are read in the positive end charts, which run the output
loop backwards. -/
theorem isRecenteredFloerPairOfPants_zero_iff :
    IsRecenteredFloerPairOfPants ω 0 K J x u ↔
      IsFloerPairOfPants ω K J (fun q t ↦ x q (q.endSign * t)) u := by
  have hin {q : Puncture} (hq : q ≠ .inf) (t : ℝ) :
      Tendsto (u ∘ positiveEndChart q) (atTop ×ˢ 𝓝 t) (𝓝 (x q (q.endSign * t))) ↔
        Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 t) (𝓝 (x q t)) := by
    rw [positiveEndChart_of_endSign_eq_one (endSign_eq_one hq), endSign_eq_one hq, one_mul]
  refine ⟨fun h ↦ ⟨h.contMDiffOn_one, h.isComplexLinearMap, h.integrableOn, fun q t ↦ ?_⟩,
    fun h ↦ ⟨h.contMDiffOn_one, h.isComplexLinearMap, h.integrableOn,
      fun q hq t ↦ (hin hq t).1 (h.tendsto q t), fun t ↦ ?_⟩⟩
  · rcases eq_or_ne q .inf with rfl | hq
    · have h' := (h.tendsto_output (-t)).comp
        (tendsto_neg_atTop_atBot.prodMap (continuous_neg.tendsto t))
      rw [endSign_inf, neg_one_mul]
      exact h'.congr fun z ↦ by simp [Prod.map, ← positiveEndChart_inf, Prod.mk_zero_zero]
    · exact (hin hq t).2 (h.tendsto_input q hq t)
  · have h' := (h.tendsto .inf (-t)).comp
      (tendsto_neg_atBot_atTop.prodMap (continuous_neg.tendsto t))
    rw [endSign_inf, neg_one_mul, neg_neg] at h'
    exact h'.congr fun z ↦ by simp [Prod.map, positiveEndChart_inf, Prod.mk_zero_zero]

namespace IsRecenteredFloerPairOfPants

/-- Being a Floer pair of pants recentred at `c` only depends on the values of the map on `S`. -/
theorem congr (hu : IsRecenteredFloerPairOfPants ω c K J x u)
    (h : EqOn u u' thricePuncturedSphereReal) : IsRecenteredFloerPairOfPants ω c K J x u' := by
  have hS := isOpen_thricePuncturedSphereReal
  refine ⟨hu.contMDiffOn_one.congr h.symm, fun z hz ↦ ?_, ?_, fun q hq t ↦ ?_, fun t ↦ ?_⟩
  · exact ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _
      (h.symm.eventuallyEq_of_mem (hS.mem_nhds hz)) (hu.isComplexLinearMap z hz)
  · exact hu.integrableOn.congr_fun (fun z hz ↦ ω.floerEnergyDensity_congr_of_eventuallyEq _ _
      (h.eventuallyEq_of_mem (hS.mem_nhds hz))) hS.measurableSet
  · refine (hu.tendsto_input q hq t).congr' ?_
    filter_upwards [(eventually_ge_atTop 0).prod_inl (𝓝 t)] with w hw
    exact h (endChart_mem_thricePuncturedSphereReal_of_nonneg hq hw _)
  · obtain ⟨T, hT⟩ := exists_forall_positiveEndChart_inf_add_mem_sdiff c ∅
    refine (hu.tendsto_output t).congr' ?_
    filter_upwards [(eventually_lt_atBot (-T)).prod_inl (𝓝 t)] with w hw
    have := (hT (-w) (lt_neg_of_lt_neg hw)).1
    rw [← Prod.mk.eta (p := -w), positiveEndChart_inf] at this
    exact h (by simpa using this)

/-- The energy of a recentred Floer pair of pants is nonnegative, for tame almost complex
structures. -/
theorem setIntegral_floerEnergyDensity_nonneg (hu : IsRecenteredFloerPairOfPants ω c K J x u)
    (hω : ω.IsNondegenerate)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) :
    0 ≤ ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z :=
  hω.setIntegral_floerEnergyDensity_nonneg isOpen_thricePuncturedSphereReal.measurableSet hJt
    hu.isComplexLinearMap

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **Recentred Floer pairs of pants are smooth** on `S`, for smooth `K` and `J`, by elliptic
regularity. -/
theorem contMDiffOn (hu : IsRecenteredFloerPairOfPants ω c K J x u) (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal :=
  hω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_thricePuncturedSphereReal hJ
    (fun z hz x ↦ hK z hz x 1) (fun z hz x ↦ hK z hz x Complex.I) hu.contMDiffOn_one
    hu.isComplexLinearMap

/-! ### Convergence to the orbits -/

section Ends

variable [T2Space M] [CompactSpace M]

variable {H : Puncture → ℝ → M → ℝ} {T₀ T₁ : ℝ}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hu : IsRecenteredFloerPairOfPants ω c K J x u) (hω : ω.IsNondegenerate)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))

include hu hω hK hJ hJt

/-- The orbit and the `C¹` convergence at an input end, an end read through the identity. -/
private theorem mem_periodicSolutions_and_hasLoopLimit_input {q : Puncture} (hq : q ≠ .inf)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJe : ∀ s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x) :
    x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 ∧
      HasLoopLimit I (u ∘ endChart q) (x q) := by
  have hA (z : ℝ × ℝ) : realChart (fun w : ℂ ↦ ((0 : ℝ) : ℂ) + 1 * w) z = z := by
    rw [TauCeti.Complex.realChart_ofReal_add_one_mul, Prod.mk_zero_zero, add_zero]
  have h := hω.mem_periodicSolutions_and_hasLoopLimit_realChart_add_mul_endChart (H := H) (q := q)
    (K := K) (c := ((0 : ℝ) : ℂ)) (T := max (max T₀ T₁) 0) (Jq := Jq) (y := x q) one_ne_zero
    (fun w x hw ↦ by
      rw [← hKH w x ((le_max_left _ _).trans ((le_max_left _ _).trans hw))]
      ext v
      simp)
    hH hHs isOpen_thricePuncturedSphereReal
    (fun ζ hζ ↦ by
      rw [hA]
      exact positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ))
    (hu.contMDiffOn hω hK hJ) hJ hJt
    (fun s t x hs ↦ by
      rw [hA]
      exact hJe s t x ((le_max_right _ _).trans ((le_max_left _ _).trans hs)))
    hu.isComplexLinearMap hu.integrableOn
    fun t ↦ by
      simp only [hA]
      simpa only [endSign_eq_one hq, one_mul, comp_def, id_eq] using
        (hu.tendsto_input q hq t).comp (tendsto_id.prodMk tendsto_const_nhds)
  simp only [hA] at h
  simpa only [endSign_eq_one hq, one_mul, Prod.mk.eta, comp_def] using h

/-- The orbit and the `C¹` convergence at the output end, which is read through the translation by
`c`. -/
private theorem mem_periodicSolutions_and_hasLoopLimit_output
    (hKH' : ∀ w x, T₀ ≤ -(Puncture.inf.endCoord w).re →
      K (w + c) x = H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w)
    (hH : Periodic (H .inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H .inf)))
    (hJe' : ∀ s t x, T₁ ≤ s → J (positiveEndChart .inf (s, t) + (c, 0)) x = Jq t x) :
    x .inf ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H .inf t)) 1 ∧
      HasLoopLimit I (fun z ↦ u (endChart .inf (-z.1, z.2) + (c, 0))) (x .inf) := by
  -- Beyond some height the translated end avoids the punctures.
  obtain ⟨T₂, hT₂⟩ := exists_forall_positiveEndChart_inf_add_mem_sdiff c ∅
  have hA := TauCeti.Complex.realChart_ofReal_add_one_mul c
  have h := hω.mem_periodicSolutions_and_hasLoopLimit_realChart_add_mul_endChart (H := H)
    (q := .inf) (K := K) (c := (c : ℂ)) (T := max (max T₀ T₁) T₂) (Jq := Jq) (y := x .inf)
    one_ne_zero
    (fun w x hw ↦ by
      rw [endSign_inf, neg_one_mul] at hw
      rw [← hKH' w x ((le_max_left _ _).trans ((le_max_left _ _).trans hw)), one_mul, add_comm]
      ext v
      simp)
    hH hHs isOpen_thricePuncturedSphereReal
    (fun ζ hζ ↦ by
      rw [hA]
      exact (hT₂ ζ ((le_max_right _ _).trans_lt hζ)).1)
    (hu.contMDiffOn hω hK hJ) hJ hJt
    (fun s t x hs ↦ by
      rw [hA]
      exact hJe' s t x ((le_max_right _ _).trans ((le_max_left _ _).trans hs)))
    hu.isComplexLinearMap hu.integrableOn
    fun t ↦ by
      simpa only [hA, endSign_inf, neg_one_mul, comp_def] using
        (hu.tendsto_output t).comp (tendsto_neg_atTop_atBot.prodMk tendsto_const_nhds)
  simpa only [hA, endSign_inf, neg_one_mul] using h

/-- **The asymptotic loops of a recentred Floer pair of pants at the inputs are orbits.** Let `u` be
a Floer pair of pants recentred at `c` in a closed manifold, for smooth `K` and smooth tame `J`, and
let `q` be an input end. Suppose that beyond some height of the end `q` the perturbation `K` is
`H_q(t) dt`, for a smooth one-periodic Hamiltonian `H_q`, and `J` does not depend on the height.
Then `x_q` is a one-periodic orbit of `H_q`. Nothing is assumed on the other ends. -/
theorem mem_periodicSolutions_input {q : Puncture} (hq : q ≠ .inf)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJe : ∀ s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x) :
    x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 :=
  (hu.mem_periodicSolutions_and_hasLoopLimit_input hω hK hJ hJt hq hKH hH hHs hJe).1

/-- **The asymptotic loop of a recentred Floer pair of pants at the output is an orbit.** Let `u` be
a Floer pair of pants recentred at `c` in a closed manifold, for smooth `K` and smooth tame `J`.
Suppose that beyond some height of the output end recentred at `c` the perturbation `K` is
`H_∞(t) dt`, for a smooth one-periodic Hamiltonian `H_∞`, and `J` does not depend on the height.
Then `x_∞` is a one-periodic orbit of `H_∞`. Nothing is assumed on the input ends. -/
theorem mem_periodicSolutions_output
    (hKH' : ∀ w x, T₀ ≤ -(Puncture.inf.endCoord w).re →
      K (w + c) x = H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w)
    (hH : Periodic (H .inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H .inf)))
    (hJe' : ∀ s t x, T₁ ≤ s → J (positiveEndChart .inf (s, t) + (c, 0)) x = Jq t x) :
    x .inf ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H .inf t)) 1 :=
  (hu.mem_periodicSolutions_and_hasLoopLimit_output hω hK hJ hJt hKH' hH hHs hJe').1

/-- **The loops of a recentred Floer pair of pants converge in `C¹` along the input ends.** In the
setting of `mem_periodicSolutions_input`, the loops along the input end `q` converge to the
asymptotic orbit together with their velocities. -/
theorem hasLoopLimit_input {q : Puncture} (hq : q ≠ .inf)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJe : ∀ s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x) :
    HasLoopLimit I (u ∘ endChart q) (x q) :=
  (hu.mem_periodicSolutions_and_hasLoopLimit_input hω hK hJ hJt hq hKH hH hHs hJe).2

/-- **The loops of a recentred Floer pair of pants converge in `C¹` along the output end.** In the
setting of `mem_periodicSolutions_output`, the loops along the output end recentred at `c`, read
with the height growing towards the puncture, converge to the asymptotic orbit together with their
velocities. -/
theorem hasLoopLimit_output
    (hKH' : ∀ w x, T₀ ≤ -(Puncture.inf.endCoord w).re →
      K (w + c) x = H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w)
    (hH : Periodic (H .inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H .inf)))
    (hJe' : ∀ s t x, T₁ ≤ s → J (positiveEndChart .inf (s, t) + (c, 0)) x = Jq t x) :
    HasLoopLimit I (fun z ↦ u (endChart .inf (-z.1, z.2) + (c, 0))) (x .inf) :=
  (hu.mem_periodicSolutions_and_hasLoopLimit_output hω hK hJ hJt hKH' hH hHs hJe').2

end Ends

end IsRecenteredFloerPairOfPants

end TauCeti.SmoothTwoForm
