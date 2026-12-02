/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output

/-!
# The limit of the input-exchange family converges to an orbit at each end

Graded commutativity of the pair-of-pants product runs through the input-exchange family of Floer
data on `S = ℂ ∖ {0, 1}`: the perturbations `K_c = TauCeti.Floer.exchangePerturbation H c`,
`0 ≤ c ≤ 1`, which are `H_q(t) dt` far out on the input ends `q = 0, 1`, read through their end
lifts `φ_q`, and `H_∞(t) dt` far out on the output end recentred at `c`, read through
`z ↦ c + φ_∞(z)`. In a closed manifold `M`, a sequence of solutions of bounded topological energy
has a subsequence whose parameters converge to some `c₀` and which converges in `C¹` off a finite
set `Z` of bubbling points to a solution `v` of the Floer equation for `K_{c₀}` on `S \ Z`, of
finite energy there (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_exchange`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Regularity`).

This file proves that such a limit breaks off a `1`-periodic orbit at each of its three ends.

* **The input ends.** Beyond the height `2` of an input end `q`, every member of the family is
  `H_q(t) dt` in the end coordinate of `q`
  (`TauCeti.Floer.exchangePerturbation_eq_smul_endAngularForm`), and far out the end avoids `Z`
  (`exists_isOpen_subset_sdiff_forall_lt`, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset`). Read through the identity
  `w ↦ 0 + 1 w`, it is an end read through an affine map, as the output end is below.
* **The output end.** It moves with the parameter: for the limit parameter `c₀` it is the end of
  `∞` read through the translation `w ↦ c₀ + w`, along which the member `c₀` is `H_∞(t) dt`
  beyond the height `2` (`TauCeti.Floer.exchangePerturbation_add_cylindricalEndLift_inf`). Far out
  it avoids `0`, `1` and `Z` (`TauCeti.Floer.exists_forall_positiveEndChart_inf_add_mem_sdiff`, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output`).

At each end, the end theorem for an end read through an affine map applies
(`exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds`).

In each case there are an orbit `y` of the end Hamiltonian and heights `σ_n → ∞` along which the end
loops of `v` converge to `y`, pointwise in `M` and uniformly after an injective immersion
`e : M → F` into a finite-dimensional normed space, such as the Whitney embedding. These are
candidate asymptotic orbits of the limit configuration, reached along a sequence of heights.

If the end Hamiltonians are `C⁴` with nondegenerate `1`-periodic orbits and the end structures are
`C³` in the charts of `M`, the end loops of `v` converge along each whole end to a single orbit,
which is then the asymptotic orbit of the limit at that end. Each end is an end read through an
affine map (`w ↦ w` on the input ends, `w ↦ c₀ + w` on the output end), and the whole-end theorem
for such ends applies
(`exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds`): elliptic regularity makes the
`C¹` limit `C³` on the end, where its finite energy bounds its derivative.

The bubbles at the points of `Z` and the Floer cylinders that break off along the ends between the
solutions and their limit are not treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_exchangePerturbation`: the limit breaks
  off an orbit of `H_q` at each input end `q`.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_exchangePerturbation`: the
  limit breaks off an orbit of `H_∞` at the output end recentred at the limit parameter.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_exchangePerturbation` and
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_atTop_exchangePerturbation`: for
  nondegenerate end Hamiltonians and smooth enough end data, the limit converges to a single orbit
  along each whole input end and along the whole output end.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at the ends.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

omit [FiniteDimensional ℝ E] [IsManifold I ⊤ M] [CompactSpace M] in
/-- An input end `q` of the exchange family, read through the identity `w ↦ 0 + 1 w` as an end read
through an affine map: beyond some `T`, the datum `K_{c₀}` is `H_q(t) dt`, the end lies in `S \ Z`,
and the structures are the end structures `J_q(t)`. -/
private theorem exists_inputEnd_exchangePerturbation {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    {q : Puncture} (hq : q ≠ .inf) (Z : Finset (ℝ × ℝ))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x) :
    ∃ T, (∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (exchangePerturbation H c₀ (0 + 1 * w) x).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
        H q (q.endCoord w).im x • q.endAngularForm w) ∧
      (∀ ζ : ℝ × ℝ, T < ζ.1 →
        realChart (fun w ↦ 0 + 1 * w) (positiveEndChart q ζ) ∈ thricePuncturedSphereReal \ ↑Z) ∧
      ∀ s t x, T ≤ s →
        J (realChart (fun w ↦ 0 + 1 * w) (positiveEndChart q (s, t))) x = Jq t x := by
  -- Far out the end of `q` lies in `S \ Z`.
  obtain ⟨T, hT, U, -, hUS, -, hTU⟩ := exists_isOpen_subset_sdiff_forall_lt q Z (max T₀ 2)
  have hid (z : ℝ × ℝ) : realChart (fun w : ℂ ↦ 0 + 1 * w) z = z := by
    simp [TauCeti.Complex.realChart_apply]
  have hε := endSign_eq_one hq
  refine ⟨T, fun w x hw ↦ ContinuousLinearMap.ext fun z ↦ ?_, fun ζ hζ ↦ ?_, fun s t x hs ↦ ?_⟩
  · rw [zero_add, one_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      one_mul, exchangePerturbation_eq_smul_endAngularForm hc₀ hc₁ hq
        (((le_max_right T₀ 2).trans hT).trans hw) x]
  · rw [hid]
    exact hUS (hTU ζ hζ)
  · rw [hid, positiveEndChart_mk, hε, one_mul, one_mul, ← one_mul s, ← hε]
    exact hJe s t x (((le_max_left T₀ 2).trans hT).trans hs)

/-- The translation `w ↦ c₀ + 1 w`, read in real coordinates, adds `(c₀, 0)`. -/
private theorem realChart_ofReal_add_one_mul (c₀ : ℝ) (z : ℝ × ℝ) :
    realChart (fun w : ℂ ↦ c₀ + 1 * w) z = z + (c₀, 0) := by
  apply equivRealProdCLM.symm.injective
  rw [TauCeti.Complex.equivRealProdCLM_symm_realChart,
    TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero, one_mul, add_comm]

omit [FiniteDimensional ℝ E] [IsManifold I ⊤ M] [CompactSpace M] in
/-- The output end of the exchange family recentred at `c₀`, read through the translation
`w ↦ c₀ + 1 w` as an end read through an affine map: beyond some `T`, the datum `K_{c₀}` is
`H_∞(t) dt`, the end lies in `S \ Z`, and the structures are the end structures `J_∞(-t)`, with
the time reversed by the positive end chart. -/
private theorem exists_outputEnd_exchangePerturbation (hH : Periodic (H .inf) 1) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (Z : Finset (ℝ × ℝ))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t) + (c₀, 0)) x = Jout t x) :
    ∃ T, (∀ w x, T ≤ Puncture.inf.endSign * (Puncture.inf.endCoord w).re →
      (exchangePerturbation H c₀ (c₀ + 1 * w) x).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
        H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w) ∧
      (∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c₀ + 1 * w) (positiveEndChart .inf ζ) ∈
        thricePuncturedSphereReal \ ↑Z) ∧
      ∀ s t x, T ≤ s →
        J (realChart (fun w ↦ c₀ + 1 * w) (positiveEndChart .inf (s, t))) x = Jout (-t) x := by
  -- Beyond `T` the datum is `H_∞(t) dt` on the recentred output end, the structures are those of
  -- the end, and the end avoids `0`, `1` and `Z`.
  obtain ⟨T₁, hT₁⟩ := exists_forall_positiveEndChart_inf_add_mem_sdiff c₀ Z
  set T := max (max T₀ 2) T₁
  have hpos (s t : ℝ) : positiveEndChart .inf (s, t) = endChart .inf (-s, -t) := by
    rw [positiveEndChart_mk, endSign_inf, neg_one_mul, neg_one_mul]
  refine ⟨T, fun w x hw ↦ comp_mul_eq_smul_endAngularForm
      (fun z x v hz ↦ by
        simpa using exchangePerturbation_add_cylindricalEndLift_inf hH hc₀ hc₁
          (z := z) (by
            simp only [endSign_inf, neg_one_mul] at hz
            linarith [le_max_right T₀ 2, le_max_left (max T₀ 2) T₁]) x v)
      (fun hw0 ↦ by
        rw [hw0, re_endCoord_endCenter, mul_zero] at hw
        linarith [le_max_right T₀ 2, le_max_left (max T₀ 2) T₁])
      hw x, fun ζ hζ ↦ ?_, fun s t x hs ↦ ?_⟩
  · rw [realChart_ofReal_add_one_mul]
    exact hT₁ ζ ((le_max_right _ T₁).trans_lt hζ)
  · rw [hpos, realChart_ofReal_add_one_mul]
    exact hJe s (-t) x (((le_max_left T₀ 2).trans (le_max_left _ T₁)).trans hs)

/-- **The limit of the input-exchange family breaks off an orbit at each input end.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `0 ≤ c₀ ≤ 1`, let `q` be an input end and let
`H_q` be a period-one `C¹` Hamiltonian. Let `Z` be a finite set, and let the structures `J(z, x)` be
uniformly tame with respect to an injective `C¹` immersion `e : M → F` into a finite-dimensional
normed space over every compact subset of `S = ℂ ∖ {0, 1}` (in real coordinates), and a structure
`J_q(t, x)` beyond `T₀` on the end `q`. Let `v` be `C¹` on `S \ Z` and solve the Floer equation for
`K_{c₀} = TauCeti.Floer.exchangePerturbation H c₀` and `J(z, v)` there, with integrable energy
density there: this is the limit of a sequence of solutions along the family given by
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_exchange`, with
`J = J_{c₀}`. Then there are a `1`-periodic orbit `y` of `H_q` and `σ_n → ∞` such that the loops
`t ↦ v(φ_q(σ_n + i t))` converge to `y`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_exchangePerturbation
    (hω : ω.IsNondegenerate) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) {q : Puncture}
    (hq : q ≠ .inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {Z : Finset (ℝ × ℝ)}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ z ∈ D, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {T₀ : ℝ} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hfl : ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v)
      (thricePuncturedSphereReal \ ↑Z)) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart q (σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart q (σ n, t))) atTop (𝓝 (y t)) := by
  obtain ⟨T, hKH, hUq, hJq⟩ := exists_inputEnd_exchangePerturbation (H := H) hc₀ hc₁ hq Z hJe
  obtain ⟨y, hy, σ, hσ, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart
      (K := exchangePerturbation H c₀) (c := 0) (a := 1) one_ne_zero hKH hH hHs he he_inj hde
      (isOpen_thricePuncturedSphereReal.sdiff Z.finite_toSet.isClosed) hUq hv hJq
      (fun Q hQ hQc ↦ hJc Q hQc (hQ.trans sdiff_subset)) hfl hint.lintegral_lt_top.ne
  simp only [endSign_eq_one hq, one_mul, zero_add, TauCeti.Complex.realChart_apply,
    ContinuousLinearEquiv.apply_symm_apply] at hconv hpt
  exact ⟨y, hy, σ, hσ, hconv, hpt⟩

/-- **The limit of the input-exchange family breaks off an orbit at its output end.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `0 ≤ c₀ ≤ 1` and let `H_∞` be a period-one
`C¹` Hamiltonian. Let `Z` be a finite set, and let the structures `J(z, x)` be uniformly tame with
respect to an injective `C¹` immersion `e : M → F` into a finite-dimensional normed space over every
compact subset of `S = ℂ ∖ {0, 1}` (in real coordinates), and a structure `J_∞(t, x)` beyond `T₀`
on the output end recentred at `c₀`, read through `z ↦ c₀ + φ_∞(z)`. Let `v` be `C¹` on `S \ Z`
and solve the Floer equation for `K_{c₀} = TauCeti.Floer.exchangePerturbation H c₀` and `J(z, v)`
there, with integrable energy density there: this is the limit of a sequence of solutions along
the family given by
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_exchange`, with
`J = J_{c₀}`. Then there are a `1`-periodic orbit `y` of `H_∞` and `σ_n → ∞` such that the loops
`t ↦ v(c₀ + φ_∞(-σ_n + i t))` converge to `y`, pointwise in `M` and uniformly after applying
`e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_exchangePerturbation
    (hω : ω.IsNondegenerate) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (hH : Periodic (H .inf) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H .inf)))
    {Z : Finset (ℝ × ℝ)} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ z ∈ D, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {T₀ : ℝ} {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t) + (c₀, 0)) x = Jout t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hfl : ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v)
      (thricePuncturedSphereReal \ ↑Z)) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H .inf t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart .inf (-σ n, t) + (c₀, 0)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart .inf (-σ n, t) + (c₀, 0))) atTop (𝓝 (y t)) := by
  obtain ⟨T, hKH, hUq, hJq⟩ := exists_outputEnd_exchangePerturbation hH hc₀ hc₁ Z hJe
  obtain ⟨y, hy, σ, hσ, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart
      (K := exchangePerturbation H c₀) (c := c₀) (a := 1) one_ne_zero hKH hH hHs he he_inj hde
      (isOpen_thricePuncturedSphereReal.sdiff Z.finite_toSet.isClosed) hUq hv hJq
      (fun Q hQ hQc ↦ hJc Q hQc (hQ.trans sdiff_subset)) hfl hint.lintegral_lt_top.ne
  simp only [endSign_inf, neg_one_mul, realChart_ofReal_add_one_mul] at hconv hpt
  exact ⟨y, hy, σ, hσ, hconv, hpt⟩

/-! ### Convergence along the whole ends -/

/-- **The limit of the input-exchange family converges to an orbit along each whole input end.**
Let `ω` be a nondegenerate two-form on a closed boundaryless manifold `M`, let `0 ≤ c₀ ≤ 1`, let `q`
be an input end and let `H_q` be a period-one `C⁴` Hamiltonian all of whose `1`-periodic orbits are
nondegenerate. Let `Z` be a finite set, and let the structures `J(z, x)` be uniformly tame with
respect to an injective `C¹` immersion `e : M → F` into a finite-dimensional normed space over
every compact subset of `S = ℂ ∖ {0, 1}` (in real coordinates), and a structure `J_q(t, x)` beyond
`T₀` on the end `q`, `C³` in the charts of `M`. Let `v` be `C¹` on `S \ Z` and solve the Floer
equation for `K_{c₀} = TauCeti.Floer.exchangePerturbation H c₀` and `J(z, v)` there, with
integrable energy density there: this is the limit of a sequence of solutions along the family given
by `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_exchange`, with
`J = J_{c₀}`. Then the loops `t ↦ v(φ_q(s + i t))` converge, as `s → ∞`, to a single `1`-periodic
orbit `y` of `H_q`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_exchangePerturbation
    [I.Boundaryless] (hω : ω.IsNondegenerate) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    {q : Puncture} (hq : q ≠ .inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    {Z : Finset (ℝ × ℝ)} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ z ∈ D, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {T₀ : ℝ} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x)
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hfl : ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v)
      (thricePuncturedSphereReal \ ↑Z)) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      TendstoUniformly (fun s t ↦ e (v (endChart q (s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart q (s, t))) atTop (𝓝 (y t)) := by
  obtain ⟨T, hKH, hUq, hJT⟩ := exists_inputEnd_exchangePerturbation (H := H) hc₀ hc₁ hq Z hJe
  obtain ⟨y, hy, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop
      (K := exchangePerturbation H c₀) (c := 0) (a := 1) one_ne_zero hKH hH hHs hnd he he_inj hde
      (isOpen_thricePuncturedSphereReal.sdiff Z.finite_toSet.isClosed) hUq hv hJT hJq
      (fun Q hQ hQc ↦ hJc Q hQc (hQ.trans sdiff_subset)) hfl hint.lintegral_lt_top.ne
  simp only [endSign_eq_one hq, one_mul, zero_add, TauCeti.Complex.realChart_apply,
    ContinuousLinearEquiv.apply_symm_apply] at hconv hpt
  exact ⟨y, hy, hconv, hpt⟩

/-- **The limit of the input-exchange family converges to an orbit along its whole output end.**
Let `ω` be a nondegenerate two-form on a closed boundaryless manifold `M`, let `0 ≤ c₀ ≤ 1` and let
`H_∞` be a period-one `C⁴` Hamiltonian all of whose `1`-periodic orbits are nondegenerate. Let `Z`
be a finite set, and let the structures `J(z, x)` be uniformly tame with respect to an injective
`C¹` immersion `e : M → F` into a finite-dimensional normed space over every compact subset of
`S = ℂ ∖ {0, 1}` (in real coordinates), and a structure `J_∞(t, x)` beyond `T₀` on the output end
recentred at `c₀`, read through `z ↦ c₀ + φ_∞(z)`, `C³` in the charts of `M`. Let `v` be `C¹` on
`S \ Z` and solve the Floer equation for `K_{c₀} = TauCeti.Floer.exchangePerturbation H c₀` and
`J(z, v)` there, with integrable energy density there: this is the limit of a sequence of solutions
along the family given by
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_exchange`, with
`J = J_{c₀}`. Then the loops `t ↦ v(c₀ + φ_∞(-s + i t))` converge, as `s → ∞`, to a single
`1`-periodic orbit `y` of `H_∞`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_atTop_exchangePerturbation
    [I.Boundaryless] (hω : ω.IsNondegenerate) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (hH : Periodic (H .inf) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H .inf)))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H .inf t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H .inf t)) 0 1) (y 0))
    {Z : Finset (ℝ × ℝ)} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ z ∈ D, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {T₀ : ℝ} {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t) + (c₀, 0)) x = Jout t x)
    (hJout : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jout z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hfl : ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v)
      (thricePuncturedSphereReal \ ↑Z)) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H .inf t)) 1,
      TendstoUniformly (fun s t ↦ e (v (endChart .inf (-s, t) + (c₀, 0)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart .inf (-s, t) + (c₀, 0))) atTop (𝓝 (y t)) := by
  obtain ⟨T, hKH, hUq, hJq⟩ := exists_outputEnd_exchangePerturbation hH hc₀ hc₁ Z hJe
  -- In the positive end chart the end structures are read with the reversed time `-t`.
  have hJqs (α : M) : ContDiffOn ℝ 3
      (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jout (-z.2)) (univ ×ˢ (extChartAt I α).target) :=
    by simpa only [endSign_inf, neg_one_mul] using
      contDiffOn_almostComplexInChartAt_endSign_mul .inf (hJout α)
  obtain ⟨y, hy, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop
      (K := exchangePerturbation H c₀) (c := c₀) (a := 1) one_ne_zero hKH hH hHs hnd he he_inj hde
      (isOpen_thricePuncturedSphereReal.sdiff Z.finite_toSet.isClosed) hUq hv hJq hJqs
      (fun Q hQ hQc ↦ hJc Q hQc (hQ.trans sdiff_subset)) hfl hint.lintegral_lt_top.ne
  simp only [endSign_inf, neg_one_mul, realChart_ofReal_add_one_mul] at hconv hpt
  exact ⟨y, hy, hconv, hpt⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
