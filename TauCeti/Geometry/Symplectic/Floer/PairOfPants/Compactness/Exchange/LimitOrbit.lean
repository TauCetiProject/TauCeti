/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset

/-!
# The limit of the input-exchange family breaks off an orbit at each end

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
  (`TauCeti.Floer.exchangePerturbation_eq_smul_endAngularForm`), so the end theorem for
  finite-energy Floer solutions on the pair of pants minus a finite set applies
  (`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset`, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset`). The end structures are
  uniformly tame because they are the structures on one compact circle of the end
  (`exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart`).
* **The output end.** It moves with the parameter: for the limit parameter `c₀` it is the end of
  `∞` read through the translation `w ↦ c₀ + w`, along which the member `c₀` is `H_∞(t) dt`
  beyond the height `2` (`TauCeti.Floer.exchangePerturbation_add_cylindricalEndLift_inf`). Far out
  it avoids `0`, `1` and `Z`, and the end theorem for an end read through an affine map applies
  (`exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart`, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds`).

In each case there are an orbit `y` of the end Hamiltonian and heights `σ_n → ∞` along which the end
loops of `v` converge to `y`, pointwise in `M` and uniformly after an injective immersion
`e : M → F` into a finite-dimensional normed space, such as the Whitney embedding. These are
candidate asymptotic orbits of the limit configuration, reached along a sequence of heights.

The bubbles at the points of `Z`, the Floer cylinders that break off along the ends between the
solutions and their limit, and the convergence of the end loops along the whole end are not
treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_exchangePerturbation`: the limit breaks
  off an orbit of `H_q` at each input end `q`.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_exchangePerturbation`: the
  limit breaks off an orbit of `H_∞` at the output end recentred at the limit parameter.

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

namespace TauCeti.Floer

/-- Far out, the output end recentred at a real number `c` avoids `0`, `1` and a finite set `Z`:
the end lift `φ_∞(-s + i t)` has norm at least `2 exp (2πs)`, which exceeds `|c|` and the norms of
the points of `Z` by more than `1` once `s` is large. -/
private theorem exists_forall_endChart_inf_add_mem_sdiff (c : ℝ) (Z : Finset (ℝ × ℝ)) :
    ∃ T, ∀ s t, T < s → endChart .inf (-s, t) + (c, 0) ∈ thricePuncturedSphereReal \ ↑Z := by
  set S := ∑ z ∈ Z, ‖equivRealProdCLM.symm z‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hZ (z : ℝ × ℝ) (hz : z ∈ Z) : ‖equivRealProdCLM.symm z‖ ≤ S :=
    Finset.single_le_sum (f := fun z ↦ ‖equivRealProdCLM.symm z‖) (fun _ _ ↦ norm_nonneg _) hz
  refine ⟨1 + |c| + S, fun s t hs ↦ ?_⟩
  -- The recentred point has norm more than `s + 1`.
  have hfar : s + 1 < ‖equivRealProdCLM.symm (endChart .inf (-s, t) + (c, 0))‖ := by
    have h := two_mul_exp_le_norm_cylindricalEndLift_inf (R := s)
      (z := equivRealProdCLM.symm (-s, t)) (by simp)
    rw [← equivRealProdCLM_symm_endChart] at h
    have h1 : s + 1 + |c| < 2 * Real.exp (2 * π * s) := by
      nlinarith [Real.add_one_le_exp (2 * π * s), Real.two_le_pi, abs_nonneg c]
    rw [TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero]
    have h2 := norm_sub_le (equivRealProdCLM.symm (endChart .inf (-s, t)) + c) (c : ℂ)
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at h2
    linarith
  refine ⟨⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩, fun hz ↦ ?_⟩
  · rw [h0, norm_zero] at hfar
    linarith [abs_nonneg c]
  · rw [h0, norm_one] at hfar
    linarith [abs_nonneg c]
  · linarith [hZ _ hz, abs_nonneg c]

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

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
  -- Beyond the height `max T₀ 2` the datum is `H_q(t) dt` and the structures are those of the end.
  have hJe' (s t : ℝ) (x : M) (hs : max T₀ 2 ≤ s) :
      J (endChart q (q.endSign * s, t)) x = Jq t x :=
    hJe s t x ((le_max_left T₀ 2).trans hs)
  obtain ⟨κ, hκ, hJq⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart hJc hJe'
  obtain ⟨y, hy, -, σ, hσ, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset q
      (fun w x hw ↦ exchangePerturbation_eq_smul_endAngularForm hc₀ hc₁ hq
        ((le_max_right T₀ 2).trans hw) x)
      hH hHs he isCompact_univ he_inj.injOn (fun p _ ↦ hde p) hv (fun _ _ ↦ mem_univ _) hJe' hκ
      (fun t x _ v ↦ hJq t x v) hfl hint.lintegral_lt_top.ne
  simp only [endSign_eq_one hq, one_mul] at hconv hpt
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
  -- Beyond `T` the datum is `H_∞(t) dt` on the recentred output end, the structures are those of
  -- the end, and the end avoids `0`, `1` and `Z`.
  obtain ⟨T₁, hT₁⟩ := exists_forall_endChart_inf_add_mem_sdiff c₀ Z
  set T := max (max T₀ 2) T₁
  -- The output end is read through the translation `w ↦ c₀ + 1 w`.
  have hA (z : ℝ × ℝ) : realChart (fun w : ℂ ↦ c₀ + 1 * w) z = z + (c₀, 0) := by
    apply equivRealProdCLM.symm.injective
    rw [TauCeti.Complex.equivRealProdCLM_symm_realChart,
      TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero, one_mul, add_comm]
  have hpos (s t : ℝ) : positiveEndChart .inf (s, t) = endChart .inf (-s, -t) := by
    rw [positiveEndChart_mk, endSign_inf, neg_one_mul, neg_one_mul]
  obtain ⟨y, hy, σ, hσ, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart
      (H := H) (q := .inf) (c := c₀) (a := 1) one_ne_zero (T := T) (Jq := fun t ↦ Jout (-t))
      (fun w x hw ↦ comp_mul_eq_smul_endAngularForm
        (fun z x v hz ↦ by
          simpa using exchangePerturbation_add_cylindricalEndLift_inf hH hc₀ hc₁
            (z := z) (by
              simp only [endSign_inf, neg_one_mul] at hz
              linarith [le_max_right T₀ 2, le_max_left (max T₀ 2) T₁]) x v)
        (fun hw0 ↦ by
          rw [hw0, re_endCoord_endCenter, mul_zero] at hw
          linarith [le_max_right T₀ 2, le_max_left (max T₀ 2) T₁])
        hw x)
      hH hHs he he_inj hde (isOpen_thricePuncturedSphereReal.sdiff Z.finite_toSet.isClosed)
      (fun ⟨s, t⟩ hζ ↦ by
        rw [hpos, hA]
        exact hT₁ s (-t) ((le_max_right _ T₁).trans_lt hζ))
      hv
      (fun s t x hs ↦ by
        rw [hpos, hA]
        exact hJe s (-t) x (((le_max_left T₀ 2).trans (le_max_left _ T₁)).trans hs))
      (fun Q hQ hQc ↦ hJc Q hQc (hQ.trans sdiff_subset))
      hfl hint.lintegral_lt_top.ne
  simp only [endSign_inf, neg_one_mul, hA] at hconv hpt
  exact ⟨y, hy, σ, hσ, hconv, hpt⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
