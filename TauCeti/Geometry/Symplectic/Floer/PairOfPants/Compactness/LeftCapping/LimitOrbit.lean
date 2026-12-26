/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Regularity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold.Translation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset

/-!
# The limit of the input-exchange family capped at `0` converges to a periodic orbit at each end

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input at `0` of the pair of pants gives a cylinder whose counts compare with continuation
maps. The comparison runs along the input-exchange family capped at `0`: the perturbations
`K_c = TauCeti.Floer.cappedExchangePerturbation H L c`, `c ∈ [0, 1]`, on the capped domain
`S₁ = ℂ ∖ {1}`. These domains have two ends: the input end at `1`, beyond whose height `L` the
datum is `H_1(t) dt` (`TauCeti.Floer.cappedExchangePerturbation_eq_smul_endAngularForm`), and the
output end recentred at `c`, beyond whose height `2` the datum translated by `c` is `H_∞(t) dt`
(`TauCeti.Floer.cappedExchangePerturbation_add_eq_smul_endAngularForm`).

In a closed manifold, a sequence of solutions of the family over a compact window of parameters,
of bounded topological energy, has a subsequence along which the parameters converge to some `c₀`
and the solutions converge in `C¹` off a finite set `Z` of bubbling points to a solution `v` of the
limit datum `K_{c₀}`, of finite energy on `S₁ \ Z`
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate` like the theorems of this file). This file
shows that such a limit breaks off a one-periodic orbit at each of its two ends.

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_one_of_floer_cappedExchange`:
  a `C¹` solution `v` of the Floer equation for `K_c`, `0 ≤ c ≤ 1`, `L > 2`, on `S₁ \ Z` with `Z`
  finite and finite energy there, for structures uniformly tame on compact subsets of `S₁` and
  equal to end structures `J_1(t, x)` beyond a height `T₀` of the input end at `1`, has a
  one-periodic orbit `y` of `H_1` and heights `σ_n → ∞` such that the end loops
  `t ↦ v(φ_1(σ_n, t))` converge to `y`, pointwise in `M` and uniformly after an injective
  immersion `e : M → F`.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_of_floer_cappedExchange`:
  the same at the output end recentred at `c`, for end structures `J_∞(t, x)` there: there are a
  one-periodic orbit `y` of `H_∞` and heights `σ_n → ∞` such that the loops
  `t ↦ v(c + φ_∞(-σ_n, t))` converge to `y`.
* Along the subsequence of the energy theorem, its limit `v` has, in addition to all the
  conclusions of that theorem, such an orbit at the input end at `1` and at the output end
  recentred at the limit parameter `c₀`, in
  `exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_off_finset_cappedExchange_ne_one`

**Proof.** Both ends are ends of the pair of pants translated by some `o`: by `0` at the input
end at `1` and by `c` at the output end. The structures there are the end structures on one circle
of the end, a compact subset of `S₁`, so they are uniformly tame
(`exists_pos_forall_le_of_endChart_add`). The breaking of an orbit along a translated end of a
finite-energy solution off finitely many points
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_add_of_floer`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold.Translation`) then applies.

**Convergence along the whole ends.** If the end Hamiltonians are `C⁴` with nondegenerate
`1`-periodic orbits and the end structures are `C³` in the charts of `M`, the end loops of `v`
converge along each whole end to a single orbit, which is then the asymptotic orbit of the limit
at that end. Each end is an end read through an affine map (`w ↦ w` at the input end,
`w ↦ c + w` at the output end), and the whole-end theorem for such ends applies
(`exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds`): elliptic regularity makes the `C¹`
limit `C³` on the end, where its finite energy bounds its derivative.

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_one_atTop_cappedExchange` and
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_atTop_cappedExchange`: the
  limit converges to a single orbit along the whole input end at `1` and along the whole output
  end recentred at `c`.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_one_and_inf_add_atTop_cappedExchange`:
  both at once, for a limit at a parameter `c₀` of a family of structures `C³` in the charts of
  `M` jointly in `(c, z)`, whose end structures are then `C³` too, since they are the structures on
  one circle of each end (`contDiffOn_and_tames_and_periodic_cappedExchange`, which also gives
  that they are tamed and of period one).
* `exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_cappedExchange_ne_one`:
  along the subsequence of the energy theorem, for structures `C³` in the charts of `M` jointly in
  the parameter and the point, the limit converges along both whole ends.

The Floer cylinders breaking off between the solutions and their limit along the ends, and the
bubbles at the points of `Z`, are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart realChart_ofReal_add_one_mul realChart_zero_add_one_mul)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {L : ℝ} {e : M → F}

/-! ### The two ends of the capped family -/

/-- **A finite-energy solution of the capped input-exchange datum off finitely many points breaks
off an orbit at the input end at `1`.** Let `ω` be a nondegenerate two-form on a closed manifold
`M`, and let `K_c` be the member `c ∈ [0, 1]` of the input-exchange family capped at `0`, with
neck length `L > 2`, on the capped domain `S₁ = ℂ ∖ {1}` (in real coordinates). Let `Z` be a finite
set, and let `v` be `C¹` on `S₁ \ Z`, solving the Floer equation `(dv - X_{K_c})^{0,1} = 0` there
for structures `J(z, v)`, with finite energy over `S₁ \ Z`. Suppose that the structures `J(z, x)`
are uniformly tame with respect to an injective `C¹` immersion `e : M → F` over every compact
subset of `S₁`, and that on the input end at `1` they are end structures `J_1(t, x)` beyond a
height `T₀`. If `H_1` is `1`-periodic and `C¹`, then there are a `1`-periodic orbit `y` of the
Hamiltonian vector field of `H_1` and `σ_n → ∞` such that the loops `t ↦ v(φ_1(σ_n, t))` converge
to `y`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_one_of_floer_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H one))) (hL : 2 < L) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ z ∈ D,
      ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    {T₀ : ℝ} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart one (s, t)) x = Jq t x)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z))
    (hfloer : ∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    (hE : ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I) v z) ≠
        ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart one (σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart one (σ n, t))) atTop (𝓝 (y t)) := by
  -- The circles of the end at `1` beyond the height `0` lie in `S ⊆ S₁`.
  have hS₁ (s t : ℝ) (hs : 0 ≤ s) : equivRealProdCLM.symm (endChart one (s, t)) ≠ 1 :=
    (mem_thricePuncturedSphereReal_iff.1
      (endChart_mem_thricePuncturedSphereReal (by simpa using hs))).2
  have hJe' : ∀ s t x, max T₀ L ≤ s → J (endChart one (one.endSign * s, t) + 0) x = Jq t x :=
    fun s t x hs ↦ by
      rw [endSign_one, one_mul, add_zero]
      exact hJe s t x ((le_max_left T₀ L).trans hs)
  obtain ⟨κ, hκ, hJq⟩ := exists_pos_forall_le_of_endChart_add hω
    (D₀ := {z | equivRealProdCLM.symm z ≠ 1}) hJc
    one 0 le_rfl (fun t ↦ by
      rw [endSign_one, one_mul, add_zero]
      exact hS₁ _ t (by linarith [le_max_right T₀ L])) hJe'
  -- Beyond the height `L` of the end at `1`, the datum is `H_1(t) dt`.
  have hKH : ∀ w x, max T₀ L ≤ one.endSign * (one.endCoord w).re →
      cappedExchangePerturbation H L c (w + equivRealProdCLM.symm 0) x =
        H one (one.endCoord w).im x • one.endAngularForm w := fun w x hw ↦ by
    rw [map_zero, add_zero, cappedExchangePerturbation_eq_smul_endAngularForm hL hc₀ hc₁
      (by decide) ((le_max_right T₀ L).trans hw) x, update_of_ne (by decide)]
  obtain ⟨y, hy, -, h⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_endChart_add_of_floer hω one 0 hKH hH hHs he
      isCompact_univ he_inj.injOn (fun p _ ↦ hde p)
      (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const) (a₀ := 0)
      (fun ζ hζ ↦ by
        rw [add_zero]
        exact (mem_thricePuncturedSphereReal_iff.1
          (positiveEndChart_mem_thricePuncturedSphereReal hζ)).2)
      hv (fun _ _ ↦ mem_univ _) hJe' hκ hJq hfloer hE
  simp only [endSign_one, one_mul, add_zero] at h
  exact ⟨y, hy, h⟩

/-- **A finite-energy solution of the capped input-exchange datum off finitely many points breaks
off an orbit at the output end.** Let `ω` be a nondegenerate two-form on a closed manifold `M`,
and let `K_c` be the member `c ∈ [0, 1]` of the input-exchange family capped at `0`, with neck
length `L ≥ 2`, on the capped domain `S₁ = ℂ ∖ {1}` (in real coordinates). Let `Z` be a finite set,
and let `v` be `C¹` on `S₁ \ Z`, solving the Floer equation `(dv - X_{K_c})^{0,1} = 0` there for
structures `J(z, v)`, with finite energy over `S₁ \ Z`. Suppose that the structures `J(z, x)` are
uniformly tame with respect to an injective `C¹` immersion `e : M → F` over every compact subset
of `S₁`, and that on the output end recentred at `c` they are end structures `J_∞(t, x)` beyond a
height `T₀`. If `H_∞` is `1`-periodic and `C¹`, then there are a `1`-periodic orbit `y` of the
Hamiltonian vector field of `H_∞` and `σ_n → ∞` such that the loops `t ↦ v(c + φ_∞(-σ_n, t))`
converge to `y`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_of_floer_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H inf))) (hL : 2 ≤ L) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ z ∈ D,
      ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    {T₀ : ℝ} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart inf (-s, t) + (c, 0)) x = Jq t x)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z))
    (hfloer : ∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    (hE : ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I) v z) ≠
        ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart inf (-σ n, t) + (c, 0)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart inf (-σ n, t) + (c, 0))) atTop (𝓝 (y t)) := by
  have hJe' : ∀ s t x, max T₀ 2 ≤ s →
      J (endChart inf (inf.endSign * s, t) + (c, 0)) x = Jq t x := fun s t x hs ↦ by
    rw [endSign_inf, neg_one_mul]
    exact hJe s t x ((le_max_left T₀ 2).trans hs)
  -- The circles of the recentred output end beyond the height `0` lie in `S₁`.
  obtain ⟨κ, hκ, hJq⟩ := exists_pos_forall_le_of_endChart_add hω
    (D₀ := {z | equivRealProdCLM.symm z ≠ 1}) hJc
    inf (c, 0) le_rfl (fun t ↦ by
      rw [endChart_eq_positiveEndChart]
      exact equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁
        (two_pos.trans_le (le_max_right T₀ 2))) hJe'
  -- Beyond the height `2` of the output end, the datum translated by `c` is `H_∞(t) dt`.
  have hKH : ∀ w x, max T₀ 2 ≤ inf.endSign * (inf.endCoord w).re →
      cappedExchangePerturbation H L c (w + equivRealProdCLM.symm (c, 0)) x =
        H inf (inf.endCoord w).im x • inf.endAngularForm w := fun w x hw ↦ by
    have hc : equivRealProdCLM.symm (c, 0) = (c : ℂ) := by simp [Complex.ext_iff]
    rw [endSign_inf, neg_one_mul] at hw
    rw [hc, cappedExchangePerturbation_add_eq_smul_endAngularForm hL hc₀ hc₁
      ((le_max_right T₀ 2).trans hw) x]
  obtain ⟨y, hy, -, h⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_endChart_add_of_floer hω inf (c, 0) hKH hH hHs
      he isCompact_univ he_inj.injOn (fun p _ ↦ hde p)
      (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const) (a₀ := 0)
      (fun ζ hζ ↦ equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁ hζ)
      hv (fun _ _ ↦ mem_univ _) hJe' hκ hJq hfloer hE
  simp only [endSign_inf, neg_one_mul] at h
  exact ⟨y, hy, h⟩

omit [CompactSpace M] in
/-- The end structures `J_1(t)` and `J_∞(t)` of a family `J_c` of structures over a window
`C ⊆ [0, 1]` of parameters of the left capping family, equal beyond `T₀` to `J_1(t)` in the end
chart of the input end at `1` and to `J_∞(t)` in the chart of the output end recentred at `c`, are
those of `J_{c₁}`, for any `c₁ ∈ C`, along one circle of each end. So they are `C³` in the charts
of `M`, both read over the strip and over the line, when the family is `C³` jointly in `(c, z)`
near `C × S₁`, they are tamed by `ω` when the family is on `S₁`, and they have period one. -/
theorem contDiffOn_and_tames_and_periodic_cappedExchange (hω : ω.IsNondegenerate)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hC₀₁ : C ⊆ Icc 0 1)
    (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    {c₁ : ℝ} (hc₁ : c₁ ∈ C) (q : Puncture) (hq : q ≠ zero) :
    (∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq q z.2)
      (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jq q))
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ t x, (hω.symplecticFormAt x).Tames (Jq q t x)) ∧ Periodic (Jq q) 1 := by
  have hJ₁ (α : M) : ContDiffOn ℝ 3 (almostComplexInChartAt I α (J c₁))
      ({z | equivRealProdCLM.symm z ≠ 1} ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun w hw ↦ ⟨hCW ⟨hc₁, hw.1⟩, hw.2⟩
  cases q
  · exact absurd rfl hq
  · -- The input end at `1`, read through the translation by `0`.
    exact contDiffOn_and_tames_and_periodic_of_endChart_add hω hJ₁ (hJt c₁ hc₁) one 0
      (le_max_left T₀ 0) (fun t ↦ by
        rw [add_zero]
        exact (mem_thricePuncturedSphereReal_iff.1
          (endChart_mem_thricePuncturedSphereReal (by simp))).2)
      (fun s t x hs ↦ by rw [add_zero]; exact hJe c₁ hc₁ one (by decide) s t x hs)
  · -- The output end, read through the translation by `c₁`.
    exact contDiffOn_and_tames_and_periodic_of_endChart_add hω hJ₁ (hJt c₁ hc₁) inf (c₁, 0)
      (le_max_left T₀ 1) (fun t ↦ by
        rw [endChart_eq_positiveEndChart]
        exact equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one (hC₀₁ hc₁).1 (hC₀₁ hc₁).2
          (one_pos.trans_le (le_max_right T₀ 1)))
      (fun s t x hs ↦ by rw [endSign_inf, neg_one_mul]; exact hJe' c₁ hc₁ s t x hs)

/-! ### Orbits at the ends of the limit -/

variable [I.Boundaryless]

/-- **The limit of the input-exchange family capped at `0` breaks off an orbit at each end.**
Under the hypotheses of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one`,
and for an immersion `e`, there is a threshold `δ > 0` with the following property. Let `uₖ` be
smooth maps from the capped domain `S₁ = ℂ ∖ {1}` to `M` solving the Floer equation
`(du - X_{K_{cₖ}})^{0,1} = 0` there for `J_{cₖ}(z, u)`, with `cₖ ∈ C`, whose loops along the input
end at `1` and along the output end recentred at `cₖ` converge pointwise to loops `x₁ₖ` and
`x_∞ₖ`, with integrable area densities over `S = ℂ ∖ {0, 1}` and topological energy at most `A`.
Then there are a subsequence `φ`, a limit `c₀ ∈ C` of the parameters `c_{φ n}`, a finite set
`Z ⊆ S₁`, a map `v` and masses `m` with all the properties stated by that energy theorem, and
moreover:

* there are a `1`-periodic orbit `y₁` of `H_1` and heights `σ_n → ∞` such that the loops
  `t ↦ v(φ_1(σ_n, t))` converge to `y₁`, pointwise in `M` and uniformly after applying `e`;
* there are a `1`-periodic orbit `y_∞` of `H_∞` and heights `σ_n → ∞` such that the loops
  `t ↦ v(c₀ + φ_∞(-σ_n, t))` of the output end recentred at `c₀` converge to `y_∞`, pointwise in
  `M` and uniformly after applying `e`. -/
theorem
    exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_off_finset_cappedExchange_ne_one
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ c ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) :
    ∃ δ > 0, ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ k t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (↑(c k) + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ k t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 1} ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 1}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        (∫ y in {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y) + ∑ z ∈ Z, m z ≤ A + (B zero + ∑ q, B q) ∧
        (∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
          ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (endChart one (σ n, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (endChart one (σ n, t))) atTop (𝓝 (y t))) ∧
        ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1,
          ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (endChart inf (-σ n, t) + (c₀, 0)))) (e ∘ y)
              atTop ∧
            ∀ t, Tendsto (fun n ↦ v (endChart inf (-σ n, t) + (c₀, 0))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one
      hω hH hHs hB hL hW hC hC₀₁ hCW hJ hJt hJc hJe hJe' he he_inj
  refine ⟨δ, hδ, fun c u x₁ xinf A hcC hu hfl hx₁ hxinf harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := h0 hcC hu hfl hx₁ hxinf harea htop
  -- The limit is a `C¹` solution for `K_{c₀}` of finite energy on `S₁ \ Z`, and the structures
  -- `J_{c₀}` are uniformly tame on compact subsets of `S₁` and cylindrical on both ends.
  have hE := hint_v.setLIntegral_lt_top.ne
  have hJc₀ : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ z ∈ D,
      ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J c₀ z x w) :=
    fun D hD hDS ↦ (hJc D hD hDS).imp fun κ hκ ↦ ⟨hκ.1, hκ.2 c₀ hc₀⟩
  refine ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, ?_, ?_⟩
  · exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_one_of_floer_cappedExchange
      (hH one) ((hHs one).of_le (by norm_num)) (by linarith) (hC₀₁ hc₀).1 (hC₀₁ hc₀).2 he he_inj
      hde hJc₀ (fun s t x hs ↦ by simpa using hJe c₀ hc₀ one (by decide) s t x hs) hv hvfl hE
  · exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_of_floer_cappedExchange
      (hH inf) ((hHs inf).of_le (by norm_num)) (by linarith) (hC₀₁ hc₀).1 (hC₀₁ hc₀).2 he he_inj
      hde hJc₀ (hJe' c₀ hc₀) hv hvfl hE


/-! ### Convergence along the whole ends -/

/-- **A finite-energy solution of the capped input-exchange datum off finitely many points
converges to an orbit along the whole input end at `1`.** Let `ω` be a nondegenerate two-form on a
closed boundaryless manifold `M`, and let `K_c` be the member `c ∈ [0, 1]` of the input-exchange
family capped at `0`, with neck length `L > 2`, on the capped domain `S₁ = ℂ ∖ {1}` (in real
coordinates). Let `Z` be a finite set, and let `v` be `C¹` on `S₁ \ Z`, solving the Floer equation
`(dv - X_{K_c})^{0,1} = 0` there for structures `J(z, v)`, with finite energy over `S₁ \ Z`. Suppose
that the structures `J(z, x)` are uniformly tame with respect to an injective `C¹` immersion
`e : M → F` over every compact subset of `S₁`, and that on the input end at `1` they are end
structures `J_1(t, x)` beyond a height `T₀`, `C³` in the charts of `M`. If `H_1` is `1`-periodic and
`C⁴` and all its `1`-periodic orbits are nondegenerate, then the loops `t ↦ v(φ_1(s, t))` converge,
as `s → ∞`, to a single `1`-periodic orbit `y` of `H_1`, pointwise in `M` and uniformly after
applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_one_atTop_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry (H one)))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H one t)) 0 1) (y 0))
    (hL : 2 < L) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ z ∈ D,
      ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    {T₀ : ℝ} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart one (s, t)) x = Jq t x)
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z))
    (hfloer : ∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    (hE : ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I) v z) ≠
        ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      TendstoUniformly (fun s t ↦ e (v (endChart one (s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart one (s, t))) atTop (𝓝 (y t)) := by
  -- Far out, the end at `1` lies in `S \ Z ⊆ S₁ \ Z`, and the datum there is `H_1(t) dt`.
  obtain ⟨T, hT, U, -, hUS, -, hTU⟩ := exists_isOpen_subset_sdiff_forall_lt one Z (max T₀ L)
  have hKH : ∀ w x, T ≤ one.endSign * (one.endCoord w).re →
      (cappedExchangePerturbation H L c (0 + 1 * w) x).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
        H one (one.endCoord w).im x • one.endAngularForm w := fun w x hw ↦
    ContinuousLinearMap.ext fun z ↦ by
      rw [zero_add, one_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
        one_mul, cappedExchangePerturbation_eq_smul_endAngularForm hL hc₀ hc₁ (by decide)
          (((le_max_right T₀ L).trans hT).trans hw) x, update_of_ne (by decide)]
  -- Read through the identity `w ↦ 0 + 1 w`, the end is an end read through an affine map.
  obtain ⟨y, hy, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop
      (K := cappedExchangePerturbation H L c) (c := 0) (a := 1) one_ne_zero hKH hH hHs hnd he
      he_inj hde ((isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const).sdiff
        Z.finite_toSet.isClosed)
      (fun ζ hζ ↦ by
        rw [realChart_zero_add_one_mul]
        obtain ⟨hS, hZ⟩ := hUS (hTU ζ hζ)
        exact ⟨(mem_thricePuncturedSphereReal_iff.1 hS).2, hZ⟩)
      hv (fun s t x hs ↦ by
        rw [realChart_zero_add_one_mul, positiveEndChart_mk, endSign_one, one_mul, one_mul]
        exact hJe s t x (((le_max_left T₀ L).trans hT).trans hs))
      hJq (fun Q hQ hQc ↦ hJc Q hQc fun z hz ↦ (hQ hz).1) hfloer hE
  simp only [realChart_zero_add_one_mul] at hconv hpt
  simp only [endSign_one, one_mul] at hconv hpt
  exact ⟨y, hy, hconv, hpt⟩

/-- **A finite-energy solution of the capped input-exchange datum off finitely many points
converges to an orbit along the whole output end.** Let `ω` be a nondegenerate two-form on a
closed boundaryless manifold `M`, and let `K_c` be the member `c ∈ [0, 1]` of the input-exchange
family capped at `0`, with neck length `L ≥ 2`, on the capped domain `S₁ = ℂ ∖ {1}` (in real
coordinates). Let `Z` be a finite set, and let `v` be `C¹` on `S₁ \ Z`, solving the Floer equation
`(dv - X_{K_c})^{0,1} = 0` there for structures `J(z, v)`, with finite energy over `S₁ \ Z`. Suppose
that the structures `J(z, x)` are uniformly tame with respect to an injective `C¹` immersion
`e : M → F` over every compact subset of `S₁`, and that on the output end recentred at `c` they are
end structures `J_∞(t, x)` beyond a height `T₀`, `C³` in the charts of `M`. If `H_∞` is
`1`-periodic and `C⁴` and all its `1`-periodic orbits are nondegenerate, then the loops
`t ↦ v(c + φ_∞(-s, t))` converge, as `s → ∞`, to a single `1`-periodic orbit `y` of `H_∞`,
pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_atTop_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry (H inf)))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H inf t)) 0 1) (y 0))
    (hL : 2 ≤ L) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ z ∈ D,
      ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    {T₀ : ℝ} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart inf (-s, t) + (c, 0)) x = Jq t x)
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z))
    (hfloer : ∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    (hE : ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I) v z) ≠
        ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1,
      TendstoUniformly (fun s t ↦ e (v (endChart inf (-s, t) + (c, 0)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart inf (-s, t) + (c, 0))) atTop (𝓝 (y t)) := by
  -- Far out, the output end recentred at `c` lies in `S \ Z ⊆ S₁ \ Z`.
  obtain ⟨T₁, hT₁⟩ := exists_forall_positiveEndChart_inf_add_mem_sdiff c Z
  set T := max (max T₀ 2) T₁
  -- Beyond the height `2` the datum translated by `c` is `H_∞(t) dt`.
  have hKH : ∀ w x, T ≤ inf.endSign * (inf.endCoord w).re →
      (cappedExchangePerturbation H L c (c + 1 * w) x).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
        H inf (inf.endCoord w).im x • inf.endAngularForm w := fun w x hw ↦
    cappedExchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm hL hc₀ hc₁ w x
      (((le_max_right T₀ 2).trans (le_max_left _ T₁)).trans hw)
  -- In the positive end chart the end structures are read with the reversed time `-t`.
  have hJqs (α : M) : ContDiffOn ℝ 3
      (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq (-z.2)) (univ ×ˢ (extChartAt I α).target) :=
    by simpa only [endSign_inf, neg_one_mul] using
      contDiffOn_almostComplexInChartAt_endSign_mul inf (hJq α)
  obtain ⟨y, hy, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop
      (K := cappedExchangePerturbation H L c) (c := c) (a := 1) one_ne_zero hKH hH hHs hnd he
      he_inj hde ((isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const).sdiff
        Z.finite_toSet.isClosed)
      (fun ζ hζ ↦ by
        rw [realChart_ofReal_add_one_mul]
        obtain ⟨hS, hZ⟩ := hT₁ ζ ((le_max_right _ T₁).trans_lt hζ)
        exact ⟨(mem_thricePuncturedSphereReal_iff.1 hS).2, hZ⟩)
      hv (fun s t x hs ↦ by
        rw [realChart_ofReal_add_one_mul_positiveEndChart_inf, Prod.neg_mk]
        exact hJe s (-t) x (((le_max_left T₀ 2).trans (le_max_left _ T₁)).trans hs))
      hJqs (fun Q hQ hQc ↦ hJc Q hQc fun z hz ↦ (hQ hz).1) hfloer hE
  simp only [endSign_inf, neg_one_mul, realChart_ofReal_add_one_mul] at hconv hpt
  exact ⟨y, hy, hconv, hpt⟩

/-- **A finite-energy solution of a member of the capped input-exchange family off finitely many
points converges to an orbit along both whole ends.** Let `J_c`, `c ∈ C`, be a family of
structures as in `contDiffOn_and_tames_and_periodic_cappedExchange`, `C³` in the charts of `M`
jointly in `(c, z)`, tamed by `ω` on `S₁` and equal beyond `T₀` to end structures `J_1(t)` and
`J_∞(t)` along the input end at `1` and along the output end recentred at `c`, let `H_1` and `H_∞`
be `1`-periodic and `C⁴` with all their `1`-periodic orbits nondegenerate, and let `L > 2`. Let
`c₀ ∈ C` be a parameter whose structures `J_{c₀}` are uniformly tame with respect to an injective
`C¹` immersion `e : M → F` over every compact subset of `S₁`. If `Z` is finite and `v` is `C¹` on
`S₁ \ Z`, solving the Floer equation `(dv - X_{K_{c₀}})^{0,1} = 0` there for `J_{c₀}(z, v)`, with
integrable energy density over `S₁ \ Z`, then:

* there is a `1`-periodic orbit `y₁` of `H_1` such that the loops `t ↦ v(φ_1(s, t))` converge to
  `y₁` as `s → ∞`, pointwise in `M` and uniformly after applying `e`;
* there is a `1`-periodic orbit `y_∞` of `H_∞` such that the loops `t ↦ v(c₀ + φ_∞(-s, t))`
  converge to `y_∞` as `s → ∞`, pointwise in `M` and uniformly after applying `e`.

The end structures are `C³` since they are those of `J_{c₀}` along one circle of each end, so the
whole-end theorems
`exists_mem_periodicSolutions_tendstoUniformly_endChart_one_atTop_cappedExchange` and
`exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_atTop_cappedExchange` apply. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_one_and_inf_add_atTop_cappedExchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs₄ : ∀ q, q ≠ zero → ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hnd : ∀ q, q ≠ zero → ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hL : 2 < L) {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hC₀₁ : C ⊆ Icc 0 1)
    (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c₀ : ℝ} (hc₀ : c₀ ∈ C)
    (hJc₀ : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ z ∈ D,
      ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J c₀ z x w))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z))
    (hfloer : ∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I) v)
      ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z)) :
    (∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      TendstoUniformly (fun s t ↦ e (v (endChart one (s, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun s ↦ v (endChart one (s, t))) atTop (𝓝 (y t))) ∧
      ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1,
        TendstoUniformly (fun s t ↦ e (v (endChart inf (-s, t) + (c₀, 0)))) (e ∘ y) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (endChart inf (-s, t) + (c₀, 0))) atTop (𝓝 (y t)) := by
  have hE := hint.setLIntegral_lt_top.ne
  have hJq (q : Puncture) (hq : q ≠ zero) :=
    (contDiffOn_and_tames_and_periodic_cappedExchange hω hC₀₁ hCW hJ hJt hJe hJe' hc₀ q hq).1
  exact ⟨hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_one_atTop_cappedExchange
      (hH one) (hHs₄ one (by decide)) (hnd one (by decide)) hL (hC₀₁ hc₀).1 (hC₀₁ hc₀).2 he he_inj
      hde hJc₀ (fun s t x hs ↦ by simpa using hJe c₀ hc₀ one (by decide) s t x hs)
      (hJq one (by decide)) hv hfloer hE,
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_add_atTop_cappedExchange
      (hH inf) (hHs₄ inf (by decide)) (hnd inf (by decide)) hL.le (hC₀₁ hc₀).1 (hC₀₁ hc₀).2 he
      he_inj hde hJc₀ (hJe' c₀ hc₀) (hJq inf (by decide)) hv hfloer hE⟩

/-- **The limit of the input-exchange family capped at `0` converges to an orbit along each whole
end.** Under the hypotheses of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one`,
with the structures `C³` in the charts of `M` jointly in `(c, z)`, the end Hamiltonians `H_1` and
`H_∞` `C⁴` with all their `1`-periodic orbits nondegenerate, and for an immersion `e`, there is a
threshold `δ > 0` with the following property. Let `uₖ` be smooth maps from the capped domain
`S₁ = ℂ ∖ {1}` to `M` solving the Floer equation `(du - X_{K_{cₖ}})^{0,1} = 0` there for
`J_{cₖ}(z, u)`, with `cₖ ∈ C`, whose loops along the input end at `1` and along the output end
recentred at `cₖ` converge pointwise to loops `x₁ₖ` and `x_∞ₖ`, with integrable area densities
over `S = ℂ ∖ {0, 1}` and topological energy at most `A`. Then there are a subsequence `φ`, a limit
`c₀ ∈ C` of the parameters `c_{φ n}`, a finite set `Z ⊆ S₁`, a map `v` and masses `m` with all the
properties stated by that energy theorem, and moreover:

* there is a `1`-periodic orbit `y₁` of `H_1` such that the loops `t ↦ v(φ_1(s, t))` converge to
  `y₁` as `s → ∞`, pointwise in `M` and uniformly after applying `e`;
* there is a `1`-periodic orbit `y_∞` of `H_∞` such that the loops `t ↦ v(c₀ + φ_∞(-s, t))` of the
  output end recentred at `c₀` converge to `y_∞` as `s → ∞`, pointwise in `M` and uniformly after
  applying `e`.

So the limit has well-defined asymptotic orbits at both of its ends. -/
theorem
    exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_cappedExchange_ne_one
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hHs₄ : ∀ q, q ≠ zero → ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hnd : ∀ q, q ≠ zero → ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ c ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) :
    ∃ δ > 0, ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ k t))) →
      (∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (↑(c k) + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ k t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf k t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 1} ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 1}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        (∫ y in {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y) + ∑ z ∈ Z, m z ≤ A + (B zero + ∑ q, B q) ∧
        (∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
          TendstoUniformly (fun s t ↦ e (v (endChart one (s, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart one (s, t))) atTop (𝓝 (y t))) ∧
        ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1,
          TendstoUniformly (fun s t ↦ e (v (endChart inf (-s, t) + (c₀, 0)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart inf (-s, t) + (c₀, 0))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedExchange_ne_one
      hω hH hHs hB hL hW hC hC₀₁ hCW (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJc hJe hJe' he
      he_inj
  refine ⟨δ, hδ, fun c u x₁ xinf A hcC hu hfl hx₁ hxinf harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := h0 hcC hu hfl hx₁ hxinf harea htop
  exact ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, exists_mem_periodicSolutions_tendstoUniformly_endChart_one_and_inf_add_atTop_cappedExchange
      hω hH hHs₄ hnd (by linarith) hC₀₁ hCW hJ hJt hJe hJe' he he_inj hde hc₀
      (fun D hD hDS ↦ (hJc D hD hDS).imp fun κ hκ ↦ ⟨hκ.1, hκ.2 c₀ hc₀⟩) hv hvfl hint_v⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
