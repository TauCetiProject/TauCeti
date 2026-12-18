/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.LimitOrbit
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# Solutions of the left capping family converge to a broken configuration

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input end at `0` of the pair of pants gives a cylinder whose counts compare with
continuation maps. The comparison runs along the input-exchange family capped at `0`: the data
`K_c = TauCeti.Floer.cappedExchangePerturbation H L c`, `0 ≤ c ≤ 1`, at a fixed neck length
`L > 4`, on the capped domain `S₁ = ℂ ∖ {1}`, whose two ends are the input end at `1` and the
output end at `∞` recentred at `c`.

Let `uₖ` be solutions of the family in a closed manifold `M`, for parameters `cₖ` in a compact
window `C ⊆ [0, 1]`, of bounded topological energy, which all converge along the input end to the
same orbit `x₁` of `H_1` and along the recentred output end to the same orbit `x_∞` of `H_∞`. This
file assembles their broken limit
(`exists_pos_forall_exists_strictMono_levels_and_tendsto_cappedExchange`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`): along one subsequence,

* the parameters converge to some `c₀ ∈ C`, and the solutions converge, off a finite set `Z` of
  bubbling points of `S₁`, to a solution `v` of the limit datum `K_{c₀}`
  (`exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_cappedExchange_ne_one`);
* along each of the two ends they converge to a chain of Floer cylinders of the end data, ending
  at the orbit of the solutions at that end
  (`exists_pos_forall_exists_strictMono_forall_levels_cappedExchange`);
* each chain starts at the end orbit of `v`: the loops of `v` along the input end, and along the
  output end recentred at the limit parameter `c₀`, converge to the first orbit of the chain.

**The chains start at the end orbits of the limit.** The chain theorem says that the first orbit
of a chain is the end orbit of every limit of the solutions along the end. Far out on the input end
the points `φ_1(s, 0)` avoid the finite set `Z`, so the solutions converge to `v` there. On the
output end the points `φ_∞(-s, 0) + (cₖ, 0)` move with the parameters `cₖ`. They converge to the
point `φ_∞(-s, 0) + (c₀, 0)` of `S₁ \ Z`, and the solutions converge to `v` locally uniformly on
`S₁ \ Z`, after applying `e`, so the solutions at the moving points converge to the value of `v`
at the limit point (`TendstoLocallyUniformlyOn.tendsto_comp`). The chain along the output end is
read in the positive end chart `ζ ↦ φ_∞(-ζ) + (cₖ, 0)`, whose end Hamiltonian is the reversed
Hamiltonian `-H_∞(-t)`, so its orbits are the orbits of `H_∞` run backwards
(`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`): the chain ends
at `t ↦ x_∞(-t)` and starts at `t ↦ y_∞(-t)`, for the orbit `y_∞` of `v` at the output end.

**Energy.** The chain theorem asks for a bound on the energy of the solutions over `S₁`. The
topological energy bound `A` gives the energy bound `A + (B_0 + (B_0 + B_1 + B_∞))` over `S₁`
(`IsNondegenerate.setIntegral_floerEnergyDensity_cappedExchangePerturbation_le`, in the namespace
`TauCeti.SmoothTwoForm`), since `S₁` lies in `S = ℂ ∖ {0, 1}` up to the point `0`. The same bound
controls the number of bubbling points.

The bubble trees at the bubbling points of `S₁` and of the levels, the energy carried by the necks
between `v` and its levels, and the long-neck end `L → ∞` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {L : ℝ} {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- The end structures `J_q(t)` of structures `J` on `S₁ = ℂ ∖ {1}` which, beyond `T₀` on the end
`q` translated by `o`, are `J_q(t)` are those of `J` along one circle `s₀ ≥ T₀` of that end. So
they are `C³` in the charts of `M` when `J` is over `S₁`, tamed by `ω` when `J` is over `S₁`, and
of period one, provided that circle lies in `S₁`. -/
private theorem contDiffOn_and_tames_and_periodic_of_endChart_add (hω : ω.IsNondegenerate)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      ({z | equivRealProdCLM.symm z ≠ 1} ×ˢ (extChartAt I α).target))
    (hJt : ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (q : Puncture) (o : ℝ × ℝ) {T₀ s₀ : ℝ} (hs₀ : T₀ ≤ s₀)
    (hS₁ : ∀ t, equivRealProdCLM.symm (endChart q (q.endSign * s₀, t) + o) ≠ 1)
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t) + o) x = Jq t x) :
    (∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) ∧ Periodic Jq 1 := by
  refine ⟨fun α ↦ ?_, fun t x ↦ hJe s₀ t x hs₀ ▸ hJt _ (hS₁ t) x,
    fun t ↦ funext fun x ↦ by rw [← hJe s₀ t x hs₀, ← hJe s₀ (t + 1) x hs₀, endChart_add_one]⟩
  -- Read along the circle, the structures are a family over the points of `ℝ × ℝ`, constant in
  -- the first coordinate, whose slice at `0` is `J_q`.
  exact contDiffOn_almostComplexInChartAt_of_uncurry (J := fun (_ : ℝ) ↦ Jq) (p := 0)
    (contDiffOn_almostComplexInChartAt_of_endChart_add hJ q o hs₀ hS₁ hJe α)
    fun w hw ↦ ⟨mem_univ _, hw.2⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- A solution of the member `c ∈ [0, 1]` of the left capping family, with converging end loops,
integrable area density over `S` and topological energy at most `A`, has energy over the capped
domain `S₁ = ℂ ∖ {1}` at most `E₀ = A + (B_0 + (B_0 + B_1 + B_∞))`, as a lower integral, and
`E₀ ≥ 0`. The bound over `S` is
`IsNondegenerate.setIntegral_floerEnergyDensity_cappedExchangePerturbation_le`, and `S₁` lies in `S`
up to the null set `{0}`. -/
private theorem nonneg_and_lintegral_floerEnergyDensity_le_cappedExchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    {x₁ xinf : ℝ → M}
    (hx₁ : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ t)))
    (hxinf : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    {A : ℝ}
    (htop : (∫ z in thricePuncturedSphereReal,
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        (∫ t in (0 : ℝ)..1, H one t (x₁ t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf t)) ≤ A) :
    0 ≤ A + (B zero + ∑ q, B q) ∧
      ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal (A + (B zero + ∑ q, B q)) := by
  have hint := hω.integrableOn_floerEnergyDensity_cappedExchangePerturbation_of_tendsto_endLoop
    hH hHs hB hL hc₀ hc₁ hu hx₁ hxinf hA hJ hfloer
  have hE := hω.setIntegral_floerEnergyDensity_cappedExchangePerturbation_le hH hHs hB hL hc₀ hc₁
    hu hx₁ hxinf hint hA hJ hfloer htop thricePuncturedSphereReal
  have hS := isOpen_thricePuncturedSphereReal.measurableSet
  have h0 (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  -- `S₁` lies in `S` up to the null set `{0}`.
  have hS₁S : {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1} ≤ᵐ[volume] thricePuncturedSphereReal := by
    filter_upwards [ae_mem_thricePuncturedSphereReal] with z hz _ using hz
  refine ⟨(setIntegral_nonneg hS h0).trans hE, (lintegral_mono_set' hS₁S).trans ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem hS h0)]
  exact ENNReal.ofReal_le_ofReal hE

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ⊤ M] [CompactSpace M]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- If maps `uₙ` converge pointwise to `v` on `S₁ \ Z` for a finite set `Z`, then, far out on the
input end at `1`, the values `e(uₙ(φ_1(s, 0)))` converge to `e(v(φ_1(s, 0)))`: these points lie in
`S₁ \ Z`. -/
private theorem eventually_tendsto_endChart_one {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)} (he : Continuous e)
    (hpt : ∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
      Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) :
    ∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (endChart one (s, 0)))) atTop
      (𝓝 (e (v (endChart one (s, 0))))) := by
  obtain ⟨a, -, U, -, hUZ, -, hUa⟩ := exists_isOpen_subset_sdiff_forall_lt one Z 0
  filter_upwards [eventually_gt_atTop a] with s hs
  have hz := hUZ (hUa (s, 0) hs)
  rw [positiveEndChart_of_endSign_eq_one endSign_one] at hz
  exact (he.tendsto _).comp (hpt _ ⟨(mem_thricePuncturedSphereReal_iff.1 hz.1).2, hz.2⟩)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ⊤ M] [CompactSpace M]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- If maps `uₙ` converge to `v` on `S₁ \ Z`, for a finite set `Z`, locally uniformly after
applying `e`, with `v` continuous there, and parameters `cₙ` converge to `c₀ ∈ [0, 1]`, then, far
out on the output end, the values `e(uₙ(φ_∞(-s, 0) + (cₙ, 0)))` at points of the output end
recentred at the moving parameters converge to `e(v(φ_∞(-s, 0) + (c₀, 0)))`. -/
private theorem eventually_tendsto_endChart_inf_add {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)} {c : ℕ → ℝ} {c₀ : ℝ} (hc₀ : c₀ ∈ Icc 0 1)
    (hc : Tendsto c atTop (𝓝 c₀)) (he : Continuous e)
    (hv : ContinuousOn v ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop
      ({z | equivRealProdCLM.symm z ≠ 1} \ ↑Z)) :
    ∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (endChart inf (-(s, 0)) + (c n, 0)))) atTop
      (𝓝 (e (v (endChart inf (-(s, 0)) + (c₀, 0))))) := by
  have hU : IsOpen ({z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1} \ ↑Z) :=
    (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const).sdiff
      Z.finite_toSet.isClosed
  -- Far out on the output end recentred at `c₀`, the points lie in `S₁ \ Z`.
  obtain ⟨a, ha0, U, -, hUZ, -, hUa⟩ :=
    exists_isOpen_subset_sdiff_forall_lt inf (Z.image fun z ↦ z - (c₀, 0)) 0
  filter_upwards [eventually_gt_atTop a] with s hs
  have hz := hUZ (hUa (s, 0) hs)
  have h := equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀.1 hc₀.2 (ζ := (s, 0))
    (ha0.trans_lt hs)
  rw [positiveEndChart_inf] at hz h
  rw [Prod.neg_mk]
  have hzU : endChart inf (-s, -0) + (c₀, 0) ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z :=
    ⟨h, fun hmem ↦ hz.2 (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨_, hmem, add_sub_cancel_right _ _⟩))⟩
  -- The points move with the parameters, and the convergence is locally uniform near their limit.
  have hg : Tendsto (fun n ↦ endChart inf (-s, -0) + (c n, 0)) atTop
      (𝓝[{z | equivRealProdCLM.symm z ≠ 1} \ ↑Z] (endChart inf (-s, -0) + (c₀, 0))) := by
    rw [hU.nhdsWithin_eq hzU]
    exact tendsto_const_nhds.add (hc.prodMk_nhds tendsto_const_nhds)
  exact hconv.tendsto_comp ((he.comp_continuousOn hv) _ hzU) hzU hg

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ⊤ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- Loops along the output end recentred at `a`, read in the chart `(s, t) ↦ φ_∞(-s, t) + (a, 0)`,
in the form of the energy theorems of the left capping family: the point `φ_∞(-s, t) + (a, 0)` is
`a + φ_∞(-s + i t)` in complex coordinates. -/
private theorem tendsto_ofReal_add_cylindricalEndLift_inf {u : ℝ × ℝ → M} {a : ℝ} {x : ℝ → M}
    (h : ∀ t, Tendsto (fun s ↦ u (endChart inf (-s, t) + (a, 0))) atTop (𝓝 (x t))) (t : ℝ) :
    Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (↑a + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (x t)) := by
  refine (h t).congr fun R ↦ ?_
  rw [endChart_mk, map_add, add_comm]
  congr 2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The number of bubbling points of a limit of the left capping family is bounded by the energy:
if the masses at the points of `Z` are at least `δ`, and the energy of the limit `v` on `S₁ \ Z`,
which is nonnegative for tamed structures, plus the masses is at most `E`, then `#Z * δ ≤ E`. -/
private theorem card_mul_le_cappedExchange (hω : ω.IsNondegenerate)
    {J₀ : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ₀ : ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x, (hω.symplecticFormAt x).Tames (J₀ z x))
    {c₀ : ℝ} {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hvfl : ∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀ y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    {μ : ℝ × ℝ → ℝ} {δ E : ℝ} (hδμ : ∀ z ∈ Z, δ ≤ μ z)
    (hE : (∫ y in {z | equivRealProdCLM.symm z ≠ 1} \ ↑Z, ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I) v y) +
        ∑ z ∈ Z, μ z ≤ E) :
    Z.card * δ ≤ E := by
  have hv0 := setIntegral_nonneg (μ := volume) ((isOpen_ne_fun equivRealProdCLM.symm.continuous
    continuous_const).sdiff Z.finite_toSet.isClosed).measurableSet fun z hz ↦
      floerEnergyDensity_nonneg hω (hJ₀ z hz.1 _) (hvfl z hz)
  have hsum := Finset.card_nsmul_le_sum Z μ δ hδμ
  rw [nsmul_eq_mul] at hsum
  linarith

variable {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} {T₀ : ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [I.Boundaryless] [CompactSpace M] in
/-- The end structures `J_1(t)` and `J_∞(t)` of a family `J_c` over a window `C ∋ c₁`, which beyond
`T₀` are `J_1(t)` on the input end and `J_∞(t)` on the output end recentred at `c`, are those of
`J_{c₁}` along circles of the two ends, so they are `C³` in the charts of `M`, tamed by `ω` and of
period one. -/
private theorem endStructures_cappedExchange (hω : ω.IsNondegenerate) (hC₀₁ : C ⊆ Icc 0 1)
    (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart inf (-s, t) + (c, 0)) x = Jq inf t x)
    {c₁ : ℝ} (hc₁ : c₁ ∈ C) (q : Puncture) (hq : q ≠ zero) :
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

/-- **Solutions of the left capping family converge to a broken configuration.** Let `ω` be a
nondegenerate two-form on a closed manifold `M` with an analytic atlas, and let
`K_c = TauCeti.Floer.cappedExchangePerturbation H L c` be the input-exchange family capped at `0`,
at a fixed neck length `L > 4`, on the capped domain `S₁ = ℂ ∖ {1}`, for parameters `c` in a
compact window `C ⊆ [0, 1]`. Let the structures `J_c(z, x)` on the tangent spaces of `M` satisfy
the hypotheses of
`exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_cappedExchange_ne_one`: they
are `C³` in the charts of `M` jointly in `(c, z)` on an open `W ⊇ C × S₁`, tamed by `ω` on `S₁`,
uniformly with respect to `e` over compact parts of `S₁`, and beyond the height `T₀` they are
`J_q(t)` in the end charts `φ_q` of the ends `q = 0, 1` of the pair of pants (the end at `0` lies
in the capped part of `S₁`) and `J_∞(t)` in the chart `(s, t) ↦ φ_∞(-s, t) + (c, 0)` of the output
end recentred at `c`. Let the `H_q` be `C³`, of period
one and bounded by `B_q`, with `H_1` and `H_∞` `C⁴` and every one-periodic orbit of `H_1`, of
`H_∞` and of the reversed Hamiltonian `-H_∞(-t)` nondegenerate. Let `e : M → F` be an injective
`C¹` map with injective differential into a finite-dimensional normed space. Then there are a
threshold `δ > 0` and constants `δ₁, ℓ₁, κ₁ > 0` for the input end and `δ_∞, ℓ_∞, κ_∞ > 0` for the
output end with the following property.

Let `uₖ` be smooth solutions on `S₁` of the Floer equation of `K_{cₖ}` for `J_{cₖ}`, with `cₖ ∈ C`,
whose loops `t ↦ uₖ(φ_1(s, t))` along the input end converge pointwise to a one-periodic orbit `x₁`
of `H_1` and whose loops `t ↦ uₖ(φ_∞(-s, t) + (cₖ, 0))` along the recentred output end converge
pointwise to a one-periodic orbit `x_∞` of `H_∞`, with integrable area densities over
`S = ℂ ∖ {0, 1}` and topological energy at most `A`. Write `E₀ = A + (B_0 + (B_0 + B_1 + B_∞))`.
Then along a subsequence `φ`:

* the parameters converge to some `c₀ ∈ C`, and the solutions converge, locally uniformly after
  applying `e` and pointwise in `M`, to a `C¹` solution `v` of the Floer equation of `K_{c₀}` and
  `J_{c₀}` on `S₁ \ Z`, of integrable energy density, for a finite set `Z ⊆ S₁` with `#Z * δ ≤ E₀`,
  every disc about a point of `Z` eventually carrying energy at least `δ`;
* along the input end there are heights `σ i n`, `i < m`, above `max T₀ 2 + 1`, escaping along the
  end and drifting apart, with the window conditions of
  `exists_pos_forall_exists_strictMono_forall_levels_endChart_one_cappedExchange` for the
  constants `δ₁` and `ℓ₁`, and levels `w i`, Floer cylinders of `H_1(t) dt` and `J_1(t)` of energy
  at most `E₀` off finite sets `Z i` with `#(Z i) * κ₁ ≤ E₀`, to which the ends translated by the
  heights converge. The levels run between orbits `γ 0, …, γ m = x₁` of `H_1`, and the loops
  `t ↦ v(φ_1(s, t))` converge to `γ 0` as `s → ∞`;
* along the output end, read in the chart `ζ ↦ φ_∞(-ζ) + (c_{φ n}, 0)`, the same holds with the
  constants `δ_∞`, `ℓ_∞`, `κ_∞` for the data `-H_∞(-t) dt` and `J_∞(-t)`: the levels run between
  orbits `γ 0, …, γ m = (t ↦ x_∞(-t))` of `-H_∞(-t)`, and the loops `t ↦ v(φ_∞(-s, -t) + (c₀, 0))`
  converge to `γ 0` as `s → ∞`.

The loops of `v` converge pointwise in `M` and uniformly after applying `e`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_cappedExchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hHs₄ : ∀ q, q ≠ zero → ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hnd : ∀ q, q ≠ zero → ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hndinf : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) (hW : IsOpen W)
    (hC : IsCompact C) (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 1) → ∃ κ > 0, ∀ c ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J c z x v))
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart inf (-s, t) + (c, 0)) x = Jq inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p)) :
    ∃ δ > 0, ∃ δ₁ > 0, ∃ ℓ₁ > 0, ∃ κ₁ > 0, ∃ δ' > 0, ∃ ℓ' > 0, ∃ κ' > 0,
      ∀ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₁ xinf : ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1 →
      xinf ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H inf t)) 1 →
      (∀ k t, Tendsto (fun s ↦ u k (endChart one (s, t))) atTop (𝓝 (x₁ t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart inf (-s, t) + (c k, 0))) atTop (𝓝 (xinf t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          (∫ t in (0 : ℝ)..1, H one t (x₁ t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf t)) ≤
        A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 1} ∧
        Z.card * δ ≤ A + (B zero + ∑ q, B q) ∧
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
        (∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ₁ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ₁) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
              (u (φ n) ∘ endChart one) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ₁) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
                (u (φ n) ∘ endChart one) z) < ENNReal.ofReal δ₁) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = x₁ ∧
            (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ₁ ≤ A + (B zero + ∑ q, B q) ∧
              ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (w i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (endChart one (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i},
                IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq one y.2 (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2) (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) (w i))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
                (w i) y ≤ A + (B zero + ∑ q, B q) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart one (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart one (s, t))) atTop (𝓝 (γ 0 t))) ∧
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ') ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
              (fun ζ ↦ u (φ n) (endChart inf (-ζ) + (c (φ n), 0))) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ') ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                (fun ζ ↦ u (φ n) (endChart inf (-ζ) + (c (φ n), 0))) z) <
              ENNReal.ofReal δ') ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = (fun t ↦ xinf (-t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ' ≤ A + (B zero + ∑ q, B q) ∧
              ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (w i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (endChart inf (-(z + (σ i n, 0))) + (c (φ n), 0)))
                (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i},
                IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq inf (-y.2) (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i))
                (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) (w i) y ≤
                  A + (B zero + ∑ q, B q) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (endChart inf (-(s, t)) + (c₀, 0)))) (e ∘ γ 0)
              atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart inf (-(s, t)) + (c₀, 0))) atTop (𝓝 (γ 0 t)) := by
  -- The limit on `S₁` and its end orbits.
  obtain ⟨δ, hδ, hlim⟩ :=
    hω.exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_cappedExchange_ne_one
      hH hHs hHs₄ hnd hB hL hW hC hC₀₁ hCW hJ hJt hJc hJe hJe' he he_inj hde
  -- Without parameters there are no solutions.
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₁, hc₁⟩
  · exact ⟨δ, hδ, 1, one_pos, 1, one_pos, 1, one_pos, 1, one_pos, 1, one_pos, 1, one_pos,
      fun c _ _ _ _ hcC ↦ absurd (hcC 0) (notMem_empty _)⟩
  -- The chains of levels along the two ends.
  have hJq := endStructures_cappedExchange hω hC₀₁ hCW hJ hJt hJe hJe' hc₁
  obtain ⟨δ₁, hδ₁, ℓ₁, hℓ₁, κ₁, hκ₁, δ', hδ', ℓ', hℓ', κ', hκ', hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_cappedExchange (fun q _ ↦ hH q)
      hHs₄ (fun q hq ↦ (hJq q hq).1) (fun q hq ↦ (hJq q hq).2.1) (fun q hq ↦ (hJq q hq).2.2) he
      he_inj hde (hnd one (by decide)) hndinf
  refine ⟨δ, hδ, δ₁, hδ₁, ℓ₁, hℓ₁, κ₁, hκ₁, δ', hδ', ℓ', hℓ', κ', hκ',
    fun c u x₁ xinf A hcC hu hfl hx₁ hxinf hux₁ huxinf harea htop ↦ ?_⟩
  have hSS₁ : thricePuncturedSphereReal ⊆ {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1} :=
    fun z hz ↦ (mem_thricePuncturedSphereReal_iff.1 hz).2
  -- The end loops in the form of the energy theorems.
  have hux₁' (k : ℕ) (t : ℝ) : Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ t)) := by
    simpa only [endChart_mk] using hux₁ k t
  have huxinf' (k : ℕ) := tendsto_ofReal_add_cylindricalEndLift_inf (huxinf k)
  -- The energy over `S₁` is at most `E₀ = A + (B_0 + (B_0 + B_1 + B_∞))`.
  have hE (k : ℕ) := nonneg_and_lintegral_floerEnergyDensity_le_cappedExchange hω hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB hL (hC₀₁ (hcC k)).1 (hC₀₁ (hcC k)).2
    (((hu k).of_le (by norm_num)).mono hSS₁) (hux₁' k) (huxinf' k) (harea k)
    (fun z hz ↦ hJt _ (hcC k) z (hSS₁ hz) _) (fun z hz ↦ hfl k z (hSS₁ hz)) (htop k)
  -- The chains along both ends, along `φ₁` and all its further subsequences; the orbit of the
  -- output end in its positive chart is `x_∞` run backwards.
  obtain ⟨φ₁, hφ₁, hin, hout⟩ := hlev (T₀ := T₀) (L := fun _ ↦ L) (c := c) (u := u)
    (J := fun k ↦ J (c k)) (fun _ ↦ by linarith) (fun k ↦ (hC₀₁ (hcC k)).1)
    (fun k ↦ (hC₀₁ (hcC k)).2)
    (fun k s t x hs ↦ by
      simpa only [endSign_one, one_mul] using hJe _ (hcC k) one (by decide) s t x hs)
    (fun k ↦ hJe' _ (hcC k)) hu hfl (hE 0).1 (fun k ↦ (hE k).2) hx₁
    ((comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω (H inf)
      (γ := fun t ↦ xinf (-t))).1 (by simpa using hxinf))
    (fun k ↦ (he.continuous.tendsto _).comp (hux₁ k 0))
    (fun k ↦ by simpa only [Prod.neg_mk, neg_zero, Function.comp_def] using
      (he.continuous.tendsto _).comp (huxinf k 0))
  -- Along `φ₁`, a further subsequence `ψ` converges on `S₁` off the bubbling points.
  obtain ⟨ψ, hψ, c₀, hc₀, hcψ, Z, v, μ, hZ, hconc, hv, hconv, hpt, -, hvfl, hint_v, hδμ, -, hμE,
    ⟨y₁, hy₁, hy₁u, hy₁p⟩, ⟨yinf, hyinf, hyinfu, hyinfp⟩⟩ :=
    hlim (c := fun k ↦ c (φ₁ k)) (u := fun k ↦ u (φ₁ k)) (x₁ := fun _ ↦ x₁)
      (xinf := fun _ ↦ xinf) (fun k ↦ hcC _) (fun k ↦ hu _) (fun k ↦ hfl _)
      (fun k ↦ hux₁' _) (fun k ↦ huxinf' _) (fun k ↦ harea _) fun k ↦ htop _
  -- The number of bubbling points is bounded by the energy, since the masses are at least `δ`.
  refine ⟨φ₁ ∘ ψ, hφ₁.comp hψ, c₀, hc₀, hcψ, Z, v, hZ,
    card_mul_le_cappedExchange hω (hJt c₀ hc₀) hvfl hδμ hμE, hconc, hv, hconv, hpt, hvfl, hint_v,
    ?_, ?_⟩
  · -- The chain along the input end starts at the end orbit `y₁` of `v`.
    obtain ⟨m, σ, hσ, htop', hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw, hbase⟩ := hin hψ
    obtain rfl : γ 0 = y₁ := hbase strictMono_id (g := fun ζ ↦ v (endChart one ζ))
      (eventually_tendsto_endChart_one he.continuous hpt) hy₁
      ((he.continuous.tendsto _).comp (hy₁p 0))
    exact ⟨m, σ, hσ, htop', hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw, hy₁u, hy₁p⟩
  · -- The chain along the output end starts at the end orbit `y_∞` of `v`, run backwards.
    obtain ⟨m, σ, hσ, htop', hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw, hbase⟩ := hout hψ
    have hγ0 : γ 0 = fun t ↦ yinf (-t) := hbase strictMono_id
      (g := fun ζ ↦ v (endChart inf (-ζ) + (c₀, 0)))
      (eventually_tendsto_endChart_inf_add (hC₀₁ hc₀) hcψ he.continuous hv.continuousOn hconv)
      ((comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω (H inf)).1
        (by simpa using hyinf))
      (by simpa only [Prod.neg_mk, neg_zero, Function.comp_def] using
        (he.continuous.tendsto _).comp (hyinfp 0))
    refine ⟨m, σ, hσ, htop', hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw, ?_, fun t ↦ ?_⟩
    · simpa only [hγ0, Prod.neg_mk, Function.comp_def] using hyinfu.comp fun t ↦ -t
    · simpa only [hγ0, Prod.neg_mk] using hyinfp (-t)

end TauCeti.SmoothTwoForm.IsNondegenerate
