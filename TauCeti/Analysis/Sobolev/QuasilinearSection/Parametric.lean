/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Sobolev.QuasilinearSection
import TauCeti.Analysis.Calculus.BumpFunction.TruncatedIdentity
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.FDeriv.ParametricSum
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Fredholm.LevelSet.Parametric

/-!
# Local parametric transversality for quasilinear first-order equations

Let `X` be a space of `Lᵖ(μ)` jets `x = (ξ, ξ_s, ξ_t)` on the plane whose values `ξ` have bounded
continuous representatives `e x`, as in `TauCeti.Analysis.Sobolev.QuasilinearSection`. This file
considers the equations

`ξ_s + A(z, ξ) ξ_t + G(z, ξ) + ∑ cᵢ gᵢ(z, ξ) = 0`, with `G(z, 0) = 0`,

depending on finitely many real parameters `cᵢ`, near the solution `ξ = 0`, `c = 0`. The
coefficients are given only for values of `ξ` in a ball `B(0, r)`, as happens when the unknown is a
map into a manifold read in a chart along a reference map.

`TauCeti.exists_mem_nhds_isNowhereDense_forall_exists_ae_linearization_eq` says the following. Let
the linearization `D` at `ξ = 0`, `c = 0` be Fredholm of index at most `0`, and let the functions
`gᵢ(z, 0)` span its cokernel. Then for `c` outside a nowhere dense set, every solution `(ξ, c)` near
`(0, 0)` is *regular*: the linearized equation at `ξ` can be solved for every right-hand side
in `Lᵖ`. The equation and its linearization are stated almost everywhere, in terms of the
coefficients themselves.

**Proof.** Composing the coefficients with a cutoff in the fibre
(`TauCeti.IsUniformlyC1On.comp_right`) makes them defined and uniformly `C¹` for all values, without
changing them near `ξ = 0`. The sections of `TauCeti.Analysis.Sobolev.QuasilinearSection` are then
strictly differentiable, and the local form of the Sard-Smale theorem
(`TauCeti.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_comp_inl`) applies. For index at
most `0` it needs no more than `C¹` regularity.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 and Appendix A.5 (the Sard-Smale theorem).
* S. Smale, *An infinite dimensional version of Sard's theorem*, Amer. J. Math. 87 (1965), 861–866.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace TauCeti

section Coefficients

variable {X V Y : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A family uniformly `C¹` on `B(0, r)`, composed with a cutoff in the fibre and extended by zero
to the parameters outside `U`, together with its fibre derivative: the bounds needed for the
quasilinear section hold everywhere, and nothing changes on the ball `B(0, δ)` where the cutoff is
the identity. -/
private theorem IsUniformlyC1On.exists_forall_eq_of_mem_ball {U : Set X} {r δ : ℝ}
    {H : X → V → Y} (h : IsUniformlyC1On U (ball 0 r) H) {κ : V → V} (hκ : ContDiff ℝ 1 κ)
    (hκc : HasCompactSupport κ) (hκr : ∀ y, κ y ∈ ball 0 r) (hκδ : ∀ y ∈ ball 0 δ, κ y = y) :
    ∃ (G : X → V → Y) (G' : X → V → V →L[ℝ] Y),
      (∀ z ∈ U, ∀ y ∈ ball 0 δ, G z y = H z y ∧ G' z y = fderiv ℝ (H z) y) ∧
      ContinuousOn (uncurry G) (U ×ˢ univ) ∧ ContinuousOn (uncurry G') (U ×ˢ univ) ∧
      (∀ z y, HasFDerivAt (G z) (G' z y) y) ∧ (∃ K : ℝ≥0, ∀ z y, ‖G' z y‖ ≤ K) ∧
      UniformEquicontinuous G' ∧
      ∀ C, 0 ≤ C → (∀ z ∈ U, ∀ y ∈ ball 0 r, ‖H z y‖ ≤ C) → ∀ z y, ‖G z y‖ ≤ C := by
  classical
  have hc := h.comp_right hκ hκc hκr
  obtain ⟨K, hK⟩ := hc.exists_norm_fderiv_le
  refine ⟨fun z y ↦ if z ∈ U then H z (κ y) else 0,
    fun z y ↦ if z ∈ U then fderiv ℝ (fun y ↦ H z (κ y)) y else 0, fun z hz y hy ↦ ?_,
    hc.continuousOn.congr fun q hq ↦ by simp [uncurry, hq.1],
    hc.continuousOn_fderiv.congr fun q hq ↦ by simp [uncurry, hq.1], fun z y ↦ ?_,
    ⟨K, fun z y ↦ ?_⟩, fun W hW ↦ ?_, fun C hC hHC z y ↦ ?_⟩
  · have hev : (fun y ↦ H z (κ y)) =ᶠ[𝓝 y] H z := by
      filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
      rw [hκδ y' hy']
    simp [hz, hκδ y hy, hev.fderiv_eq]
  · by_cases hz : z ∈ U
    · simpa [hz] using (hc.differentiableAt z hz y (mem_univ y)).hasFDerivAt
    · simpa [hz] using hasFDerivAt_const (0 : Y) y
  · by_cases hz : z ∈ U
    · simpa [hz] using hK z hz y (mem_univ y)
    · simp [hz]
  · filter_upwards [(uniformEquicontinuousOn_univ _).1 hc.uniformEquicontinuousOn_fderiv W hW]
      with q hq z
    by_cases hz : z ∈ U
    · simpa [hz] using hq ⟨z, hz⟩
    · simpa [hz] using refl_mem_uniformity hW
  · by_cases hz : z ∈ U
    · simpa [hz] using hHC z hz _ (hκr y)
    · simpa [hz] using hC

end Coefficients

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}
  {U : Set (ℝ × ℝ)} {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} {r C : ℝ}

/-- The quasilinear section of coefficients given on a ball in the fibre: a strictly differentiable
map `S` with `S 0 = 0` which, on the `x` with values in the ball `B(0, δ)` where the cutoff is the
identity, is `ξ_s + A(z, ξ) ξ_t + G(z, ξ) - G(z, 0)`, and whose derivative there is the
linearization of this expression. -/
private theorem exists_section (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hA : IsUniformlyC1On U (ball 0 r) A) (hAC : ∀ z ∈ U, ‖A z 0‖ ≤ C)
    (hG : IsUniformlyC1On U (ball 0 r) G) {κ : V → V} {δ : ℝ} (hκ : ContDiff ℝ 1 κ)
    (hκc : HasCompactSupport κ) (hκr : ∀ y, κ y ∈ ball 0 r) (hκδ : ∀ y ∈ ball 0 δ, κ y = y)
    (hδ : 0 < δ) :
    ∃ (S : X → Lp V p μ) (S' : X → X →L[ℝ] Lp V p μ), (∀ x, HasStrictFDerivAt S (S' x) x) ∧
      S 0 = 0 ∧ ∀ x, (∀ z, ‖e x z‖ < δ) →
        (S x =ᵐ[μ] fun z ↦ ((x : Lp (V × V × V) p μ) z).2.1 +
          A z (e x z) ((x : Lp (V × V × V) p μ) z).2.2 + (G z (e x z) - G z 0)) ∧
        ∀ h, S' x h =ᵐ[μ] fun z ↦ ((h : Lp (V × V × V) p μ) z).2.1 +
          A z (e x z) ((h : Lp (V × V × V) p μ) z).2.2 +
            fderiv ℝ (A z) (e x z) (e h z) ((x : Lp (V × V × V) p μ) z).2.2 +
            fderiv ℝ (G z) (e x z) (e h z) := by
  obtain ⟨C', hAC'⟩ := hA.exists_norm_le hAC
  obtain ⟨A₁, A₁', hA₁, hA₁c, hA₁'c, hA₁d, ⟨KA, hKA⟩, hA₁u, hA₁C⟩ :=
    hA.exists_forall_eq_of_mem_ball hκ hκc hκr hκδ
  have hA₁C := hA₁C (max C' 0) (le_max_right _ _)
    fun z hz y hy ↦ (hAC' z hz y hy).trans (le_max_left _ _)
  obtain ⟨G₁, G₁', hG₁, hG₁c, hG₁'c, hG₁d, ⟨KG, hKG⟩, hG₁u, -⟩ :=
    hG.exists_forall_eq_of_mem_ball hκ hκc hκr hκδ
  have hz : AEStronglyMeasurable (0 : ℝ × ℝ → V) μ := aestronglyMeasurable_zero
  have hB (z : ℝ × ℝ) : ‖(0 : ℝ × ℝ → V) z‖ ≤ 0 := by simp
  refine ⟨quasilinearSection e A₁ G₁ 0 0, quasilinearLinearization e A₁ A₁' G₁' 0 0,
    hasStrictFDerivAt_quasilinearSection he hU hA₁c hG₁c hA₁'c hG₁'c hz hz hB hA₁C hA₁d hKA hA₁u
      hG₁d hKG hG₁u, quasilinearSection_zero, fun x hx ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · filter_upwards [hU, quasilinearSection_apply_ae he hU hA₁c hG₁c hz hz hB hA₁C
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hA₁d z) (hKA z))
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hG₁d z) (hKG z)) x] with z hzU h
    have hxz := mem_ball_zero_iff.2 (hx z)
    simpa [(hA₁ z hzU _ hxz).1, (hG₁ z hzU _ hxz).1, (hG₁ z hzU _ (mem_ball_self hδ)).1] using h
  · filter_upwards [hU, he h, quasilinearLinearization_apply_ae hU hA₁c hA₁'c hG₁'c hz hz hB hA₁C
      hKA hKG x h] with z hzU hh h
    have hxz := mem_ball_zero_iff.2 (hx z)
    rw [h, hh]
    simp only [Pi.zero_apply, zero_add, map_zero, add_zero, (hA₁ z hzU _ hxz).1,
      (hA₁ z hzU _ hxz).2, (hG₁ z hzU _ hxz).2]
    abel

/-- Local parametric transversality for the family `S + ∑ cᵢ Nᵢ` of maps between Banach spaces near
a zero of `S` at which `S` is Fredholm of index at most `0` and the vectors `Nᵢ 0` span the
cokernel. -/
private theorem exists_mem_nhds_isNowhereDense_forall_surjective_add_sum_smul {B Y ι : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [Fintype ι] {S : B → Y} {S' : B → B →L[ℝ] Y}
    {N : ι → B → Y} {N' : ι → B → B →L[ℝ] Y} (hS : ∀ x, HasStrictFDerivAt S (S' x) x)
    (hN : ∀ i x, HasStrictFDerivAt (N i) (N' i x) x) (hS0 : S 0 = 0) (hDF : (S' 0).IsFredholm)
    (hind : (S' 0).index ≤ 0)
    (hspan : (S' 0).range ⊔ Submodule.span ℝ (range fun i ↦ N i 0) = ⊤) :
    ∃ U' ∈ 𝓝 (0 : B × (ι → ℝ)), ∃ Z : Set (ι → ℝ), IsNowhereDense Z ∧ ∀ x c, (x, c) ∈ U' →
      S x + ∑ i, c i • N i x = 0 → c ∉ Z → Surjective (S' x + ∑ i, c i • N' i x) := by
  have hf (x : B) (c : ι → ℝ) := (hS x).add_sum_smul_snd c (hN · x)
  obtain ⟨U', hU', Z, hZ, hreg⟩ :=
    exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_comp_inl
      (f := fun q : B × (ι → ℝ) ↦ S q.1 + ∑ i, q.2 i • N i q.1) (c := 0) (n := 1) (D := S' 0)
      (z := 0) (T := (Fintype.linearCombination ℝ fun i ↦ N i 0).toContinuousLinearMap)
      (by simp [hS0]) (((contDiff_one_of_forall_hasStrictFDerivAt hS).add_sum_smul_snd
        fun i ↦ contDiff_one_of_forall_hasStrictFDerivAt (hN i)).contDiffAt)
      (by simpa using! (hf 0 0).hasFDerivAt) hDF
      (by rwa [LinearMap.coe_toContinuousLinearMap, Fintype.range_linearCombination])
      (by rw [Int.toNat_eq_zero.2 hind]; exact one_pos)
  refine ⟨U', hU', Z, hZ, fun x c hxc h0 hc ↦ ?_⟩
  have h := hreg x c hxc h0 hc
  rwa [(hf x c).hasFDerivAt.fderiv, ContinuousLinearMap.coprod_comp_inl] at h

omit [Fact (1 ≤ p)] in
/-- The class of a finite linear combination in `Lᵖ`, computed almost everywhere. -/
private theorem coeFn_add_sum_smul {ι : Type*} [Fintype ι] (s : Lp V p μ) (c : ι → ℝ)
    (w : ι → Lp V p μ) : ⇑(s + ∑ i, c i • w i) =ᵐ[μ] fun z ↦ s z + ∑ i, c i • w i z := by
  filter_upwards [Lp.coeFn_add s (∑ i, c i • w i), Lp.coeFn_finsetSum Finset.univ fun i ↦ c i • w i,
    ae_all_iff.2 fun i ↦ Lp.coeFn_smul (c i) (w i)] with z h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, Finset.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ h₃ i)

/-- **Local parametric transversality for quasilinear first-order equations.** Let the coefficients
`A`, `G` and the variations `gᵢ` be uniformly `C¹` on the ball `B(0, r)` for `z ∈ U`, with
`A(z, 0)` bounded and `G(z, 0) = 0`, so that `ξ = 0` solves the equation with `c = 0`. Let the
linearization `D h = h_s + A(z, 0) h_t + ∂_y G(z, 0) h` be Fredholm of index at most `0`, and let
its range together with the classes `dᵢ` of `gᵢ(z, 0)` span `Lᵖ`. Then there are a neighbourhood
`U'` of `(0, 0)` and a nowhere dense set `N` of parameters such that every `(x, c) ∈ U'` takes
values in `B(0, r)`, and if `x` solves

`ξ_s + A(z, ξ) ξ_t + G(z, ξ) + ∑ cᵢ gᵢ(z, ξ) = 0`

almost everywhere and `c ∉ N`, then the linearization of this equation at `x` is onto `Lᵖ`. -/
theorem exists_mem_nhds_isNowhereDense_forall_exists_ae_linearization_eq [FiniteDimensional ℝ V]
    [CompleteSpace X] {ι : Type*} [Fintype ι] {g : ι → ℝ × ℝ → V → V} {D : X →L[ℝ] Lp V p μ}
    {d : ι → Lp V p μ}
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hr : 0 < r) (hA : IsUniformlyC1On U (ball 0 r) A) (hAC : ∀ z ∈ U, ‖A z 0‖ ≤ C)
    (hG : IsUniformlyC1On U (ball 0 r) G) (hG0 : ∀ z ∈ U, G z 0 = 0)
    (hg : ∀ i, IsUniformlyC1On U (ball 0 r) (g i)) (hd : ∀ i, d i =ᵐ[μ] fun z ↦ g i z 0)
    (hD : ∀ h : X, D h =ᵐ[μ] fun z ↦ ((h : Lp (V × V × V) p μ) z).2.1 +
      A z 0 ((h : Lp (V × V × V) p μ) z).2.2 + fderiv ℝ (G z) 0 ((h : Lp (V × V × V) p μ) z).1)
    (hDF : D.IsFredholm) (hind : D.index ≤ 0) (hspan : D.range ⊔ Submodule.span ℝ (range d) = ⊤) :
    ∃ U' ∈ 𝓝 (0 : X × (ι → ℝ)), ∃ N : Set (ι → ℝ), IsNowhereDense N ∧ ∀ x c, (x, c) ∈ U' →
      (∀ z, ‖e x z‖ < r) ∧
      ((∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).2.1 +
          A z (e x z) ((x : Lp (V × V × V) p μ) z).2.2 + G z (e x z) +
            ∑ i, c i • g i z (e x z) = 0) →
        c ∉ N → ∀ φ : Lp V p μ, ∃ h : X, ∀ᵐ z ∂μ,
          ((h : Lp (V × V × V) p μ) z).2.1 + A z (e x z) ((h : Lp (V × V × V) p μ) z).2.2 +
            fderiv ℝ (A z) (e x z) (e h z) ((x : Lp (V × V × V) p μ) z).2.2 +
            fderiv ℝ (G z) (e x z) (e h z) + ∑ i, c i • fderiv ℝ (g i z) (e x z) (e h z) =
              φ z) := by
  -- Cut the coefficients off in the fibre, keeping them on a small ball `ball 0 δ`.
  obtain ⟨κ, hκ, hκc, hκr, hκ1⟩ := exists_contDiff_hasCompactSupport_eventuallyEq_id_mem_ball V hr
  obtain ⟨δ, hδ, hκδ⟩ := Metric.eventually_nhds_iff_ball.1 hκ1
  replace hκ := hκ.of_le (m := 1) (by simp)
  -- The sections of the equation and of the variations. The first component `ξ_s` is itself the
  -- section `S₀` with zero coefficients, and is subtracted from the sections of the variations.
  have h0 := IsUniformlyC1On.const (V := V) U (ball 0 r) (0 : V →L[ℝ] V)
  obtain ⟨S, S', hS, hS0, hSx⟩ := exists_section he hU hA hAC hG hκ hκc hκr hκδ hδ
  obtain ⟨S₀, S₀', hS₀, hS₀0, hS₀x⟩ := exists_section he hU h0 (C := 0) (by simp)
    (IsUniformlyC1On.const U (ball 0 r) (0 : V)) hκ hκc hκr hκδ hδ
  choose T T' hT hT0 hTx using fun i ↦
    exists_section he hU h0 (C := 0) (by simp) (hg i) hκ hκc hκr hκδ hδ
  have hN (i : ι) (x : X) : HasStrictFDerivAt (fun x ↦ T i x - S₀ x + d i) (T' i x - S₀' x) x :=
    ((hT i x).sub (hS₀ x)).add_const _
  have hSD : S' 0 = D := by
    refine ContinuousLinearMap.ext fun h ↦ Lp.ext ?_
    filter_upwards [hD h, (hSx 0 (by simpa using hδ)).2 h, he h, Lp.coeFn_zero (V × V × V) p μ]
      with z h₁ h₂ h₃ h₄
    rw [Submodule.coe_zero, h₄] at h₂
    simp [h₁, h₂, h₃]
  obtain ⟨U₁, hU₁, N, hNd, hreg⟩ := exists_mem_nhds_isNowhereDense_forall_surjective_add_sum_smul
    hS hN hS0 (hSD ▸ hDF) (hSD ▸ hind) (by simpa [hSD, hT0, hS₀0] using hspan)
  have hVo : ∀ᶠ q : X × (ι → ℝ) in 𝓝 0, ‖e q.1‖ < δ :=
    ((e.continuous.comp continuous_fst).norm.tendsto' 0 0 (by simp)).eventually_lt_const hδ
  refine ⟨_, inter_mem hU₁ hVo, N, hNd, fun x c hxc ↦ ?_⟩
  have hx (z : ℝ × ℝ) : ‖e x z‖ < δ := ((e x).norm_coe_le_norm z).trans_lt hxc.2
  refine ⟨fun z ↦ by simpa [hκδ _ (mem_ball_zero_iff.2 (hx z))] using hκr (e x z),
    fun hsol hcN φ ↦ ?_⟩
  -- A solution of the equation is a zero of the perturbed section, hence regular.
  have hzero : S x + ∑ i, c i • (T i x - S₀ x + d i) = 0 := by
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [coeFn_add_sum_smul (S x) c fun i ↦ T i x - S₀ x + d i, (hSx x hx).1,
      ae_all_iff.2 fun i ↦ (hTx i x hx).1, (hS₀x x hx).1,
      ae_all_iff.2 fun i ↦ Lp.coeFn_sub (T i x) (S₀ x),
      ae_all_iff.2 fun i ↦ Lp.coeFn_add (T i x - S₀ x) (d i), ae_all_iff.2 hd, hsol, hU]
      with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hzU
    rw [h₁, h₂, Pi.zero_apply, hG0 z hzU, sub_zero]
    refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)) h₈
    rw [h₆, Pi.add_apply, h₅, Pi.sub_apply, h₃, h₄, h₇]
    simp
  obtain ⟨h, rfl⟩ := hreg x c hxc.1 hzero hcN φ
  refine ⟨h, ?_⟩
  simp only [add_apply, sum_apply, smul_apply, sub_apply]
  filter_upwards [coeFn_add_sum_smul (S' x h) c fun i ↦ T' i x h - S₀' x h, (hSx x hx).2 h,
    ae_all_iff.2 fun i ↦ (hTx i x hx).2 h, (hS₀x x hx).2 h,
    ae_all_iff.2 fun i ↦ Lp.coeFn_sub (T' i x h) (S₀' x h)] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [h₅, Pi.sub_apply, h₃, h₄]
  simp

end TauCeti
