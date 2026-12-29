/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Congr

/-!
# Uniform derivative convergence after composition

Uniform derivative convergence remains uniform after composition with a fixed differentiable
map whose derivative is bounded on the set in question. A right inverse gives the identity
as limiting derivative. Uniform convergence of the derivatives also survives multiplication
by a fixed scalar function bounded with bounded derivative on the set, provided the values also
converge uniformly, by the product rule (`TendstoUniformlyOn.fderiv_smul`). No completeness is
required. On an open set, multiplication by a fixed `C¹` scalar function therefore preserves
locally uniform convergence of values and derivatives together to a differentiable limit
(`TendstoLocallyUniformlyOn.smul_and_fderiv_smul_of_contDiffOn`). Where the scalar function vanishes
nothing is needed of the maps, so cutoffs extend the convergence to larger open sets
(`TendstoLocallyUniformlyOn.smul_and_fderiv_smul_of_eqOn_zero`). These lemmas ask the maps to be
eventually differentiable near each point, jointly in the index and the point, which follows from
their being eventually differentiable on the open set
(`Filter.Eventually.eventually_prod_nhds_differentiableAt`).

Locally uniform convergence of values and derivatives together, on any set, only depends on the maps
near each point (`TendstoLocallyUniformlyOn.and_fderiv_congr_of_eventually_eq`), and on an open set
it passes to the composites with a fixed `C¹` map
(`TendstoLocallyUniformlyOn.comp_and_fderiv_comp_of_contDiffOn`). The members of a family that is
`C¹` in the parameter and the point together converge in this sense as the parameter converges
(`ContDiffOn.tendstoLocallyUniformlyOn_and_fderiv_of_uncurry`).

## References

* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set Filter
open scoped Topology

/-- A bounded derivative of the inner map preserves uniform convergence of derivatives
under composition, with the limit given by the chain rule. -/
theorem TendstoUniformlyOn.fderiv_comp
    {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {ι : Type*} {l : Filter ι} {K : Set G} {f : E → F} {g : G → E} {fseq : ι → E → F}
    (h : TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k)) (fderiv 𝕜 f) l (g '' K))
    (hg : ∀ x ∈ K, DifferentiableAt 𝕜 g x)
    (hs : ∀ᶠ k in l, ∀ x ∈ K, DifferentiableAt 𝕜 (fseq k) (g x)) {B : ℝ}
    (hB : ∀ x ∈ K, ‖fderiv 𝕜 g x‖ ≤ B) :
    TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k ∘ g))
      (fun x ↦ (fderiv 𝕜 f (g x)).comp (fderiv 𝕜 g x)) l K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hden : 0 < max B 0 + 1 := by positivity
  filter_upwards [hs, Metric.tendstoUniformlyOn_iff.mp h _ (div_pos hε hden)]
    with k hk hsmall x hx
  rw [dist_eq_norm, norm_sub_rev, _root_.fderiv_comp x (hk x hx) (hg x hx),
    ← ContinuousLinearMap.sub_comp]
  have hd : ‖fderiv 𝕜 (fseq k) (g x) - fderiv 𝕜 f (g x)‖ < ε / (max B 0 + 1) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hsmall _ (mem_image_of_mem g hx)
  calc
    _ ≤ ‖fderiv 𝕜 (fseq k) (g x) - fderiv 𝕜 f (g x)‖ * ‖fderiv 𝕜 g x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv 𝕜 (fseq k) (g x) - fderiv 𝕜 f (g x)‖ * (max B 0 + 1) := by
      gcongr
      exact (hB x hx).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
    _ < ε := (lt_div_iff₀ hden).mp hd

/-- If values and derivatives converge uniformly on `K`, then after multiplying by a fixed scalar
function `c`, bounded with bounded derivative on `K`, the derivatives still converge uniformly, to
the derivative of `c • f` given by the product rule. -/
theorem TendstoUniformlyOn.fderiv_smul
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : Type*} {l : Filter ι} {K : Set E} {f : E → F} {fseq : ι → E → F} {c : E → 𝕜}
    (h : TendstoUniformlyOn fseq f l K)
    (hd : TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k)) (fderiv 𝕜 f) l K)
    (hc : ∀ x ∈ K, DifferentiableAt 𝕜 c x) (hf : ∀ x ∈ K, DifferentiableAt 𝕜 f x)
    (hs : ∀ᶠ k in l, ∀ x ∈ K, DifferentiableAt 𝕜 (fseq k) x) {B : ℝ}
    (hB : ∀ x ∈ K, ‖c x‖ ≤ B ∧ ‖fderiv 𝕜 c x‖ ≤ B) :
    TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (fun x ↦ c x • fseq k x))
      (fderiv 𝕜 fun x ↦ c x • f x) l K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hden : 0 < 4 * (max B 0 + 1) := by positivity
  filter_upwards [hs, Metric.tendstoUniformlyOn_iff.mp h _ (div_pos hε hden),
    Metric.tendstoUniformlyOn_iff.mp hd _ (div_pos hε hden)] with k hk hsmall hdsmall x hx
  rw [dist_eq_norm, norm_sub_rev, fderiv_fun_smul (hc x hx) (hk x hx),
    fderiv_fun_smul (hc x hx) (hf x hx)]
  have h₀ : ‖fseq k x - f x‖ < ε / (4 * (max B 0 + 1)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hsmall x hx
  have h₁ : ‖fderiv 𝕜 (fseq k) x - fderiv 𝕜 f x‖ < ε / (4 * (max B 0 + 1)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hdsmall x hx
  have hB' : ‖c x‖ ≤ max B 0 + 1 ∧ ‖fderiv 𝕜 c x‖ ≤ max B 0 + 1 :=
    ⟨(hB x hx).1.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)),
      (hB x hx).2.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))⟩
  -- The difference is `c x • (∂fseq k - ∂f) + ∂c ⊗ (fseq k - f)`.
  have he : c x • fderiv 𝕜 (fseq k) x + (fderiv 𝕜 c x).smulRight (fseq k x) -
      (c x • fderiv 𝕜 f x + (fderiv 𝕜 c x).smulRight (f x)) =
      c x • (fderiv 𝕜 (fseq k) x - fderiv 𝕜 f x) +
        (fderiv 𝕜 c x).smulRight (fseq k x - f x) := by
    ext v
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_sub]
    abel
  set M := max B 0 + 1
  have hM : 0 < M := by positivity
  have h₂ : ‖c x‖ * ‖fderiv 𝕜 (fseq k) x - fderiv 𝕜 f x‖ ≤ M * (ε / (4 * M)) :=
    mul_le_mul hB'.1 h₁.le (norm_nonneg _) hM.le
  have h₃ : ‖fderiv 𝕜 c x‖ * ‖fseq k x - f x‖ ≤ M * (ε / (4 * M)) :=
    mul_le_mul hB'.2 h₀.le (norm_nonneg _) hM.le
  have h₄ : M * (ε / (4 * M)) = ε / 4 := by field_simp
  rw [he]
  calc _ ≤ ‖c x • (fderiv 𝕜 (fseq k) x - fderiv 𝕜 f x)‖ +
        ‖(fderiv 𝕜 c x).smulRight (fseq k x - f x)‖ := norm_add_le _ _
    _ ≤ ‖c x‖ * ‖fderiv 𝕜 (fseq k) x - fderiv 𝕜 f x‖ +
        ‖fderiv 𝕜 c x‖ * ‖fseq k x - f x‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact add_le_add_left
          (norm_smul_le (c x) (fderiv 𝕜 (fseq k) x - fderiv 𝕜 f x)) _
    _ < ε := by linarith [half_lt_self hε, h₂, h₃, h₄]

/-- Maps eventually differentiable on an open set `U` are, near each point of `U`, eventually
differentiable jointly in the index and the point. This is the differentiability hypothesis of
`TendstoLocallyUniformlyOn.smul_and_fderiv_smul_of_contDiffOn` and its relatives. -/
theorem Filter.Eventually.eventually_prod_nhds_differentiableAt
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : Type*} {l : Filter ι} {U : Set E} {fseq : ι → E → F}
    (h : ∀ᶠ k in l, DifferentiableOn 𝕜 (fseq k) U) (hU : IsOpen U) :
    ∀ x ∈ U, ∀ᶠ p : ι × E in l ×ˢ 𝓝 x, DifferentiableAt 𝕜 (fseq p.1) p.2 := fun x hx ↦ by
  filter_upwards [h.prod_mk (hU.mem_nhds hx)] with p hp
  exact hp.1.differentiableAt (hU.mem_nhds hp.2)

/-- If maps and their derivatives converge locally uniformly on an open set `U` to a map
differentiable on `U` and its derivative, the maps being eventually differentiable near each point
of `U`, then after multiplying by a fixed scalar function `c`, `C¹` on `U`, the values and the
derivatives still converge locally uniformly, to `c • f` and its derivative. -/
theorem TendstoLocallyUniformlyOn.smul_and_fderiv_smul_of_contDiffOn
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : Type*} {l : Filter ι} {U : Set E} {f : E → F} {fseq : ι → E → F} {c : E → 𝕜}
    (h : TendstoLocallyUniformlyOn fseq f l U)
    (hd : TendstoLocallyUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k)) (fderiv 𝕜 f) l U)
    (hU : IsOpen U) (hc : ContDiffOn 𝕜 1 c U) (hf : DifferentiableOn 𝕜 f U)
    (hs : ∀ x ∈ U, ∀ᶠ p : ι × E in l ×ˢ 𝓝 x, DifferentiableAt 𝕜 (fseq p.1) p.2) :
    TendstoLocallyUniformlyOn (fun k x ↦ c x • fseq k x) (fun x ↦ c x • f x) l U ∧
      TendstoLocallyUniformlyOn (fun k ↦ fderiv 𝕜 fun x ↦ c x • fseq k x)
        (fderiv 𝕜 fun x ↦ c x • f x) l U := by
  rw [hU.tendstoLocallyUniformlyOn_iff_forall_tendsto_sub] at h hd ⊢
  rw [hU.tendstoLocallyUniformlyOn_iff_forall_tendsto_sub]
  have hc₀ {x : E} (hx : x ∈ U) : Tendsto (fun p : ι × E ↦ c p.2) (l ×ˢ 𝓝 x) (𝓝 (c x)) :=
    (hc.continuousOn.continuousAt (hU.mem_nhds hx)).tendsto.comp tendsto_snd
  have hc₁ {x : E} (hx : x ∈ U) :
      Tendsto (fun p : ι × E ↦ fderiv 𝕜 c p.2) (l ×ˢ 𝓝 x) (𝓝 (fderiv 𝕜 c x)) :=
    ((hc.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hx)).tendsto.comp
      tendsto_snd
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa only [smul_sub, smul_zero] using (hc₀ hx).smul (h x hx)
  -- By the product rule the difference of the derivatives is
  -- `c • (∂fseq k - ∂f) + ∂c ⊗ (fseq k - f)`, and both terms tend to zero.
  have hr : Continuous fun q : (E →L[𝕜] 𝕜) × F ↦ q.1.smulRight q.2 := by fun_prop
  have hlim := ((hc₀ hx).smul (hd x hx)).add
    ((hr.tendsto _).comp ((hc₁ hx).prodMk_nhds (h x hx)))
  rw [smul_zero, ContinuousLinearMap.smulRight_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hs x hx, tendsto_snd.eventually (hU.mem_nhds hx)] with p hp hpU
  have hcp := (hc.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hpU)
  rw [fderiv_fun_smul hcp hp, fderiv_fun_smul hcp (hf.differentiableAt (hU.mem_nhds hpU))]
  ext v
  simp only [Function.comp_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_sub]
  abel

/-- **Cutting off a locally uniform `C¹` convergence.** Let maps and their derivatives converge
locally uniformly on an open set `U` to a map differentiable on `U` and its derivative, the maps
being eventually differentiable near each point of `U`. If a scalar function `c`, `C¹` on `U`,
vanishes on an open set `U'`, then the products with `c` and their derivatives converge locally
uniformly on `U ∪ U'`, whatever the maps are on `U'`. -/
theorem TendstoLocallyUniformlyOn.smul_and_fderiv_smul_of_eqOn_zero
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : Type*} {l : Filter ι} {U U' : Set E} {f : E → F} {fseq : ι → E → F} {c : E → 𝕜}
    (h : TendstoLocallyUniformlyOn fseq f l U)
    (hd : TendstoLocallyUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k)) (fderiv 𝕜 f) l U)
    (hU : IsOpen U) (hU' : IsOpen U') (hc : ContDiffOn 𝕜 1 c U) (hc' : EqOn c 0 U')
    (hf : DifferentiableOn 𝕜 f U)
    (hs : ∀ x ∈ U, ∀ᶠ p : ι × E in l ×ˢ 𝓝 x, DifferentiableAt 𝕜 (fseq p.1) p.2) :
    TendstoLocallyUniformlyOn (fun k x ↦ c x • fseq k x) (fun x ↦ c x • f x) l (U ∪ U') ∧
      TendstoLocallyUniformlyOn (fun k ↦ fderiv 𝕜 fun x ↦ c x • fseq k x)
        (fderiv 𝕜 fun x ↦ c x • f x) l (U ∪ U') := by
  -- On `U'` all the products and their derivatives vanish.
  have hz (g : E → F) {x : E} (hx : x ∈ U') : (fun x ↦ c x • g x) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hU'.mem_nhds hx] with y hy
    rw [hc' hy, Pi.zero_apply, zero_smul]
  obtain ⟨H₀, H₁⟩ := h.smul_and_fderiv_smul_of_contDiffOn hd hU hc hf hs
  exact ⟨H₀.union hU hU' ((TauCeti.tendstoLocallyUniformly_const _).tendstoLocallyUniformlyOn.congr
      fun k x hx ↦ (hz f hx).eq_of_nhds.trans (hz (fseq k) hx).eq_of_nhds.symm),
    H₁.union hU hU' ((TauCeti.tendstoLocallyUniformly_const _).tendstoLocallyUniformlyOn.congr
      fun k x hx ↦ (hz f hx).fderiv_eq.trans (hz (fseq k) hx).fderiv_eq.symm)⟩

/-- **Locally uniform `C¹` convergence depends only on the maps near each point.** Let the maps
`fseq k` and their derivatives converge locally uniformly on a set `U`. If near each point of `U`
the maps `gseq k` eventually agree with `fseq k`, then they and their derivatives converge locally
uniformly on `U` to the same limits. The neighbourhood and the index from which the maps
agree may depend on the point. -/
theorem TendstoLocallyUniformlyOn.and_fderiv_congr_of_eventually_eq
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {ι : Type*} {l : Filter ι} {U : Set E} {f : E → F}
    {f' : E → E →L[𝕜] F} {fseq gseq : ι → E → F}
    (h : TendstoLocallyUniformlyOn fseq f l U)
    (hd : TendstoLocallyUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k)) f' l U)
    (hg : ∀ x ∈ U, ∀ᶠ p : ι × E in l ×ˢ 𝓝 x, gseq p.1 p.2 = fseq p.1 p.2) :
    TendstoLocallyUniformlyOn gseq f l U ∧
      TendstoLocallyUniformlyOn (fun k ↦ fderiv 𝕜 (gseq k)) f' l U := by
  have hle (x : E) : l ×ˢ 𝓝[U] x ≤ l ×ˢ 𝓝 x := prod_mono le_rfl nhdsWithin_le_nhds
  refine ⟨h.congr_eventually fun x hx ↦ ((hg x hx).mono fun p hp ↦ hp.symm).filter_mono (hle x),
    hd.congr_eventually fun x hx ↦ .filter_mono (hle x) ?_⟩
  -- The derivatives agree wherever the maps agree on a neighbourhood.
  obtain ⟨A, hA, V, hV, hAV⟩ := eventually_prod_iff.1 (hg x hx)
  filter_upwards [hA.prod_mk (eventually_eventually_nhds.2 hV)] with p hp
  rw [Filter.EventuallyEq.fderiv_eq (hp.2.mono fun y hy ↦ hAV hp.1 hy : gseq p.1 =ᶠ[𝓝 p.2] _)]

/-- **Reading a locally uniform `C¹` convergence through a fixed map.** Let maps and their
derivatives converge locally uniformly on an open set `s` to a map differentiable on `s` and its
derivative, the maps being eventually differentiable near each point of `s`. If `g` is a `C¹` map
sending an open set `t` into `s`, then the composites with `g` and their derivatives converge
locally uniformly on `t`. -/
theorem TendstoLocallyUniformlyOn.comp_and_fderiv_comp_of_contDiffOn
    {𝕜 D E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : Type*} {l : Filter ι} {s : Set E} {t : Set D} {f : E → F} {fseq : ι → E → F} {g : D → E}
    (h : TendstoLocallyUniformlyOn fseq f l s)
    (hd : TendstoLocallyUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k)) (fderiv 𝕜 f) l s)
    (hs : IsOpen s) (ht : IsOpen t) (hgt : MapsTo g t s) (hg : ContDiffOn 𝕜 1 g t)
    (hf : DifferentiableOn 𝕜 f s)
    (hfs : ∀ y ∈ s, ∀ᶠ p : ι × E in l ×ˢ 𝓝 y, DifferentiableAt 𝕜 (fseq p.1) p.2) :
    TendstoLocallyUniformlyOn (fun k ↦ fseq k ∘ g) (f ∘ g) l t ∧
      TendstoLocallyUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k ∘ g)) (fderiv 𝕜 (f ∘ g)) l t := by
  refine ⟨h.comp g hgt hg.continuousOn, ?_⟩
  rw [ht.tendstoLocallyUniformlyOn_iff_forall_tendsto_sub]
  rw [hs.tendstoLocallyUniformlyOn_iff_forall_tendsto_sub] at hd
  intro x hx
  have hg' := hg.continuousOn_fderiv_of_isOpen ht le_rfl
  have hdiff {φ : E → F} {x : D} (hx : x ∈ t) (hφ : DifferentiableAt 𝕜 φ (g x)) :
      fderiv 𝕜 (φ ∘ g) x = (fderiv 𝕜 φ (g x)).comp (fderiv 𝕜 g x) :=
    fderiv_comp x hφ ((hg.differentiableOn one_ne_zero).differentiableAt (ht.mem_nhds hx))
  have hgx : Tendsto (fun p : ι × D ↦ (p.1, g p.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (g x)) :=
    tendsto_fst.prodMk ((hg.continuousOn.continuousAt (ht.mem_nhds hx)).tendsto.comp tendsto_snd)
  -- By the chain rule the difference of the derivatives is `(∂fseq k - ∂f) ∘ ∂g`.
  have hc : Continuous fun L : (E →L[𝕜] F) × (D →L[𝕜] E) ↦ L.1.comp L.2 := by fun_prop
  have hlim := (hc.tendsto _).comp (((hd _ (hgt hx)).comp hgx).prodMk_nhds
    ((hg'.continuousAt (ht.mem_nhds hx)).tendsto.comp tendsto_snd))
  rw [ContinuousLinearMap.zero_comp] at hlim
  refine hlim.congr' ?_
  filter_upwards [hgx.eventually (hfs _ (hgt hx)), tendsto_snd.eventually (ht.mem_nhds hx)]
    with p hp hpt
  rw [hdiff hpt hp, hdiff hpt (hf.differentiableAt (hs.mem_nhds (hgt hpt)))]
  simp only [Function.comp_apply, ContinuousLinearMap.sub_comp]

/-- Composing with a right inverse makes the composite derivatives converge uniformly
to the identity when the derivative of the right inverse is bounded. -/
theorem TendstoUniformlyOn.fderiv_comp_of_rightInverse
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : Type*} {l : Filter ι} {K : Set F} {f : E → F} {g : F → E} {fseq : ι → E → F}
    (h : TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k)) (fderiv 𝕜 f) l (g '' K))
    (hf : ∀ x ∈ K, DifferentiableAt 𝕜 f (g x))
    (hg : ∀ x ∈ K, DifferentiableAt 𝕜 g x)
    (hs : ∀ᶠ k in l, ∀ x ∈ K, DifferentiableAt 𝕜 (fseq k) (g x))
    (hfg : ∀ x ∈ K, f ∘ g =ᶠ[𝓝 x] id) {B : ℝ}
    (hB : ∀ x ∈ K, ‖fderiv 𝕜 g x‖ ≤ B) :
    TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (fseq k ∘ g))
      (fun _ ↦ ContinuousLinearMap.id 𝕜 F) l K := by
  refine (h.fderiv_comp hg hs hB).congr_right fun x hx ↦ ?_
  dsimp only
  rw [← _root_.fderiv_comp x (hf x hx) (hg x hx), (hfg x hx).fderiv_eq, fderiv_id]

/-- **A jointly `C¹` family converges in `C¹` locally uniformly.** If `(a, x) ↦ f a x` is `C¹` on
`s ×ˢ U`, with `s` a neighbourhood of `a₀` and `U` open, then the maps `f a` and their derivatives
converge locally uniformly on `U` to `f a₀` and its derivative as `a → a₀`. -/
theorem ContDiffOn.tendstoLocallyUniformlyOn_and_fderiv_of_uncurry
    {𝕜 P E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : P → E → F} {s : Set P} {U : Set E}
    {a₀ : P} (hf : ContDiffOn 𝕜 1 (Function.uncurry f) (s ×ˢ U)) (hs : s ∈ 𝓝 a₀)
    (hU : IsOpen U) :
    TendstoLocallyUniformlyOn f (f a₀) (𝓝 a₀) U ∧
      TendstoLocallyUniformlyOn (fun a ↦ fderiv 𝕜 (f a)) (fderiv 𝕜 (f a₀)) (𝓝 a₀) U := by
  have hf' (x) (hx : x ∈ U) : ContDiffAt 𝕜 1 (Function.uncurry f) (a₀, x) :=
    hf.contDiffAt (prod_mem_nhds hs (hU.mem_nhds hx))
  -- `ContDiffOn.fderiv_right` asks for smoothness of order `n + 1`; restate `C¹` with `n = 0`.
  have hf₁ : ContDiffOn 𝕜 (0 + 1) (Function.uncurry f) (s ×ˢ U) := by rwa [zero_add]
  have hd (x) (hx : x ∈ U) : ContinuousAt (fun p : P × E ↦ fderiv 𝕜 (f p.1) p.2) (a₀, x) :=
    (hf₁.fderiv_right hU).continuousOn.continuousAt (prod_mem_nhds hs (hU.mem_nhds hx))
  have hi (x : E) : ContinuousAt (fun y : E ↦ (a₀, y)) x := by fun_prop
  refine ⟨(hU.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn fun x hx ↦ ?_).2
    fun x hx ↦ ?_, (hU.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      fun x hx ↦ ?_).2 fun x hx ↦ ?_⟩
  · exact ((hf' x hx).continuousAt.comp (f := fun y ↦ (a₀, y)) (hi x)).continuousWithinAt
  · exact nhds_prod_eq (x := a₀) (y := x) ▸ (hf' x hx).continuousAt.tendsto
  · exact ((hd x hx).comp (f := fun y ↦ (a₀, y)) (hi x)).continuousWithinAt
  · exact nhds_prod_eq (x := a₀) (y := x) ▸ (hd x hx).tendsto
