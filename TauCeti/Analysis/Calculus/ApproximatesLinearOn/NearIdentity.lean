/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Analysis.Calculus.Hadamard.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation

/-!
# Families of maps near the identity as families of homeomorphisms

Let `F (x, p)` be a family of maps of a finite-dimensional real normed space `E`, depending on a
parameter `p` in another finite-dimensional real normed space, smooth jointly in `(x, p)` on an
open set, and equal to the identity near a compact set `L` at the parameter `p₀`. For parameters
near `p₀` the maps `F (·, p)` are then close to the identity on `L`, together with their
derivatives. This file replaces them by a family of global homeomorphisms `κ p` of `E`, defined
for every parameter (`TauCeti.exists_homeomorph_family_eq_of_eventually_eq_id`):

* `κ p` agrees with `F (·, p)` on `L` for every `p` near `p₀`;
* `(x, p) ↦ κ p x` is smooth, every `(κ p)⁻¹` is smooth, and `(z, p) ↦ (κ p)⁻¹ z` is continuous;
* every `κ p` moves points by at most a prescribed `ε > 0`;
* every derivative of every `κ p` is invertible, and so is every averaged derivative
  `∫₀¹ Dκ_p(y + t (x - y)) dt` (`hadamardFactor`).

This is how a smooth family of changes of coordinates between open sets, such as the transition
maps of charts moved by a smooth group action near a fixed group element, is fed to theorems
stated for families of global homeomorphisms.

The construction is `κ p x = x + θ(p) χ(x) (F (x, p) - x)`, with smooth cutoffs `χ` equal to `1`
on `L` and `θ` equal to `1` near `p₀`. By compactness of the support of `χ`, the deviation
`χ(x) (F (x, p) - x)` and its derivative in `x` are uniformly small for `p` near `p₀`, where `θ`
is supported. A perturbation of the identity by a map that is `1 / 2`-Lipschitz is a homeomorphism
(`LipschitzWith.idAddHomeomorph`), with smooth inverse when the perturbation is smooth
(`LipschitzWith.contDiff_idAddHomeomorph_symm`), and inverses depending continuously on the
parameter (`LipschitzWith.continuous_idAddHomeomorph_symm`).
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff NNReal

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

namespace TauCeti

omit [FiniteDimensional ℝ P] in
/-- The deviation `χ(x) (F (x, p) - x)` from the identity, cut off by `χ` equal to `1` on `L`: it is
smooth for `p` in an open neighbourhood `V` of `p₀`, equals `F (x, p) - x` on `L`, vanishes at
`p₀` and vanishes off a compact set `K`. -/
private theorem exists_contDiffAt_cutoff_deviation {F : E × P → E} {O : Set (E × P)}
    (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) {L : Set E} (hL : IsCompact L) {p₀ : P}
    (hLO : ∀ x ∈ L, (x, p₀) ∈ O) (hF₀ : ∀ᶠ x in 𝓝ˢ L, F (x, p₀) = x) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ ∃ K : Set E, IsCompact K ∧ ∃ G : E × P → E,
      (∀ q, q.2 ∈ V → ContDiffAt ℝ ∞ G q) ∧ (∀ p, ∀ x ∈ L, G (x, p) = F (x, p) - x) ∧
      (∀ x, G (x, p₀) = 0) ∧ ∀ p, ∀ x ∉ K, G (x, p) = 0 := by
  -- Open sets `U ⊇ L` and `V ∋ p₀` with `U × V ⊆ O` and `F (·, p₀) = id` on `U`.
  obtain ⟨U₀, hU₀o, hLU₀, hU₀⟩ := mem_nhdsSet_iff_exists.1 hF₀
  obtain ⟨U, V, hUo, hVo, hLU, hpV, hUV⟩ := generalized_tube_lemma hL
    (isCompact_singleton (x := p₀)) (hO.inter (hU₀o.prod isOpen_univ)) fun ⟨x, p⟩ ⟨hx, hp⟩ ↦ by
      obtain rfl : p = p₀ := mem_singleton_iff.1 hp
      exact ⟨hLO x hx, hLU₀ hx, mem_univ _⟩
  -- A cutoff `χ` equal to `1` near `L`, supported in `U`.
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤) (Ω := ⟨U, hUo⟩) hL hLU
  have hχK (x : E) (hx : x ∉ tsupport χ) : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  refine ⟨V, hVo, hpV rfl, tsupport χ, χ.hasCompactSupport.isCompact,
    fun q ↦ χ q.1 • (F q - q.1), fun q hq ↦ ?_, fun p x hx ↦ ?_, fun x ↦ ?_,
    fun p x hx ↦ by simp [hχK x hx]⟩
  · -- `χ ∘ fst` is supported in `U × P`, and `F` is smooth on `U × V`.
    refine (contDiffOn_smul_of_tsupport_subset (χ := fun q : E × P ↦ χ q.1) (t := univ ×ˢ V)
      (χ.contDiff.comp contDiff_fst).contDiffOn
      ((hF.mono fun q' hq' ↦ by
          rw [mem_inter_iff, mem_prod, mem_prod] at hq'
          exact (hUV ⟨hq'.2.1, hq'.1.2⟩).1).sub
        contDiffOn_fst)
      (hUo.prod isOpen_univ) ((tsupport_comp_subset_preimage _ continuous_fst).trans
        fun q' hq' ↦ ⟨χ.tsupport_subset hq', mem_univ _⟩)).contDiffAt
      ((isOpen_univ.prod hVo).mem_nhds ⟨mem_univ _, hq⟩)
  · simp [hχ1.self_of_nhdsSet x hx]
  · by_cases hx : x ∈ tsupport χ
    · have h : F (x, p₀) = x := hU₀ (hUV (mk_mem_prod (χ.tsupport_subset hx) (hpV rfl))).2.1
      simp [h]
    · simp [hχK x hx]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
/-- A family `G (x, p)` smooth for `p` near `p₀`, vanishing at `p₀` and off a compact set of `x`, is
small together with its derivative in `x`, uniformly in `x`, for `p` near `p₀`. -/
private theorem eventually_forall_norm_le_and_norm_fderiv_le {G : E × P → E} {V : Set P}
    (hV : IsOpen V) {p₀ : P} (hp₀ : p₀ ∈ V) (hG : ∀ q, q.2 ∈ V → ContDiffAt ℝ ∞ G q)
    {K : Set E} (hK : IsCompact K) (hG₀ : ∀ x, G (x, p₀) = 0) (hGK : ∀ p, ∀ x ∉ K, G (x, p) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 p₀, ∀ x, ‖G (x, p)‖ ≤ ε ∧ ‖fderiv ℝ (fun y ↦ G (y, p)) x‖ ≤ 1 / 2 := by
  -- The derivative in `x` is continuous in `(x, p)` for `p ∈ V`.
  have hD (q : E × P) (hq : q.2 ∈ V) :
      ContinuousAt (fun q ↦ fderiv ℝ (fun y ↦ G (y, q.2)) q.1) q := by
    have hc : ContinuousAt (fun q ↦ (fderiv ℝ G q).comp (ContinuousLinearMap.inl ℝ E P)) q :=
      ((hG q hq).fderiv_right (m := 0) (by simp)).continuousAt.clm_comp continuousAt_const
    refine hc.congr ?_
    filter_upwards [(isOpen_univ.prod hV).mem_nhds (mk_mem_prod (mem_univ q.1) hq)] with q' hq'
    exact (((hG q' hq'.2).differentiableAt (by simp)).hasFDerivAt.comp q'.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q'.1 q'.2)).fderiv.symm
  -- Off `K` both vanish, and at `p₀` they vanish everywhere.
  have hDK (p : P) (x : E) (hx : x ∉ K) : fderiv ℝ (fun y ↦ G (y, p)) x = 0 := by
    have h : (fun y ↦ G (y, p)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hGK p y hy
    rw [h.fderiv_eq, fderiv_const_apply]
  have hD₀ (x : E) : fderiv ℝ (fun y ↦ G (y, p₀)) x = 0 := by
    simp only [hG₀, fderiv_const_apply]
  have hsmall : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, ‖G (x, p)‖ < ε ∧
      ‖fderiv ℝ (fun y ↦ G (y, p)) x‖ < 1 / 2 := by
    refine hK.eventually_forall_of_forall_eventually fun x _ ↦ ?_
    have hG' : ∀ᶠ q in 𝓝 (x, p₀), ‖G q‖ < ε :=
      ((hG (x, p₀) hp₀).continuousAt.norm).eventually (gt_mem_nhds (by simp [hG₀, hε]))
    have hD' : ∀ᶠ q in 𝓝 (x, p₀), ‖fderiv ℝ (fun y ↦ G (y, q.2)) q.1‖ < 1 / 2 :=
      ((hD (x, p₀) hp₀).norm).eventually (gt_mem_nhds (by simp [hD₀]))
    exact (continuous_swap.tendsto (p₀, x)).eventually (hG'.and hD')
  filter_upwards [hsmall] with p hp x
  by_cases hx : x ∈ K
  · exact ⟨(hp x hx).1.le, (hp x hx).2.le⟩
  · simp [hGK p x hx, hDK p x hx, hε.le]

/-- **A smooth perturbation of the identity.** Under the hypotheses of
`TauCeti.exists_homeomorph_family_eq_of_eventually_eq_id`, there are a neighbourhood `W` of `p₀`
and a smooth `h : E × P → E` equal to `F (x, p) - x` for `x ∈ L` and `p ∈ W`, of norm at most `ε`
and with derivative in `x` of norm at most `1 / 2` everywhere: the deviation of
`exists_contDiffAt_cutoff_deviation` cut off in `p` near `p₀`. -/
private theorem exists_contDiff_perturbation {F : E × P → E} {O : Set (E × P)}
    (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) {L : Set E} (hL : IsCompact L) {p₀ : P}
    (hLO : ∀ x ∈ L, (x, p₀) ∈ O) (hF₀ : ∀ᶠ x in 𝓝ˢ L, F (x, p₀) = x) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 p₀, ∃ h : E × P → E, ContDiff ℝ ∞ h ∧ (∀ p ∈ W, ∀ x ∈ L, h (x, p) = F (x, p) - x) ∧
      (∀ p x, ‖h (x, p)‖ ≤ ε) ∧ ∀ p x, ‖fderiv ℝ (fun y ↦ h (y, p)) x‖ ≤ 1 / 2 := by
  obtain ⟨V, hVo, hp₀V, K, hK, G, hGV, hGL, hG₀, hGK⟩ :=
    exists_contDiffAt_cutoff_deviation hO hF hL hLO hF₀
  obtain ⟨V', hV'sub, hV'o, hp₀V'⟩ := mem_nhds_iff.1
    ((eventually_forall_norm_le_and_norm_fderiv_le hVo hp₀V hGV hK hG₀ hGK hε).and
      (hVo.mem_nhds hp₀V))
  -- A cutoff `θ` equal to `1` near `p₀`, supported in `V'`; the perturbation is `θ(p) G (x, p)`.
  obtain ⟨θ, hθ1, hθI⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨V', hV'o⟩) (isCompact_singleton (x := p₀)) (singleton_subset_iff.2 hp₀V')
  have hθ0 (p : P) (hp : p ∉ V') : θ p = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hp (θ.tsupport_subset h)
  have hθG (p : P) (x : E) : |θ p| * ‖G (x, p)‖ ≤ ‖G (x, p)‖ := by
    rw [abs_of_nonneg (hθI p).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθI p).2
  refine ⟨{p | θ p = 1}, hθ1.filter_mono (by rw [nhdsSet_singleton]), fun q ↦ θ q.2 • G q,
    ?_, fun p hp x hx ↦ by
      rw [mem_ofPred_eq] at hp; simp [hp, hGL p x hx], fun p x ↦ ?_, fun p x ↦ ?_⟩
  · -- `θ ∘ snd` is supported in `E × V'`, and `G` is smooth on `E × V`.
    exact ContDiffOn.contDiff_smul_of_tsupport_subset (ψ := fun q : E × P ↦ θ q.2) (s := univ ×ˢ V)
      (fun q hq ↦ (hGV q hq.2).contDiffWithinAt) (isOpen_univ.prod hVo)
      (θ.contDiff.comp contDiff_snd).contDiffOn
      ((tsupport_comp_subset_preimage _ continuous_snd).trans
        fun q hq ↦ ⟨mem_univ _, (hV'sub (θ.tsupport_subset hq)).2⟩)
  · by_cases hp : p ∈ V'
    · simpa only [norm_smul, Real.norm_eq_abs] using (hθG p x).trans ((hV'sub hp).1 x).1
    · simp [hθ0 p hp, hε.le]
  · -- The derivative in `x` is `θ(p)` times that of `G`.
    by_cases hp : p ∈ V'
    · have hd : fderiv ℝ (fun y ↦ θ p • G (y, p)) x = θ p • fderiv ℝ (fun y ↦ G (y, p)) x :=
        fderiv_const_smul (((hGV (x, p) (hV'sub hp).2).differentiableAt (by simp)).comp
          (f := fun y ↦ (y, p)) x (by fun_prop)) (θ p)
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθI p).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hθI p).2).trans ((hV'sub hp).1 x).2
    · simp [hθ0 p hp]

/-- **A family of maps near the identity agrees with a family of homeomorphisms.** Let `F` be
smooth on an open set `O` of `E × P`, let `L` be a compact subset of `E` with `L × {p₀} ⊆ O`, and
assume `F (x, p₀) = x` for `x` near `L`. For every `ε > 0` there are a neighbourhood `W` of `p₀`
and homeomorphisms `κ p` of `E`, for all `p : P`, such that `(x, p) ↦ κ p x` is smooth, every
`(κ p)⁻¹` is smooth, `(z, p) ↦ (κ p)⁻¹ z` is continuous, `κ p = F (·, p)` on `L` for `p ∈ W`,
every `κ p` moves points by at most `ε`, and all derivatives and averaged derivatives of every
`κ p` are invertible. -/
theorem exists_homeomorph_family_eq_of_eventually_eq_id {F : E × P → E} {O : Set (E × P)}
    (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) {L : Set E} (hL : IsCompact L) {p₀ : P}
    (hLO : ∀ x ∈ L, (x, p₀) ∈ O) (hF₀ : ∀ᶠ x in 𝓝ˢ L, F (x, p₀) = x) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 p₀, ∃ κ : P → E ≃ₜ E, ContDiff ℝ ∞ (fun q : E × P ↦ κ q.2 q.1) ∧
      (∀ p, ContDiff ℝ ∞ (κ p).symm) ∧ Continuous (fun q : E × P ↦ (κ q.2).symm q.1) ∧
      (∀ p ∈ W, ∀ x ∈ L, κ p x = F (x, p)) ∧ (∀ p x, ‖κ p x - x‖ ≤ ε) ∧
      (∀ p x, IsUnit (fderiv ℝ (κ p) x)) ∧ ∀ p x y, IsUnit (hadamardFactor (κ p) y x) := by
  obtain ⟨W, hW, h, hh, hhF, hhε, hhD⟩ := exists_contDiff_perturbation hO hF hL hLO hF₀ hε
  have hhp (p : P) : ContDiff ℝ ∞ fun y ↦ h (y, p) := hh.comp (contDiff_id.prodMk contDiff_const)
  -- Each `x ↦ x + h (x, p)` is a perturbation of the identity by a `1 / 2`-Lipschitz map.
  have hlip (p : P) : LipschitzWith (1 / 2) fun y ↦ h (y, p) :=
    lipschitzWith_of_nnNorm_fderiv_le ((hhp p).differentiable (by simp)) fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact_mod_cast hhD p x
  have hK1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  -- Endomorphisms within `1 / 2` of the identity are invertible.
  have hunit (A : E →L[ℝ] E) (hA : ‖A - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) : IsUnit A := by
    have h1 : ‖(1 : E →L[ℝ] E) - A‖ < 1 := by
      rw [← norm_neg, neg_sub]
      exact hA.trans_lt (by norm_num)
    simpa using (Units.oneSub ((1 : E →L[ℝ] E) - A) h1).isUnit
  have hfd (p : P) (x : E) : fderiv ℝ ((hlip p).idAddHomeomorph ℝ hK1) x -
      ContinuousLinearMap.id ℝ E = fderiv ℝ (fun y ↦ h (y, p)) x := by
    have hd : fderiv ℝ (fun y ↦ y + h (y, p)) x =
        ContinuousLinearMap.id ℝ E + fderiv ℝ (fun y ↦ h (y, p)) x :=
      (fderiv_add differentiableAt_id ((hhp p).differentiable (by simp) x)).trans
        (by rw [fderiv_id])
    rw [LipschitzWith.coe_idAddHomeomorph, hd, add_sub_cancel_left]
  refine ⟨W, hW, fun p ↦ (hlip p).idAddHomeomorph ℝ hK1, by
      simp only [LipschitzWith.coe_idAddHomeomorph]; exact contDiff_fst.add hh,
    fun p ↦ (hlip p).contDiff_idAddHomeomorph_symm hK1 (hhp p) (by simp),
    (LipschitzWith.continuous_idAddHomeomorph_symm hlip hK1
      (hh.continuous.comp continuous_swap)).comp continuous_swap,
    fun p hp x hx ↦ by simp [hhF p hp x hx], fun p x ↦ by simpa using hhε p x,
    fun p x ↦ hunit _ (by rw [hfd]; exact hhD p x), fun p x y ↦ ?_⟩
  refine hunit _ (norm_hadamardFactor_sub_le ?_ fun z _ ↦ by rw [hfd]; exact hhD p z)
  rw [LipschitzWith.coe_idAddHomeomorph]
  exact ((contDiff_id.add (hhp p)).continuous_fderiv (by simp)).continuousOn

end TauCeti
