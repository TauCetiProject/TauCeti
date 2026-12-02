/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Flat.LipschitzPushforward
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.TubeChange

/-!
# Changing the tube around a curve: transport of currents and supports

Near an embedded curve, Taubes reads the curvature of a Seiberg–Witten field as a current in
dilated normal coordinates `(z, W) ∈ E × N` of a tube: if `F` is the tubular map, the current is
pulled back along `Φ_a(z, W) = F(z, a W)`. A second tube `F'` with the same zero section gives the
coordinate change `g = F'⁻¹ ∘ F`, and in the dilated coordinates the change is the normal dilation
`g_a = δ_a⁻¹ ∘ g ∘ δ_a` of `g` (`TauCeti.normalDilationMap g a`). So a current `T` read in the
dilated coordinates of the first tube is the current `(g_a)_# T` in those of the second.

When the two tubes are **first-jet identical** along the curve, `g(z, 0) = (z, 0)` and
`dg(z, 0) = id`, the maps `g_a` converge to the identity in `C¹` on compact sets as `a → 0`
(`TauCeti.tendstoUniformlyOn_iteratedFDeriv_normalDilationMap_of_isOpen_of_firstJet_eq_id`). This
file shows that the currents and their supports are then transported with an error that vanishes
as `a → 0`, uniformly over normal currents supported in a fixed compact set `K`:

* for every `ε > 0`, once `a ≠ 0` is small enough, every normal `(k + 1)`-current `T` supported in
  `K` satisfies, for every test form `ω`,
  `|(g_a)_# T (ω) - T (ω)| ≤ ε (2 ^ (k + 1) M(T) sup ‖dω‖ + 2 ^ k M(∂T) sup ‖ω‖)`
  (`TauCeti.eventually_norm_lipschitzPushforward_normalDilationMap_sub_le`, with the degree-zero
  version `TauCeti.eventually_norm_lipschitzPushforward_normalDilationMap_sub_le_finZero`);
* hence, along currents `T i` supported in `K` with bounded masses and boundary masses and
  parameters `a i → 0`, the differences `(g_(a i))_# (T i) - T i` tend to zero weakly
  (`TauCeti.tendsto_lipschitzPushforward_normalDilationMap_sub`), and the currents read in the two
  tubes have the same weak limits
  (`TauCeti.tendsto_lipschitzPushforward_normalDilationMap_iff`);
* for every `δ > 0`, once `a ≠ 0` is small enough, the support of `(g_a)_# T` lies within distance
  `δ` of the support of `T`, for every normal current `T` supported in `K`
  (`TauCeti.eventually_dsupport_lipschitzPushforward_normalDilationMap_subset_thickening`).

Here `T (ω)` is read as the pushforward `id_# T` along the identity, a current on the same open
set `Ω'` of `E × N` as `(g_a)_# T`. Statements proved for the currents of one fixed tube, such as
those of the foliation by pseudoholomorphic normal discs, therefore hold in the limit for every
tube with the same first jet.

The estimates are the homotopy estimate for pushforwards of normal currents
(`Distribution.norm_lipschitzPushforward_sub_le`), applied to `g_a` and the identity: on `K` the
distance `‖g_a - id‖` tends to zero, and the derivative of `g_a` is eventually bounded by `2`.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.9 (the homotopy formula and its estimate).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *GR = SW: counting curves and connections*,
  J. Differential Geom. 52 (1999), 453–609.
-/

public section

noncomputable section

open Distribution Filter Metric Set Topology TopologicalSpace TestFunction
open scoped Distributions NNReal BoundedContinuousFunction

namespace TauCeti

variable {E N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω₀ Ω' : Opens (E × N)} {k : ℕ} {g : E × N → E × N} {Ω K : Set (E × N)}

/-! ### The normal dilations near a compact set -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ N] in
/-- If `g` is `Cⁿ` on an open set `Ω` containing `(z, 0)` for every `(z, W)` in a compact set `K`,
then for small `a` the normal dilation `g_a` is `Cⁿ` on an open set containing `K`. -/
private theorem eventually_exists_isOpen_contDiffOn_normalDilationMap {n : WithTop ℕ∞}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ n g Ω) (hK : IsCompact K)
    (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∃ U, IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ n (normalDilationMap g a) U := by
  have hc : Continuous fun q : ℝ × (E × N) ↦ (q.2.1, q.1 • q.2.2) := by fun_prop
  -- For small `a` the dilated points `(z, a W)` of `K` stay in `Ω`.
  have hev := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun a p ↦ (p.1, a • p.2) ∈ Ω) fun p hp ↦
      hc.continuousAt.preimage_mem_nhds (hΩ.mem_nhds (by simpa using hKΩ p hp))
  filter_upwards [hev] with a ha
  have hlin : ContDiff ℝ n fun p : E × N ↦ (p.1, a • p.2) := by fun_prop
  have hcomp : ContDiffOn ℝ n (fun p : E × N ↦ g (p.1, a • p.2))
      ((fun p : E × N ↦ (p.1, a • p.2)) ⁻¹' Ω) :=
    hg.comp hlin.contDiffOn fun _ hp ↦ hp
  exact ⟨_, hΩ.preimage (by fun_prop), ha, (hcomp.fst.prodMk (hcomp.snd.const_smul a⁻¹)).congr
    fun p _ ↦ normalDilationMap_apply g a p⟩

variable (hΩ : IsOpen Ω) (hg₀ : ∀ z, (z, 0) ∈ Ω → g (z, 0) = (z, 0))
  (hg₁ : ∀ z, (z, 0) ∈ Ω → ∀ ξ, fderiv ℝ g (z, 0) (0, ξ) = (0, ξ)) (hK : IsCompact K)
  (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω)
include hΩ hg₀ hg₁ hK hKΩ

omit [FiniteDimensional ℝ E] in
/-- For a first-jet identical change of tube `g`, the normal dilations `g_a` are eventually
uniformly `ε`-close to the identity on `K`. -/
private theorem eventually_forall_dist_normalDilationMap_lt (hg : ContDiffOn ℝ 1 g Ω) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∀ p ∈ K, dist (normalDilationMap g a p) p < ε := by
  have h := (tendstoUniformlyOn_normalDilationMap_of_isOpen hΩ hg
    (fun z hz ↦ by simp [hg₀ z hz]) hK hKΩ).congr_right
      (g := id) fun p hp ↦ normalLinearizationMap_eq_self (hg₀ p.1 (hKΩ p hp)) (hg₁ p.1 (hKΩ p hp))
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with a ha p hp
  rw [dist_comm]
  exact ha p hp

omit [FiniteDimensional ℝ E] in
/-- For a first-jet identical change of tube `g` of class `C²`, the derivatives of the normal
dilations `g_a` are eventually bounded by `2` on `K`. -/
private theorem eventually_forall_norm_fderiv_normalDilationMap_le
    (hg : ContDiffOn ℝ 2 g Ω) :
    ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∀ p ∈ K, ‖fderiv ℝ (normalDilationMap g a) p‖ ≤ 2 := by
  have h := tendstoUniformlyOn_iteratedFDeriv_normalDilationMap_of_isOpen_of_firstJet_eq_id
    (i := 1) hΩ hg hg₀ hg₁ (by norm_num) hK hKΩ
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h 1 one_pos] with a ha p hp
  -- The first derivative of the identity has norm at most one.
  have hid : ‖iteratedFDeriv ℝ 1 (id : E × N → E × N) p‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_one, fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  have hd := ha p hp
  rw [dist_eq_norm] at hd
  rw [← norm_iteratedFDeriv_one]
  linarith [norm_le_norm_add_norm_sub (iteratedFDeriv ℝ 1 (id : E × N → E × N) p)
    (iteratedFDeriv ℝ 1 (normalDilationMap g a) p)]

/-! ### Transport of currents -/

/-- **Transport of currents under a first-jet identical change of tube.** Let `g` be smooth on an
open set `Ω`, with `g(z, 0) = (z, 0)` and `dg(z, 0) (0, ξ) = (0, ξ)` whenever `(z, 0) ∈ Ω`, and let
`K` be a compact set with `(z, 0) ∈ Ω` for `(z, W) ∈ K`. For every `ε > 0`, once `a ≠ 0` is small
enough, every normal `(k + 1)`-current `T` with support in `K` is moved by the normal dilation
`g_a` by at most `ε` times its masses:

`|(g_a)_# T (ω) - T (ω)| ≤ ε (2 ^ (k + 1) M(T) sup ‖dω‖ + 2 ^ k M(∂T) sup ‖ω‖)`,

where `T (ω)` is read as the pushforward along the identity. -/
theorem eventually_norm_lipschitzPushforward_normalDilationMap_sub_le
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g Ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∀ T : 𝓓(Ω₀, (E × N) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ, IsNormal T →
      dsupport T ⊆ Ω₀ → dsupport T ⊆ K → ∀ ω : 𝓓(Ω', (E × N) [⋀^Fin (k + 1)]→L[ℝ] F),
        ‖lipschitzPushforward T (normalDilationMap g a) ω - lipschitzPushforward T id ω‖ ≤
          ε * (2 ^ (k + 1) * (mass T).toReal *
              ‖(extDerivCLM ω : E × N →ᵇ (E × N) [⋀^Fin (k + 1 + 1)]→L[ℝ] F)‖ +
            2 ^ k * (mass (T ∘L extDerivCLM)).toReal *
              ‖(ω : E × N →ᵇ (E × N) [⋀^Fin (k + 1)]→L[ℝ] F)‖) := by
  lift ε to ℝ≥0 using hε.le
  filter_upwards [nhdsWithin_le_nhds
      (eventually_exists_isOpen_contDiffOn_normalDilationMap hΩ hg hK hKΩ),
    eventually_forall_dist_normalDilationMap_lt hΩ hg₀ hg₁ hK hKΩ (hg.of_le (by simp)) hε,
    eventually_forall_norm_fderiv_normalDilationMap_le hΩ hg₀ hg₁ hK hKΩ (hg.of_le (by simp))]
    with a ⟨U, hUo, hKU, hU⟩ hdist hderiv T hT hTΩ₀ hTK ω
  have h := norm_lipschitzPushforward_sub_le (Ω' := Ω') hT
    (hK.of_isClosed_subset isClosed_dsupport hTK) hTΩ₀ (hUo.mem_nhdsSet.2 (hTK.trans hKU))
    contDiffOn_id hU (ε := ε) (L := 2)
    (fun x hx ↦ by simpa [dist_eq_norm] using (hdist x (hTK hx)).le)
    (fun x _ ↦ by simpa using ContinuousLinearMap.norm_id_le.trans one_le_two)
    (fun x hx ↦ by simpa using hderiv x (hTK hx)) ω
  simpa using h

/-- **Transport of currents of degree zero under a first-jet identical change of tube.** Under the
hypotheses of `TauCeti.eventually_norm_lipschitzPushforward_normalDilationMap_sub_le`, for every
`ε > 0`, once `a ≠ 0` is small enough, every current `T` of finite mass and degree zero with
support in `K` satisfies `|(g_a)_# T (ω) - T (ω)| ≤ ε M(T) sup ‖dω‖`. -/
theorem eventually_norm_lipschitzPushforward_normalDilationMap_sub_le_finZero
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g Ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∀ T : 𝓓(Ω₀, (E × N) [⋀^Fin 0]→L[ℝ] F) →L[ℝ] ℝ, IsNormal T →
      dsupport T ⊆ Ω₀ → dsupport T ⊆ K → ∀ ω : 𝓓(Ω', (E × N) [⋀^Fin 0]→L[ℝ] F),
        ‖lipschitzPushforward T (normalDilationMap g a) ω - lipschitzPushforward T id ω‖ ≤
          ε * (mass T).toReal *
            ‖(extDerivCLM ω : E × N →ᵇ (E × N) [⋀^Fin (0 + 1)]→L[ℝ] F)‖ := by
  lift ε to ℝ≥0 using hε.le
  filter_upwards [nhdsWithin_le_nhds
      (eventually_exists_isOpen_contDiffOn_normalDilationMap hΩ hg hK hKΩ),
    eventually_forall_dist_normalDilationMap_lt hΩ hg₀ hg₁ hK hKΩ (hg.of_le (by simp)) hε]
    with a ⟨U, hUo, hKU, hU⟩ hdist T hT hTΩ₀ hTK ω
  exact norm_lipschitzPushforward_sub_le_finZero (Ω' := Ω') hT
    (hK.of_isClosed_subset isClosed_dsupport hTK) hTΩ₀ (hUo.mem_nhdsSet.2 (hTK.trans hKU))
    contDiffOn_id hU (ε := ε)
    (fun x hx ↦ by simpa [dist_eq_norm] using (hdist x (hTK hx)).le) ω

/-- **Weak transport of currents under a first-jet identical change of tube.** Under the
hypotheses of `TauCeti.eventually_norm_lipschitzPushforward_normalDilationMap_sub_le`, let
`a i → 0` with `a i ≠ 0`, and let `T i` be normal `(k + 1)`-currents with support in `K` whose
masses and boundary masses are bounded by `M`. Then `(g_(a i))_# (T i) - T i` tends to zero on
every test form. -/
theorem tendsto_lipschitzPushforward_normalDilationMap_sub (hg : ContDiffOn ℝ (⊤ : ℕ∞) g Ω)
    {ι : Type*} {l : Filter ι} {a : ι → ℝ} (ha : Tendsto a l (𝓝[≠] 0))
    {T : ι → 𝓓(Ω₀, (E × N) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : ∀ᶠ i in l, IsNormal (T i) ∧ dsupport (T i) ⊆ Ω₀ ∧ dsupport (T i) ⊆ K) {M : ℝ}
    (hM : ∀ᶠ i in l, (mass (T i)).toReal ≤ M ∧ (mass (T i ∘L extDerivCLM)).toReal ≤ M)
    (ω : 𝓓(Ω', (E × N) [⋀^Fin (k + 1)]→L[ℝ] F)) :
    Tendsto (fun i ↦ lipschitzPushforward (T i) (normalDilationMap g (a i)) ω -
      lipschitzPushforward (T i) id ω) l (𝓝 0) := by
  set C : ℝ := 2 ^ (k + 1) * M * ‖(extDerivCLM ω : E × N →ᵇ (E × N) [⋀^Fin (k + 1 + 1)]→L[ℝ] F)‖ +
    2 ^ k * M * ‖(ω : E × N →ᵇ (E × N) [⋀^Fin (k + 1)]→L[ℝ] F)‖ with hCdef
  refine Metric.tendsto_nhds.2 fun e he ↦ ?_
  have hC : 0 < |C| + 1 := by positivity
  filter_upwards [ha.eventually (eventually_norm_lipschitzPushforward_normalDilationMap_sub_le
      hΩ hg₀ hg₁ hK hKΩ hg (Ω₀ := Ω₀) (Ω' := Ω') (F := F)
      (div_pos he (mul_pos two_pos hC))), hT, hM]
    with i hi ⟨hTn, hTΩ₀, hTK⟩ ⟨hMT, hMb⟩
  rw [dist_zero_right]
  refine (hi (T i) hTn hTΩ₀ hTK ω).trans_lt ?_
  -- The bound is at most `e / (2 (|C| + 1))` times `C ≤ |C| + 1`.
  have hle : 2 ^ (k + 1) * (mass (T i)).toReal *
        ‖(extDerivCLM ω : E × N →ᵇ (E × N) [⋀^Fin (k + 1 + 1)]→L[ℝ] F)‖ +
      2 ^ k * (mass (T i ∘L extDerivCLM)).toReal *
        ‖(ω : E × N →ᵇ (E × N) [⋀^Fin (k + 1)]→L[ℝ] F)‖ ≤ |C| + 1 := by
    refine le_trans ?_ ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    rw [hCdef]
    gcongr
  calc e / (2 * (|C| + 1)) * _ ≤ e / (2 * (|C| + 1)) * (|C| + 1) := by gcongr
    _ = e / 2 := by field_simp
    _ < e := half_lt_self he

/-- **Weak transport of currents of degree zero under a first-jet identical change of tube.**
Under the hypotheses of `TauCeti.eventually_norm_lipschitzPushforward_normalDilationMap_sub_le`,
let `a i → 0` with `a i ≠ 0`, and let `T i` be currents of degree zero with support in `K` whose
masses are bounded by `M`. Then `(g_(a i))_# (T i) - T i` tends to zero on every test form. -/
theorem tendsto_lipschitzPushforward_normalDilationMap_sub_finZero
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g Ω) {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    (ha : Tendsto a l (𝓝[≠] 0)) {T : ι → 𝓓(Ω₀, (E × N) [⋀^Fin 0]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : ∀ᶠ i in l, IsNormal (T i) ∧ dsupport (T i) ⊆ Ω₀ ∧ dsupport (T i) ⊆ K) {M : ℝ}
    (hM : ∀ᶠ i in l, (mass (T i)).toReal ≤ M) (ω : 𝓓(Ω', (E × N) [⋀^Fin 0]→L[ℝ] F)) :
    Tendsto (fun i ↦ lipschitzPushforward (T i) (normalDilationMap g (a i)) ω -
      lipschitzPushforward (T i) id ω) l (𝓝 0) := by
  set C : ℝ := M * ‖(extDerivCLM ω : E × N →ᵇ (E × N) [⋀^Fin (0 + 1)]→L[ℝ] F)‖ with hCdef
  refine Metric.tendsto_nhds.2 fun e he ↦ ?_
  have hC : 0 < |C| + 1 := by positivity
  filter_upwards [ha.eventually
      (eventually_norm_lipschitzPushforward_normalDilationMap_sub_le_finZero
      hΩ hg₀ hg₁ hK hKΩ hg (Ω₀ := Ω₀) (Ω' := Ω') (F := F)
      (div_pos he (mul_pos two_pos hC))), hT, hM]
    with i hi ⟨hTn, hTΩ₀, hTK⟩ hMT
  rw [dist_zero_right]
  refine (hi (T i) hTn hTΩ₀ hTK ω).trans_lt ?_
  have hle : (mass (T i)).toReal *
      ‖(extDerivCLM ω : E × N →ᵇ (E × N) [⋀^Fin (0 + 1)]→L[ℝ] F)‖ ≤ |C| + 1 := by
    refine le_trans ?_ ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    rw [hCdef]
    gcongr
  calc e / (2 * (|C| + 1)) * (mass (T i)).toReal *
        ‖(extDerivCLM ω : E × N →ᵇ (E × N) [⋀^Fin (0 + 1)]→L[ℝ] F)‖
      ≤ e / (2 * (|C| + 1)) * (|C| + 1) := by rw [mul_assoc]; gcongr
    _ = e / 2 := by field_simp
    _ < e := half_lt_self he

/-- **The currents read in two first-jet identical tubes have the same weak limits.** Under the
hypotheses of `TauCeti.tendsto_lipschitzPushforward_normalDilationMap_sub`, the values
`(g_(a i))_# (T i) (ω)` converge to `c` if and only if the values `T i (ω)` do. -/
theorem tendsto_lipschitzPushforward_normalDilationMap_iff (hg : ContDiffOn ℝ (⊤ : ℕ∞) g Ω)
    {ι : Type*} {l : Filter ι} {a : ι → ℝ} (ha : Tendsto a l (𝓝[≠] 0))
    {T : ι → 𝓓(Ω₀, (E × N) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : ∀ᶠ i in l, IsNormal (T i) ∧ dsupport (T i) ⊆ Ω₀ ∧ dsupport (T i) ⊆ K) {M : ℝ}
    (hM : ∀ᶠ i in l, (mass (T i)).toReal ≤ M ∧ (mass (T i ∘L extDerivCLM)).toReal ≤ M)
    (ω : 𝓓(Ω', (E × N) [⋀^Fin (k + 1)]→L[ℝ] F)) {c : ℝ} :
    Tendsto (fun i ↦ lipschitzPushforward (T i) (normalDilationMap g (a i)) ω) l (𝓝 c) ↔
      Tendsto (fun i ↦ lipschitzPushforward (T i) id ω) l (𝓝 c) :=
  have hsub := tendsto_lipschitzPushforward_normalDilationMap_sub hΩ hg₀ hg₁ hK hKΩ hg ha hT hM ω
  ⟨fun h ↦ by simpa using h.sub hsub, fun h ↦ by simpa using h.add hsub⟩

/-! ### Transport of supports -/

/-- **Transport of supports under a first-jet identical change of tube.** Let `g` be `C¹` on an
open set `Ω`, with `g(z, 0) = (z, 0)` and `dg(z, 0) (0, ξ) = (0, ξ)` whenever `(z, 0) ∈ Ω`, and let
`K` be a compact set with `(z, 0) ∈ Ω` for `(z, W) ∈ K`. For every `δ > 0`, once `a ≠ 0` is small
enough, the support of the pushforward `(g_a)_# T` of every normal current `T` with support in `K`
lies within distance `δ` of the support of `T`. -/
theorem eventually_dsupport_lipschitzPushforward_normalDilationMap_subset_thickening
    (hg : ContDiffOn ℝ 1 g Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∀ T : 𝓓(Ω₀, (E × N) [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ, IsNormal T →
      dsupport T ⊆ Ω₀ → dsupport T ⊆ K →
        dsupport (lipschitzPushforward T (normalDilationMap g a) :
          𝓓(Ω', (E × N) [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ⊆ thickening δ (dsupport T) := by
  filter_upwards [nhdsWithin_le_nhds
      (eventually_exists_isOpen_contDiffOn_normalDilationMap hΩ hg hK hKΩ),
    eventually_forall_dist_normalDilationMap_lt hΩ hg₀ hg₁ hK hKΩ hg hδ]
    with a ⟨U, hUo, hKU, hU⟩ hdist T hT hTΩ₀ hTK
  refine (dsupport_lipschitzPushforward_subset_of_contDiffOn hT
    (hK.of_isClosed_subset isClosed_dsupport hTK) hTΩ₀ (hUo.mem_nhdsSet.2 (hTK.trans hKU))
    hU).trans ?_
  rintro _ ⟨p, hp, rfl⟩
  exact mem_thickening_iff.2 ⟨p, hp, hdist p (hTK hp)⟩

end TauCeti
