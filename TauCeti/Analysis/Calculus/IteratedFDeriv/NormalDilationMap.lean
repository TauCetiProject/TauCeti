/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.Calculus.FDeriv.Normal.Segment
import TauCeti.Analysis.Calculus.IteratedFDeriv.SliceLimit

/-!
# Normal dilations of maps of a product

For a map `g` of `E × N`, where `E × {0}` plays the role of a zero section and `N` of the normal
directions, the conjugate of `g` by the normal dilation `δ_a(z, W) = (z, a W)` is

`(δ_a⁻¹ ∘ g ∘ δ_a)(z, W) = (g₁(z, a W), a⁻¹ g₂(z, a W))`

(`TauCeti.normalDilationMap g a`). When `g` maps the zero section into itself, as `a → 0` it
converges, with its derivatives and uniformly on compact sets, to the **normal linearization** of
`g` along the zero section,

`g_N(z, W) = (g₁(z, 0), ∂_W g₂(z, 0) W)`

(`TauCeti.normalLinearizationMap g`), which is linear on each normal fibre.

## Main definitions

* `TauCeti.normalDilationMap g a`: the conjugate `δ_a⁻¹ ∘ g ∘ δ_a` of a map `g` of `E × N`, written
  so that it is defined for every `a`.
* `TauCeti.normalLinearizationMap g`: the normal linearization of `g` along `E × {0}`.

## Main results

* `TauCeti.normalDilationMap_normalDilationMap`, `TauCeti.normalDilationMap_comp`: the dilations
  form an action of the multiplicative monoid, and conjugation respects composition for `a ≠ 0`.
* `TauCeti.eventually_exists_isOpen_contDiffOn_normalDilationMap`: if `g` is `Cⁿ` on an open set
  `Ω`, then for every compact set `K` over the zero section in `Ω`, once `a` is small the
  dilations are `Cⁿ` on an open set containing `K`.
* `TauCeti.tendstoUniformlyOn_iteratedFDeriv_normalDilationMap_of_isOpen`: if `g` is `C^(i+1)`
  on an open set `Ω` and maps the zero section into itself, the `i`-th derivatives of the
  dilations converge to those of `g_N`, uniformly on compact sets over the zero section in `Ω`.
* `TauCeti.contDiffOn_normalLinearizationMap`: the normal linearization of a `C^(n+1)` map is
  `Cⁿ` over the zero section.
* `TauCeti.exists_eventually_forall_norm_iteratedFDeriv_normalDilationMap_le`: consequently the
  `i`-th derivatives of the dilations are bounded on such compact sets, uniformly in small `a ≠ 0`.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace TauCeti

variable {E N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-! ### Normal dilations and normal linearizations of maps -/

/-- **The normal dilation of a map** `g` of `E × N`: the map
`(z, W) ↦ (g₁(z, a W), a⁻¹ g₂(z, a W))`. For `a ≠ 0` it is the conjugate `δ_a⁻¹ ∘ g ∘ δ_a` of
`g` by the normal dilation `δ_a(z, W) = (z, a W)`. -/
def normalDilationMap (g : E × N → E × N) (a : ℝ) (p : E × N) : E × N :=
  ((g (p.1, a • p.2)).1, a⁻¹ • (g (p.1, a • p.2)).2)

@[simp]
theorem normalDilationMap_apply (g : E × N → E × N) (a : ℝ) (p : E × N) :
    normalDilationMap g a p = ((g (p.1, a • p.2)).1, a⁻¹ • (g (p.1, a • p.2)).2) :=
  (rfl)

@[simp]
theorem normalDilationMap_one (g : E × N → E × N) : normalDilationMap g 1 = g := by
  funext p
  simp

/-- Normal dilations of maps compose: dilating by `a` and then by `b` is dilating by `a b`. -/
@[simp]
theorem normalDilationMap_normalDilationMap (g : E × N → E × N) (a b : ℝ) :
    normalDilationMap (normalDilationMap g a) b = normalDilationMap g (a * b) := by
  funext p
  simp only [normalDilationMap_apply, smul_smul, mul_inv_rev]

/-- For `a ≠ 0` the normal dilation is a conjugation, so it respects composition. -/
theorem normalDilationMap_comp (g h : E × N → E × N) {a : ℝ} (ha : a ≠ 0) :
    normalDilationMap (g ∘ h) a = normalDilationMap g a ∘ normalDilationMap h a := by
  funext p
  simp only [normalDilationMap_apply, Function.comp_apply, smul_inv_smul₀ ha]

@[simp]
theorem normalDilationMap_id {a : ℝ} (ha : a ≠ 0) :
    normalDilationMap (id : E × N → E × N) a = id := by
  funext p
  simp only [normalDilationMap_apply, id_eq, inv_smul_smul₀ ha]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The normal linearization of a map along the zero section**:
`g_N(z, W) = (g₁(z, 0), ∂_W g₂(z, 0) W)`. It is the limit of the normal dilations of `g` when `g`
is `C¹` near the zero section and maps it into itself
(`TauCeti.tendstoUniformlyOn_normalDilationMap_of_isOpen`, which takes `N` complete). -/
def normalLinearizationMap (g : E × N → E × N) (p : E × N) : E × N :=
  ((g (p.1, 0)).1, (fderiv ℝ g (p.1, 0) (0, p.2)).2)

@[simp]
theorem normalLinearizationMap_apply (g : E × N → E × N) (p : E × N) :
    normalLinearizationMap g p = ((g (p.1, 0)).1, (fderiv ℝ g (p.1, 0) (0, p.2)).2) :=
  (rfl)

/-- The normal linearization is invariant under every nonzero normal dilation. -/
@[simp]
theorem normalDilationMap_normalLinearizationMap (g : E × N → E × N) {a : ℝ} (ha : a ≠ 0) :
    normalDilationMap (normalLinearizationMap g) a = normalLinearizationMap g := by
  funext p
  have hp : ((0 : E), a • p.2) = a • ((0 : E), p.2) := by simp
  simp only [normalDilationMap_apply, normalLinearizationMap_apply]
  rw [hp, map_smul, Prod.smul_snd, inv_smul_smul₀ ha]

/-- If `g` fixes `(z, 0)` and its derivative there fixes the normal directions `(0, ξ)`, its normal
linearization fixes every point `(z, W)` of the normal fibre over `z`. -/
theorem normalLinearizationMap_eq_self {g : E × N → E × N} {p : E × N}
    (h₀ : g (p.1, 0) = (p.1, 0)) (h₁ : ∀ ξ, fderiv ℝ g (p.1, 0) (0, ξ) = (0, ξ)) :
    normalLinearizationMap g p = p := by
  simp [h₀, h₁]

/-- **The normal dilations are smooth near a compact set.** If `g` is `Cⁿ` on an open set `Ω`
containing `(z, 0)` for every `(z, W)` in a compact set `K`, then for small `a` the normal dilation
`δ_a⁻¹ ∘ g ∘ δ_a` is `Cⁿ` on an open set containing `K`. -/
theorem eventually_exists_isOpen_contDiffOn_normalDilationMap {g : E × N → E × N}
    {Ω K : Set (E × N)} {n : WithTop ℕ∞} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ n g Ω)
    (hK : IsCompact K) (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω) :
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

/-! ### Convergence of the normal dilations -/

/-- The normal dilation of `g` at `(a, p)`, written with Hadamard's lemma so that it is defined
and smooth in `(a, p)` jointly, including `a = 0`: the quotient `a⁻¹ g₂(z, a W)` is replaced by
the average `∫₀¹ ∂_W g₂(z, t a W) W dt` of the normal derivative. -/
private def hadamardMap (g : E × N → E × N) (q : ℝ × (E × N)) : E × N :=
  ((g (q.2.1, q.1 • q.2.2)).1,
    ∫ t in (0 : ℝ)..1, (fderiv ℝ g (q.2.1, t • q.1 • q.2.2) (0, q.2.2)).2)

/-- On `normalSegmentDomain Ω`, the normal component of the average normal derivative of `g` is the
average normal derivative of the normal component `g₂` of `g`. -/
private theorem integral_fderiv_snd_eq {g : E × N → E × N} {Ω : Set (E × N)} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 1 g Ω) {q : ℝ × (E × N)} (hq : q ∈ normalSegmentDomain Ω) :
    ∫ t in (0 : ℝ)..1, (fderiv ℝ g (q.2.1, t • q.1 • q.2.2) (0, q.2.2)).2 =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ (g x).2) (q.2.1, t • q.1 • q.2.2) (0, q.2.2) := by
  simpa only [ContinuousLinearMap.coe_snd'] using
    integral_clm_fderiv_eq_integral_fderiv_of_mem_normalSegmentDomain
      (ContinuousLinearMap.snd ℝ E N) hΩ (hg.differentiableOn one_ne_zero) hq

/-- The Hadamard form of the normal dilation is `Cⁿ` in `(a, z, W)` where the normal segments lie
in an open set on which `g` is `C^(n+1)`. -/
private theorem contDiffOn_hadamardMap {g : E × N → E × N} {Ω : Set (E × N)} (hΩ : IsOpen Ω)
    {n : ℕ∞} (hg : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) g Ω) :
    ContDiffOn ℝ n (hadamardMap g) (normalSegmentDomain Ω) :=
  (hg.of_le le_self_add).comp_normalSegmentDomain.fst.prodMk
    ((contDiffOn_integral_fderiv_normalSegmentDomain hΩ hg.snd).congr fun _ hq ↦
      integral_fderiv_snd_eq hΩ (hg.of_le le_add_self) hq)

variable [CompleteSpace N]

/-- At `a = 0` the Hadamard form of the normal dilation is the normal linearization. -/
private theorem hadamardMap_zero (g : E × N → E × N) (p : E × N) :
    hadamardMap g (0, p) = normalLinearizationMap g p := by
  simp [hadamardMap]

/-- Away from `a = 0` the Hadamard form is the normal dilation, provided `g` is `C¹` on an open
set containing the segment from `(p.1, 0)` to `(p.1, a • p.2)` and maps `(p.1, 0)` to the zero
section. -/
private theorem hadamardMap_of_ne_zero {g : E × N → E × N} {Ω : Set (E × N)} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 1 g Ω) {a : ℝ} {p : E × N} (hg₀ : (g (p.1, 0)).2 = 0) (ha : a ≠ 0)
    (hq : (a, p) ∈ normalSegmentDomain Ω) :
    hadamardMap g (a, p) = normalDilationMap g a p := by
  have h := inv_smul_sub_eq_integral_fderiv_of_mem_normalSegmentDomain
    (f := fun x ↦ (g x).2) hΩ hg.snd ha hq
  rw [hg₀, sub_zero, ← integral_fderiv_snd_eq hΩ hg hq] at h
  rw [hadamardMap, normalDilationMap_apply, h]

variable {g : E × N → E × N}

/-- **The normal dilations of a map converge to its normal linearization in `Cⁱ`.** Let `g` be
`Cⁿ` on an open set `Ω`, with `i + 1 ≤ n`, and let `g` map the zero section into itself where it
meets `Ω`. Then the `i`-th derivatives of `δ_a⁻¹ ∘ g ∘ δ_a` converge to those of `g_N` uniformly
on every compact set `K` with `(z, 0) ∈ Ω` for `(z, W) ∈ K`, as `a → 0`, `a ≠ 0`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_normalDilationMap_of_isOpen {Ω K : Set (E × N)}
    {n : WithTop ℕ∞} {i : ℕ} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ n g Ω)
    (hg₀ : ∀ z, (z, 0) ∈ Ω → (g (z, 0)).2 = 0) (hi : (i + 1 : WithTop ℕ∞) ≤ n)
    (hK : IsCompact K) (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω) :
    TendstoUniformlyOn (fun a ↦ iteratedFDeriv ℝ i (normalDilationMap g a))
      (iteratedFDeriv ℝ i (normalLinearizationMap g)) (𝓝[≠] 0) K := by
  have hg1 : ContDiffOn ℝ 1 g Ω := hg.of_le (le_trans (by exact_mod_cast Nat.le_add_left 1 i) hi)
  have h := ContDiffOn.tendstoUniformlyOn_iteratedFDeriv_slice
    (contDiffOn_hadamardMap (n := i) hΩ (hg.of_le (by exact_mod_cast hi)))
    (isOpen_normalSegmentDomain hΩ) hK (fun p hp ↦ zero_mem_normalSegmentDomain (hKΩ p hp))
    nhdsWithin_le_nhds (g := normalDilationMap g)
    (eventually_nhdsWithin_of_forall (s := {0}ᶜ) fun a ha y hy ↦ (hadamardMap_of_ne_zero hΩ hg1
      (hg₀ y.1 (mk_zero_mem_of_mem_normalSegmentDomain hy)) ha hy).symm)
  rwa [funext (hadamardMap_zero g)] at h

/-- **The normal dilations of a map converge to its normal linearization.** If `g` is `C¹` on an
open set `Ω` and maps the zero section into itself where it meets `Ω`, then
`δ_a⁻¹ ∘ g ∘ δ_a → g_N` uniformly on every compact set `K` with `(z, 0) ∈ Ω` for `(z, W) ∈ K`, as
`a → 0`, `a ≠ 0`. -/
theorem tendstoUniformlyOn_normalDilationMap_of_isOpen {Ω K : Set (E × N)} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 1 g Ω) (hg₀ : ∀ z, (z, 0) ∈ Ω → (g (z, 0)).2 = 0)
    (hK : IsCompact K) (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω) :
    TendstoUniformlyOn (normalDilationMap g) (normalLinearizationMap g) (𝓝[≠] 0) K := by
  have h := (continuousMultilinearCurryFin0 ℝ (E × N) (E × N)).isometry
    |>.uniformContinuous.comp_tendstoUniformlyOn
      (tendstoUniformlyOn_iteratedFDeriv_normalDilationMap_of_isOpen (i := 0) hΩ hg hg₀
        (by simp) hK hKΩ)
  simp only [Function.comp_def, continuousMultilinearCurryFin0_apply,
    iteratedFDeriv_zero_apply] at h
  exact h

omit [CompleteSpace N] in
/-- **The normal linearization is smooth.** If `g` is `C^(n+1)` on an open set `Ω`, its normal
linearization `g_N` is `Cⁿ` on the open set of points `(z, W)` with `(z, 0) ∈ Ω`. -/
theorem contDiffOn_normalLinearizationMap {Ω : Set (E × N)} {n : WithTop ℕ∞} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ (n + 1) g Ω) :
    ContDiffOn ℝ n (normalLinearizationMap g) {p | (p.1, 0) ∈ Ω} := by
  have hι : ContDiff ℝ n fun p : E × N ↦ (p.1, (0 : N)) := contDiff_fst.prodMk contDiff_const
  have hmaps : MapsTo (fun p : E × N ↦ (p.1, (0 : N))) {p | (p.1, 0) ∈ Ω} Ω := fun _ hp ↦ hp
  exact ((hg.of_le le_self_add).comp hι.contDiffOn hmaps).fst.prodMk
    (((hg.fderiv_of_isOpen hΩ le_rfl).comp hι.contDiffOn hmaps).clm_apply
      (contDiff_const.prodMk contDiff_snd).contDiffOn).snd

/-- **The normal dilations of a map have uniformly bounded derivatives.** Let `g` be `Cⁿ` on an
open set `Ω`, with `i + 1 ≤ n`, and let `g` map the zero section into itself where it meets `Ω`.
For every compact set `K` with `(z, 0) ∈ Ω` for `(z, W) ∈ K`, the `i`-th derivatives of
`δ_a⁻¹ ∘ g ∘ δ_a` are bounded on `K` uniformly in `a` near `0`, `a ≠ 0`. -/
theorem exists_eventually_forall_norm_iteratedFDeriv_normalDilationMap_le {Ω K : Set (E × N)}
    {n : WithTop ℕ∞} {i : ℕ} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ n g Ω)
    (hg₀ : ∀ z, (z, 0) ∈ Ω → (g (z, 0)).2 = 0) (hi : (i + 1 : WithTop ℕ∞) ≤ n)
    (hK : IsCompact K) (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω) :
    ∃ M, ∀ᶠ a in 𝓝[≠] 0, ∀ p ∈ K, ‖iteratedFDeriv ℝ i (normalDilationMap g a) p‖ ≤ M := by
  -- The limit `g_N` is `Cⁱ` on an open set containing `K`, so its `i`-th derivative is bounded on
  -- `K`, and the derivatives of the dilations are eventually within `1` of it.
  have hO : IsOpen {p : E × N | (p.1, 0) ∈ Ω} :=
    hΩ.preimage (continuous_fst.prodMk continuous_const)
  have hcont : ContinuousOn (iteratedFDeriv ℝ i (normalLinearizationMap g)) K :=
    (((contDiffOn_normalLinearizationMap hΩ (hg.of_le hi)).continuousOn_iteratedFDerivWithin
      le_rfl hO.uniqueDiffOn).congr fun _ hp ↦ (iteratedFDerivWithin_of_isOpen i hO hp).symm).mono
        hKΩ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨M + 1, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_iteratedFDeriv_normalDilationMap_of_isOpen hΩ hg hg₀ hi hK hKΩ) 1
    one_pos] with a ha p hp
  calc ‖iteratedFDeriv ℝ i (normalDilationMap g a) p‖
      ≤ ‖iteratedFDeriv ℝ i (normalLinearizationMap g) p‖ +
          dist (iteratedFDeriv ℝ i (normalLinearizationMap g) p)
            (iteratedFDeriv ℝ i (normalDilationMap g a) p) := by
        rw [dist_comm, dist_eq_norm]
        exact norm_le_norm_add_norm_sub' _ _
    _ ≤ M + 1 := add_le_add (hM p hp) (ha p hp).le

end TauCeti
