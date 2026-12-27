/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Representation.Nondegenerate
public import TauCeti.Analysis.CStarAlgebra.Trace.GNS.Basic
import TauCeti.Algebra.Star.Polarization
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.LeftIdeal

/-!
# The GNS data of a lower semicontinuous trace

Let `τ` be a trace on a C⋆-algebra `B` (`TauCeti.IsTrace`) that is lower semicontinuous on the
positive cone `B₊`, with GNS space `H_τ`, class map `Λ_τ : 𝔫_τ → H_τ`, left representation `π_τ`
and right representation `π_τᵒᵖ` (`TauCeti.Analysis.CStarAlgebra.Trace.GNS.Basic`). This file
proves the properties of these data that need lower semicontinuity, through the lower
semicontinuity of `x ↦ τ(x⋆x)` on `B`.

* **`Λ_τ` is closed.** If `xᵢ → x` in norm with `xᵢ ∈ 𝔫_τ` and `Λ_τ(xᵢ) → ξ` in `H_τ`, then
  `x ∈ 𝔫_τ` and `Λ_τ(x) = ξ`: for fixed `j`,
  `τ((x - xⱼ)⋆(x - xⱼ)) ≤ lim_i ‖Λ_τ(xᵢ) - Λ_τ(xⱼ)‖² = ‖ξ - Λ_τ(xⱼ)‖²`, which is finite and tends
  to `0`. Thus `Λ_τ` is a closed operator from `B` to `H_τ` with domain `𝔫_τ`.
* **Approximate units act strongly.** For a contraction `e`, the parallelogram identity gives
  `τ((x - e x)⋆(x - e x)) + τ((x + e x)⋆(x + e x)) ≤ 4 τ(x⋆x)`. Along a filter of contractions
  `e` with `e x → x`, lower semicontinuity gives `τ((x + e x)⋆(x + e x)) → τ((2x)⋆(2x))`, so for
  `x ∈ 𝔫_τ` the first term tends to `0` and `π_τ(e) Λ_τ(x) = Λ_τ(e x) → Λ_τ(x)`; by the trace
  identity, `x e → x` likewise gives `π_τᵒᵖ(eᵒᵖ) Λ_τ(x) = Λ_τ(x e) → Λ_τ(x)`. For a filter
  of elements `e` that is only eventually bounded in norm, `π_τ(e) → 1` strongly on the vectors
  `π_τ(x) Λ_τ(f)` with `f ∈ 𝔫_τ`, which approximate `Λ_τ(x)` by the contraction case; the uniform
  bound on `‖π_τ(e)‖` passes this to `Λ_τ(x)`, and conjugation by `J_τ` gives the right case.
* **Nondegeneracy.** Taking the approximate identity of the left ideal `𝔫_τ` inside `𝔫_τ`
  itself, the products `Λ_τ(x y) = π_τ(x) Λ_τ(y) = π_τᵒᵖ(yᵒᵖ) Λ_τ(x)` with `x, y ∈ 𝔫_τ` are dense
  in `H_τ`: the algebra `Λ_τ(𝔫_τ)` has dense square, as a Hilbert algebra must (Dixmier 1963,
  Définition 3, p. 229). Hence `π_τ` and `π_τᵒᵖ` are nondegenerate.

Closedness fails without lower semicontinuity: for the trace on `c₀` equal to `∑ f(n)` on finitely
supported `f ≥ 0` and to `∞` on the other positive `f`, the truncations of `(1 / n)` converge in
norm and their classes converge in `ℓ² = H_τ`, but `(1 / n) ∉ 𝔫_τ`. Nondegeneracy fails too: on
`C₀((0, 1])`, the limit `τ(f) = lim f(t) / t` along an ultrafilter at `0` is a trace with
`‖Λ_τ(t ↦ √t)‖ = 1`, while `‖π_τ(a) Λ_τ(y)‖² = |a(0)|² τ(|y|²) = 0` for all `a` and `y`.

## Main results

* `TauCeti.IsTrace.exists_toGNS_eq_of_tendsto`, `TauCeti.IsTrace.isClosed_graph_toGNS`: `Λ_τ` is
  closed, in its filter form and as a closed partial linear map `B →ₗ.[ℂ] H_τ` (`LinearPMap`).
* `TauCeti.IsTrace.tendsto_gnsNonUnitalStarAlgHom_apply_toGNS`,
  `TauCeti.IsTrace.tendsto_gnsRightNonUnitalStarAlgHom_apply_toGNS`: `π_τ(e) Λ_τ(x) → Λ_τ(x)` and
  `π_τᵒᵖ(eᵒᵖ) Λ_τ(x) → Λ_τ(x)` along eventually bounded filters that are approximate units for
  `x` on the appropriate side.
* `TauCeti.IsTrace.isNondegenerate_gnsNonUnitalStarAlgHom`,
  `TauCeti.IsTrace.isNondegenerate_gnsRightNonUnitalStarAlgHom`: `π_τ` and `π_τᵒᵖ` are
  nondegenerate.
* `TauCeti.IsTrace.denseRange_gnsNonUnitalStarAlgHom_apply_toGNS`: the vectors
  `π_τ(x) Λ_τ(y) = Λ_τ(x y)` with `x, y ∈ 𝔫_τ` are dense in `H_τ`.

## References

* Jacques Dixmier, *Traces sur les C*-algèbres*, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262. Chapitre I: Définition 3, p. 229; Lemme 5, pp. 230–231.
* Johan Kustermans and Stefaan Vaes, *Weight theory for C*-algebraic quantum groups*,
  arXiv:math/9901063, Proposition 1.7: the GNS map of a lower semicontinuous weight is closed.
-/

public section

open scoped ENNReal NNReal
open Filter Topology MulOpposite

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞}

namespace IsTrace

/-! ### Closedness of the class map -/

/-- For a lower semicontinuous trace, if `xᵢ → x` in norm and `Λ_τ(xᵢ) → ξ`, then for every
`y ∈ 𝔫_τ`, `τ((x - y)⋆(x - y)) ≤ ‖ξ - Λ_τ(y)‖²`. -/
private theorem map_star_sub_mul_sub_le (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → hτ.sqIntegrableSubmodule} {x : B} {ξ : hτ.GNS}
    (hfx : Tendsto (fun i ↦ (f i : B)) l (𝓝 x)) (hfξ : Tendsto (fun i ↦ hτ.toGNS (f i)) l (𝓝 ξ))
    (y : hτ.sqIntegrableSubmodule) :
    τ (star (x - y) * (x - y)) ≤ ENNReal.ofReal (‖ξ - hτ.toGNS y‖ ^ 2) := by
  have hlim : Tendsto (fun i ↦ ENNReal.ofReal (‖hτ.toGNS (f i) - hτ.toGNS y‖ ^ 2)) l
      (𝓝 (ENNReal.ofReal (‖ξ - hτ.toGNS y‖ ^ 2))) :=
    ENNReal.tendsto_ofReal (((hfξ.sub_const _).norm).pow 2)
  refine (lowerSemicontinuous_star_mul_self hlsc).isClosed_epigraph.mem_of_tendsto
    ((hfx.sub_const (y : B)).prodMk_nhds hlim) (.of_forall fun i ↦ ?_)
  rw [Set.mem_ofPred_eq, ← map_sub, ofReal_norm_toGNS_sq, Submodule.coe_sub]

/-- **The class map of a lower semicontinuous trace is closed.** If `xᵢ → x` in norm with
`xᵢ ∈ 𝔫_τ` and `Λ_τ(xᵢ) → ξ` in `H_τ`, then `x ∈ 𝔫_τ` and `Λ_τ(x) = ξ`. -/
theorem exists_toGNS_eq_of_tendsto (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → hτ.sqIntegrableSubmodule} {x : B} {ξ : hτ.GNS}
    (hfx : Tendsto (fun i ↦ (f i : B)) l (𝓝 x)) (hfξ : Tendsto (fun i ↦ hτ.toGNS (f i)) l (𝓝 ξ)) :
    ∃ y : hτ.sqIntegrableSubmodule, (y : B) = x ∧ hτ.toGNS y = ξ := by
  have hle := hτ.map_star_sub_mul_sub_le hlsc hfx hfξ
  obtain ⟨i₀⟩ : Nonempty ι := l.nonempty_of_neBot
  -- `x - x_{i₀} ∈ 𝔫_τ`, so `x ∈ 𝔫_τ`.
  have hx : x ∈ sqIntegrable τ := by
    have h := hτ.add_mem_sqIntegrable
      (mem_sqIntegrable.2 ((hle (f i₀)).trans_lt ENNReal.ofReal_lt_top))
      (hτ.coe_mem_sqIntegrable (f i₀))
    rwa [sub_add_cancel] at h
  lift x to hτ.sqIntegrableSubmodule using hτ.mem_sqIntegrableSubmodule.2 hx with X
  refine ⟨X, rfl, tendsto_nhds_unique ?_ hfξ⟩
  -- `‖Λ_τ(xᵢ) - Λ_τ(x)‖ ≤ ‖Λ_τ(xᵢ) - ξ‖ → 0`.
  rw [tendsto_iff_norm_sub_tendsto_zero] at hfξ ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hfξ
  have h := hle (f i)
  rw [← Submodule.coe_sub, ← hτ.ofReal_norm_toGNS_sq (X - f i), map_sub,
    ENNReal.ofReal_le_ofReal_iff (by positivity),
    pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero] at h
  rwa [norm_sub_rev, norm_sub_rev _ ξ]

/-- **The graph of the class map of a lower semicontinuous trace is closed** in `B × H_τ`:
`Λ_τ` is a closed operator from `B` to `H_τ` with domain `𝔫_τ`. -/
theorem isClosed_graph_toGNS (hτ : IsTrace τ) (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) :
    (⟨hτ.sqIntegrableSubmodule, hτ.toGNS⟩ : B →ₗ.[ℂ] hτ.GNS).IsClosed := by
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  obtain ⟨s, hs, hsp⟩ := mem_closure_iff_seq_limit.1 hp
  choose f hf₁ hf₂ using fun n ↦ LinearPMap.mem_graph_iff _ |>.1 (hs n)
  exact (LinearPMap.mem_graph_iff _).2 <| hτ.exists_toGNS_eq_of_tendsto hlsc
    ((Tendsto.fst_nhds hsp).congr fun n ↦ (hf₁ n).symm)
    ((Tendsto.snd_nhds hsp).congr fun n ↦ (hf₂ n).symm)

/-! ### Approximate units -/

/-- A class `Λ_τ(xᵢ)` converges to `Λ_τ(x)` when `τ((x - xᵢ)⋆(x - xᵢ)) → 0`. -/
private theorem tendsto_toGNS_of_tendsto_map (hτ : IsTrace τ) {α : Type*} {l : Filter α}
    {f : α → hτ.sqIntegrableSubmodule} {x : hτ.sqIntegrableSubmodule}
    (h : Tendsto (fun a ↦ τ (star ((x : B) - f a) * ((x : B) - f a))) l (𝓝 0)) :
    Tendsto (fun a ↦ hτ.toGNS (f a)) l (𝓝 (hτ.toGNS x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h' := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).sqrt
  rw [ENNReal.toReal_zero, Real.sqrt_zero] at h'
  refine h'.congr fun a ↦ ?_
  rw [norm_sub_rev, ← map_sub, ← Real.sqrt_sq (norm_nonneg (hτ.toGNS (x - f a))), norm_toGNS_sq,
    Submodule.coe_sub, Function.comp_apply]

/-- For a contraction `e`, `τ((x - e x)⋆(x - e x)) + τ((x + e x)⋆(x + e x)) ≤ 4 τ(x⋆x)`, by the
parallelogram identity `(x - e x)⋆(x - e x) + (x + e x)⋆(x + e x) = 2 (x⋆x + x⋆e⋆e x)` and
`x⋆e⋆e x ≤ ‖e‖² x⋆x`. -/
private theorem map_star_sub_mul_add_map_le (hτ : IsTrace τ) {e : B} (he : ‖e‖ ≤ 1) (x : B) :
    τ (star (x - e * x) * (x - e * x)) + τ (star (x + e * x) * (x + e * x)) ≤
      4 * τ (star x * x) := by
  have hee : τ (star (e * x) * (e * x)) ≤ τ (star x * x) := by
    refine (hτ.map_star_mul_mul_le e x).trans (mul_le_of_le_one_left' ?_)
    rw [ENNReal.coe_le_one_iff, ← NNReal.coe_le_one, coe_nnNorm, CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg e]
  rw [add_comm, hτ.map_star_add_mul_add_add_map_star_sub_mul_sub]
  calc _ ≤ 2 * (τ (star x * x) + τ (star x * x)) := by gcongr
    _ = 4 * τ (star x * x) := by ring

/-- For a lower semicontinuous trace and contractions `eₐ` with `eₐ x → x`,
`τ((x - eₐ x)⋆(x - eₐ x)) → 0` for `x ∈ 𝔫_τ`. -/
private theorem tendsto_map_star_sub_mul_mul_sub (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) {α : Type*} {l : Filter α} {e : α → B}
    (he : ∀ᶠ a in l, ‖e a‖ ≤ 1) {x : B} (hx : x ∈ sqIntegrable τ)
    (hex : Tendsto (fun a ↦ e a * x) l (𝓝 x)) :
    Tendsto (fun a ↦ τ (star (x - e a * x) * (x - e a * x))) l (𝓝 0) := by
  have hfin : 4 * τ (star x * x) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (mem_sqIntegrable.1 hx).ne
  have hle : ∀ᶠ a in l, τ (star (x + e a * x) * (x + e a * x)) ≤ 4 * τ (star x * x) :=
    he.mono fun a ha ↦ le_add_self.trans (hτ.map_star_sub_mul_add_map_le ha x)
  -- `τ((x + eₐ x)⋆(x + eₐ x)) → τ((2x)⋆(2x)) = 4 τ(x⋆x)`: from below by lower semicontinuity,
  -- from above by `hle`.
  have h4 : τ (star (x + x) * (x + x)) = 4 * τ (star x * x) := by
    have h := hτ.map_star_add_mul_add_add_map_star_sub_mul_sub x x
    rw [sub_self, mul_zero, hτ.map_zero, add_zero] at h
    rw [h]
    ring
  have hP : Tendsto (fun a ↦ τ (star (x + e a * x) * (x + e a * x))) l
      (𝓝 (4 * τ (star x * x))) :=
    tendsto_order.2 ⟨fun c hc ↦ (tendsto_const_nhds.add hex).eventually
      (lowerSemicontinuous_star_mul_self hlsc (x + x) c (h4.trans_gt hc)),
      fun c hc ↦ hle.mono fun a ha ↦ ha.trans_lt hc⟩
  have hsub := ENNReal.Tendsto.sub tendsto_const_nhds hP (Or.inl hfin)
  rw [tsub_self] at hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsub
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [he, hle] with a ha hle
  exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hfin hle)
    (hτ.map_star_sub_mul_add_map_le ha x)

/-- For a lower semicontinuous trace and a filter of contractions `e` with `x e → x`,
`π_τᵒᵖ(eᵒᵖ) Λ_τ(x) = Λ_τ(x e) → Λ_τ(x)`. -/
private theorem tendsto_gnsRightNonUnitalStarAlgHom_apply_toGNS_of_norm_le_one (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) {l : Filter B} (he : ∀ᶠ e in l, ‖e‖ ≤ 1)
    (x : hτ.sqIntegrableSubmodule) (hex : Tendsto ((x : B) * ·) l (𝓝 x)) :
    Tendsto (fun e ↦ hτ.gnsRightNonUnitalStarAlgHom (op e) (hτ.toGNS x)) l
      (𝓝 (hτ.toGNS x)) := by
  simp only [gnsRightNonUnitalStarAlgHom_apply_toGNS, unop_op]
  refine hτ.tendsto_toGNS_of_tendsto_map ?_
  -- By the trace identity, `τ((x - x e)⋆(x - x e)) = τ((x⋆ - e⋆x⋆)⋆(x⋆ - e⋆x⋆))`.
  have hex' : Tendsto (fun e ↦ star e * star (x : B)) l (𝓝 (star (x : B))) := by
    simpa only [star_mul] using hex.star
  refine (hτ.tendsto_map_star_sub_mul_mul_sub hlsc (he.mono fun e he ↦ by rwa [norm_star])
    (hτ.star_mem_sqIntegrable (hτ.coe_mem_sqIntegrable x)) hex').congr fun e ↦ ?_
  rw [hτ.map_star_mul_self]
  simp only [star_sub, star_mul, star_star]

/-- For a lower semicontinuous trace, `Λ_τ(x)` is a limit of vectors
`π_τ(x) Λ_τ(f) = Λ_τ(x f)` with `f ∈ 𝔫_τ`: take `f` along the approximate identity of the left
ideal `𝔫_τ` lying inside `𝔫_τ`. -/
private theorem toGNS_mem_closure_range (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) (x : hτ.sqIntegrableSubmodule) :
    hτ.toGNS x ∈ closure (Set.range fun f ↦ hτ.gnsNonUnitalStarAlgHom x (hτ.toGNS f)) := by
  obtain ⟨l, hl, hmem, -, hnorm, hright, -⟩ :=
    hτ.sqIntegrableSubmodule.exists_rightApproximateUnit fun a x hx ↦
      hτ.mem_sqIntegrableSubmodule.2
        (hτ.mul_mem_sqIntegrable_left a (hτ.mem_sqIntegrableSubmodule.1 hx))
  refine mem_closure_of_tendsto (hτ.tendsto_gnsRightNonUnitalStarAlgHom_apply_toGNS_of_norm_le_one
    hlsc hnorm x (hright x x.property)) ?_
  filter_upwards [hmem] with e he
  exact ⟨⟨e, he⟩, by simp⟩

/-- Operators `T a`, eventually bounded in norm, that converge strongly to the identity on a set
of vectors whose closure contains `v` converge strongly to the identity at `v`. -/
private theorem tendsto_apply_self_of_mem_closure {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {α : Type*} {l : Filter α} {T : α → E →L[ℂ] E} {C : ℝ}
    (hT : ∀ᶠ a in l, ‖T a‖ ≤ C) {v : E}
    (hv : v ∈ closure {w | Tendsto (fun a ↦ T a w) l (𝓝 w)}) :
    Tendsto (fun a ↦ T a v) l (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hD : 0 < ε / (max C 0 + 2) := div_pos hε (by positivity)
  obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.1 hv _ hD
  filter_upwards [hT, Metric.tendsto_nhds.1 hw _ hD] with a ha hwa
  -- `dist (T a v) v ≤ ‖T a‖ dist v w + dist (T a w) w + dist w v`.
  have h1 : dist (T a v) (T a w) ≤ max C 0 * (ε / (max C 0 + 2)) := by
    rw [dist_eq_norm, ← map_sub]
    exact ((T a).le_of_opNorm_le (ha.trans (le_max_left C 0)) _).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hvw.le) (le_max_right C 0))
  have h2 : max C 0 * (ε / (max C 0 + 2)) + ε / (max C 0 + 2) + ε / (max C 0 + 2) = ε := by
    field_simp
    ring
  linarith [dist_triangle4 (T a v) (T a w) w v, dist_comm v w]

/-- For a lower semicontinuous trace and a filter of elements `e` that is eventually bounded
in norm, with `e x → x`, `π_τ(e) Λ_τ(x) = Λ_τ(e x) → Λ_τ(x)`. -/
theorem tendsto_gnsNonUnitalStarAlgHom_apply_toGNS (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) {l : Filter B} {C : ℝ}
    (he : ∀ᶠ e in l, ‖e‖ ≤ C) (x : hτ.sqIntegrableSubmodule)
    (hex : Tendsto (· * (x : B)) l (𝓝 x)) :
    Tendsto (fun e ↦ hτ.gnsNonUnitalStarAlgHom e (hτ.toGNS x)) l (𝓝 (hτ.toGNS x)) := by
  refine tendsto_apply_self_of_mem_closure
    (he.mono fun e he ↦ (NonUnitalStarAlgHom.norm_apply_le _ e).trans he)
    (closure_mono ?_ (hτ.toGNS_mem_closure_range hlsc x))
  -- `π_τ(e) π_τ(x) Λ_τ(f) = π_τ(e x) Λ_τ(f) → π_τ(x) Λ_τ(f)`.
  rintro _ ⟨f, rfl⟩
  have hc : Continuous fun a : B ↦ hτ.gnsNonUnitalStarAlgHom a (hτ.toGNS f) :=
    (AddMonoidHomClass.continuous_of_bound hτ.gnsNonUnitalStarAlgHom 1 fun a ↦ by
      simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le _ a).clm_apply
      continuous_const
  simpa only [Set.mem_ofPred_eq, Function.comp_def, map_mul, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply] using hc.continuousAt.tendsto.comp hex

/-- For a lower semicontinuous trace and a filter of elements `e` that is eventually bounded
in norm, with `x e → x`, `π_τᵒᵖ(eᵒᵖ) Λ_τ(x) = Λ_τ(x e) → Λ_τ(x)`. -/
theorem tendsto_gnsRightNonUnitalStarAlgHom_apply_toGNS (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) {l : Filter B} {C : ℝ}
    (he : ∀ᶠ e in l, ‖e‖ ≤ C) (x : hτ.sqIntegrableSubmodule)
    (hex : Tendsto ((x : B) * ·) l (𝓝 x)) :
    Tendsto (fun e ↦ hτ.gnsRightNonUnitalStarAlgHom (op e) (hτ.toGNS x)) l
      (𝓝 (hτ.toGNS x)) := by
  -- Conjugate by `J_τ`: `π_τᵒᵖ(eᵒᵖ) = J_τ π_τ(e⋆) J_τ` and `J_τ Λ_τ(x) = Λ_τ(x⋆)`.
  set y : hτ.sqIntegrableSubmodule := ⟨star (x : B), hτ.mem_sqIntegrableSubmodule.2
    (hτ.star_mem_sqIntegrable (hτ.coe_mem_sqIntegrable x))⟩ with hy
  have hJ : hτ.gnsConj (hτ.toGNS y) = hτ.toGNS x := by
    rw [gnsConj_apply_toGNS]
    simp [hy]
  have hl : Tendsto (· * (y : B)) (l.map star) (𝓝 y) := by
    simpa [Function.comp_def, hy, star_mul] using hex.star
  have h := (hτ.gnsConj.continuous.tendsto _).comp ((hτ.tendsto_gnsNonUnitalStarAlgHom_apply_toGNS
    hlsc (eventually_map.2 (he.mono fun e he ↦ by rwa [norm_star])) y hl).comp tendsto_map)
  have hJ' : hτ.gnsConj (hτ.toGNS x) = hτ.toGNS y := by
    rw [← hJ, gnsConj_gnsConj]
  rw [hJ] at h
  refine h.congr fun e ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, ← hJ', gnsConj_gnsNonUnitalStarAlgHom_gnsConj,
    star_star]

/-! ### Nondegeneracy -/

/-- For a lower semicontinuous trace, the products `π_τ(x) Λ_τ(y) = Λ_τ(x y)` with
`x, y ∈ 𝔫_τ` are dense in `H_τ`. -/
theorem denseRange_gnsNonUnitalStarAlgHom_apply_toGNS (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) :
    DenseRange fun p : hτ.sqIntegrableSubmodule × hτ.sqIntegrableSubmodule ↦
      hτ.gnsNonUnitalStarAlgHom p.1 (hτ.toGNS p.2) := by
  refine Dense.of_closure (hτ.denseRange_toGNS.mono (Set.range_subset_iff.2 fun x ↦ ?_))
  refine closure_mono ?_ (hτ.toGNS_mem_closure_range hlsc x)
  rintro _ ⟨f, rfl⟩
  exact ⟨(x, f), rfl⟩

/-- The left representation `π_τ` of a lower semicontinuous trace is nondegenerate. -/
theorem isNondegenerate_gnsNonUnitalStarAlgHom (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) : hτ.gnsNonUnitalStarAlgHom.IsNondegenerate := by
  rw [NonUnitalStarAlgHom.isNondegenerate_iff_dense]
  refine (hτ.denseRange_gnsNonUnitalStarAlgHom_apply_toGNS hlsc).mono ?_
  rintro _ ⟨p, rfl⟩
  exact Submodule.subset_span (Set.mem_iUnion.2 ⟨p.1, Set.mem_range_self _⟩)

/-- The right representation `π_τᵒᵖ` of a lower semicontinuous trace is nondegenerate. -/
theorem isNondegenerate_gnsRightNonUnitalStarAlgHom (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) :
    hτ.gnsRightNonUnitalStarAlgHom.IsNondegenerate := by
  rw [NonUnitalStarAlgHom.isNondegenerate_iff_dense]
  -- `π_τ(x) Λ_τ(y) = Λ_τ(x y) = π_τᵒᵖ(yᵒᵖ) Λ_τ(x)`.
  refine (hτ.denseRange_gnsNonUnitalStarAlgHom_apply_toGNS hlsc).mono ?_
  rintro _ ⟨p, rfl⟩
  exact Submodule.subset_span (Set.mem_iUnion.2 ⟨op (p.2 : B), hτ.toGNS p.1, by simp⟩)

end IsTrace

end TauCeti
