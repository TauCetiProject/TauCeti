/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Almost-everywhere invariance and dominated convergence for projection-valued integrals

Let `P` be a projection-valued measure on `X` acting on a complex Hilbert space `H`, with
diagonal measures `P.diag ξ`. The operator integral `P.integral f = ∫ f dP` of a bounded Borel
symbol `f` satisfies the vector norm identity `ProjValMeasure.norm_sq_integral_apply`,
`‖(∫ f dP) ξ‖ ^ 2 = ∫ ‖f x‖ ^ 2 d(P.diag ξ)(x)`.
It identifies the map `f ↦ (∫ f dP) ξ` as an isometry from the symbols, with the `L²` norm of
`P.diag ξ`, into `H`, and transfers scalar integration theory to the operator integral:

* the integral only sees the symbol `P`-almost everywhere, and in fact two symbols have the
  same integral exactly when they agree `P`-almost everywhere;
* symbols eventually uniformly bounded `P.diag ξ`-almost everywhere and converging
  `P.diag ξ`-almost everywhere along a countably generated filter have integrals converging at `ξ`
  by Lebesgue's dominated convergence theorem.

Strong convergence is the right conclusion here: the indicators of `(0, 1 / (n + 1))` converge
pointwise to `0` on `ℝ`, but the norm of their integral is `1` against any projection-valued
measure that charges every such interval.

## Main declarations

* `ProjValMeasure.integral_eq_integral_iff`: `∫ f dP = ∫ g dP` iff `f = g` `P`-almost everywhere.
* `ProjValMeasure.integral_congr_ae`: symbols equal `P`-almost everywhere have equal integrals.
* `ProjValMeasure.tendsto_integral_apply_filter_of_dominated_convergence`: eventually bounded
  `P.diag ξ`-almost everywhere convergence of symbols along a countably generated filter gives
  convergence of their integrals at `ξ`.
* `ProjValMeasure.exists_proj_eq_zero_of_antitone`: a projection-valued measure that has finite rank
  on a member of an antitone family of measurable sets with empty intersection, indexed by a
  directed preorder with countably generated `atTop`, vanishes on some member.
* `ProjValMeasure.tendsto_proj_apply_of_eventually_mem_iff`, `ProjValMeasure.tendsto_proj_apply`,
  `ProjValMeasure.tendsto_proj_apply_iUnion_of_monotone`, and
  `ProjValMeasure.tendsto_proj_norm_le_apply`: strong convergence on `ξ` of spectral projections
  along families whose membership eventually matches a measurable target set `P.diag ξ`-almost
  everywhere along a countably generated filter, families that eventually contain each point for
  `P.diag ξ`-almost every point along a countably generated filter, monotone families with
  measurable union along a preorder with countably generated `atTop`, and norm sublevel sets.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorem 12.21.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer GTM 265, 2012,
  Section 4.2.
-/

public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace TauCeti
namespace ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The integral of `f` against `P` vanishes exactly when `f` vanishes `P`-almost everywhere. -/
theorem integral_eq_zero_iff (P : ProjValMeasure X H) (f : BoundedBorelFunction X) :
    P.integral f = 0 ↔ ⇑f =ᶠ[P.ae] 0 := by
  simp only [ContinuousLinearMap.ext_iff, zero_apply, integral_apply_eq_zero_iff, EventuallyEq,
    P.eventually_ae_iff]

/-- Two bounded Borel symbols have the same integral against `P` exactly when they agree
`P`-almost everywhere. -/
theorem integral_eq_integral_iff (P : ProjValMeasure X H) (f g : BoundedBorelFunction X) :
    P.integral f = P.integral g ↔ ⇑f =ᶠ[P.ae] g := by
  rw [← sub_eq_zero, ← map_sub, integral_eq_zero_iff, FunLike.coe_sub]
  exact eventuallyEq_iff_sub.symm

/-- Bounded Borel symbols that agree `P`-almost everywhere have the same integral against `P`. -/
theorem integral_congr_ae (P : ProjValMeasure X H) {f g : BoundedBorelFunction X}
    (h : ⇑f =ᶠ[P.ae] g) : P.integral f = P.integral g :=
  (P.integral_eq_integral_iff f g).2 h

/-- **Dominated convergence** for the integral against a projection-valued measure: if bounded
Borel symbols `F n` are eventually bounded by a common constant `P.diag ξ`-almost everywhere along
a countably generated filter `l` and converge to `f` `P.diag ξ`-almost everywhere along `l`, then
their integrals at `ξ` converge to `P.integral f ξ`. -/
theorem tendsto_integral_apply_filter_of_dominated_convergence
    (P : ProjValMeasure X H) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → BoundedBorelFunction X} {f : BoundedBorelFunction X} {M : ℝ} (ξ : H)
    (h_bound : ∀ᶠ n in l, ∀ᵐ x ∂P.diag ξ, ‖F n x‖ ≤ M)
    (h_lim : ∀ᵐ x ∂P.diag ξ, Tendsto (fun n => F n x) l (𝓝 (f x))) :
    Tendsto (fun n => P.integral (F n) ξ) l (𝓝 (P.integral f ξ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  -- `‖(∫ F n dP - ∫ f dP) ξ‖ ^ 2 = ∫ ‖F n - f‖ ^ 2 d(P.diag ξ)`, which tends to `0` by scalar
  -- dominated convergence with the constant bound `(M + ‖f‖) ^ 2`.
  have hsq : Tendsto (fun n => ‖P.integral (F n) ξ - P.integral f ξ‖ ^ 2) l (𝓝 0) := by
    simp_rw [← sub_apply, ← map_sub, norm_sq_integral_apply,
      _root_.sub_apply]
    simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
      (fun _ => (M + ‖f‖) ^ 2)
      (Eventually.of_forall fun n =>
        (((F n).measurable.sub f.measurable).norm.pow_const 2).aestronglyMeasurable)
      (h_bound.mono fun n hn => by
        filter_upwards [hn] with x hx
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add hx (f.norm_coe_le_norm x))) 2)
      (integrable_const _)
      (h_lim.mono fun x hx => by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hx).pow 2)
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- If a family of measurable sets `B i` has membership eventually equivalent to membership in a
measurable set `A` `P.diag ξ`-almost everywhere along a countably generated filter `l`, then the
spectral projections `P.proj (B i) (hB i) ξ` converge to `P.proj A hA ξ` along `l`. -/
theorem tendsto_proj_apply_of_eventually_mem_iff (P : ProjValMeasure X H) {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {B : ι → Set X} (hB : ∀ i, MeasurableSet (B i))
    {A : Set X} (hA : MeasurableSet A) (ξ : H)
    (hlim : ∀ᵐ t ∂P.diag ξ, ∀ᶠ i in l, (t ∈ B i ↔ t ∈ A)) :
    Tendsto (fun i => P.proj (B i) (hB i) ξ) l (𝓝 (P.proj A hA ξ)) := by
  let F : ι → BoundedBorelFunction X := fun i => BoundedBorelFunction.indicator (B i) (hB i) 1
  let G : BoundedBorelFunction X := BoundedBorelFunction.indicator A hA 1
  have hG_lim : ∀ᵐ t ∂P.diag ξ, Tendsto (fun i => F i t) l (𝓝 (G t)) := by
    filter_upwards [hlim] with t ht
    simpa only [F, G, BoundedBorelFunction.coe_indicator, FunLike.coe_one,
      Pi.one_def, tendsto_indicator_const_apply_iff_eventually] using ht
  have hlim' : Tendsto (fun i => P.integral (F i) ξ) l (𝓝 (P.integral G ξ)) :=
    P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1) ξ
      (Eventually.of_forall fun i => Eventually.of_forall fun t => by
        by_cases ht : t ∈ B i <;> simp [F, ht])
      hG_lim
  simpa only [F, G, P.integral_indicator] using hlim'

/-- If a family of measurable sets `B i` eventually contains each point for `P.diag ξ`-almost every
point along a countably generated filter `l`, then the spectral projections `P.proj (B i) (hB i) ξ`
converge to `ξ` along `l`. -/
theorem tendsto_proj_apply (P : ProjValMeasure X H) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {B : ι → Set X} (hB : ∀ i, MeasurableSet (B i)) (ξ : H)
    (hcov : ∀ᵐ t ∂P.diag ξ, ∀ᶠ i in l, t ∈ B i) :
    Tendsto (fun i => P.proj (B i) (hB i) ξ) l (𝓝 ξ) := by
  simpa only [P.proj_univ, ContinuousLinearMap.id_apply] using
    P.tendsto_proj_apply_of_eventually_mem_iff hB MeasurableSet.univ ξ
      (hcov.mono fun t ht => ht.mono fun i hi => iff_true_intro hi)

/-- Strong convergence of compressed operators `P(B i) (T (Q(D i) y)) → P(s) (T (Q(t) y))` along
a countably generated filter whenever membership in `B i` and `D i` eventually agrees almost
everywhere with membership in `s` and `t`. -/
theorem tendsto_proj_comp_apply_of_eventually_mem_iff {Y E F ι : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {l : Filter ι} [l.IsCountablyGenerated]
    (P : ProjValMeasure X E) (Q : ProjValMeasure Y F)
    {B : ι → Set X} (hB : ∀ i, MeasurableSet (B i)) {s : Set X} (hs : MeasurableSet s)
    {D : ι → Set Y} (hD : ∀ i, MeasurableSet (D i)) {t : Set Y} (ht : MeasurableSet t)
    (T : F →L[ℂ] E) (y : F)
    (hBs : ∀ᵐ r ∂P.diag (T (Q.proj t ht y)), ∀ᶠ i in l, (r ∈ B i ↔ r ∈ s))
    (hDt : ∀ᵐ r ∂Q.diag y, ∀ᶠ i in l, (r ∈ D i ↔ r ∈ t)) :
    Tendsto (fun i ↦ P.proj (B i) (hB i) (T (Q.proj (D i) (hD i) y))) l
      (𝓝 ((P.proj s hs ∘L T ∘L Q.proj t ht) y)) :=
  ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
    (.of_forall fun i ↦ (P.isStarProjection_proj _ (hB i)).norm_le)
    (P.tendsto_proj_apply_of_eventually_mem_iff hB hs _ hBs)
    ((T.continuous.tendsto _).comp (Q.tendsto_proj_apply_of_eventually_mem_iff hD ht y hDt))

/-- Along a monotone family of measurable sets indexed by a preorder with countably generated
`atTop` whose union is measurable, the spectral projections converge strongly to the projection of
the union. -/
theorem tendsto_proj_apply_iUnion_of_monotone (P : ProjValMeasure X H) {ι : Type*}
    [Preorder ι] [IsCountablyGenerated (atTop : Filter ι)] {f : ι → Set X}
    (hf : ∀ i, MeasurableSet (f i)) (hU : MeasurableSet (⋃ i, f i)) (hmono : Monotone f)
    (ξ : H) :
    Tendsto (fun i => P.proj (f i) (hf i) ξ) atTop (𝓝 (P.proj (⋃ i, f i) hU ξ)) :=
  P.tendsto_proj_apply_of_eventually_mem_iff hf hU ξ
    (Eventually.of_forall fun t =>
      (tendsto_indicator_const_apply_iff_eventually atTop (1 : ℂ) t).1
        ((hmono.tendsto_indicator f (fun _ => (1 : ℂ)) t).mono_right (pure_le_nhds _)))

/-- For an antitone family of measurable sets with empty intersection, indexed by a directed
preorder with countably generated `atTop` (for example `ℕ`), if the projection of some member has
finite rank, then the projection of some member is zero. -/
theorem exists_proj_eq_zero_of_antitone (P : ProjValMeasure X H) {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] [IsCountablyGenerated (atTop : Filter ι)] {B : ι → Set X}
    (hB : ∀ i, MeasurableSet (B i)) (hanti : Antitone B) (hempty : ⋂ i, B i = ∅) {i₀ : ι}
    (hfin : FiniteDimensional ℂ (P.proj (B i₀) (hB i₀)).range) :
    ∃ i, P.proj (B i) (hB i) = 0 := by
  have : Nonempty (Set.Ici i₀) := ⟨⟨i₀, le_rfl⟩⟩
  let r (i : Set.Ici i₀) : ℕ := Module.finrank ℂ (P.proj (B i) (hB i)).range
  -- Take the smallest rank reached beyond `i₀`.
  let k := Function.argmin r
  have : FiniteDimensional ℂ (P.proj (B k) (hB k)).range :=
    Submodule.finiteDimensional_of_le (P.range_proj_mono (hanti k.property) (hB k) (hB i₀))
  refine ⟨k, (P.proj_eq_zero_iff_range_eq_bot (hB k)).2 ((Submodule.eq_bot_iff _).2 fun x hx ↦ ?_)⟩
  -- Beyond `k` the range no longer changes, so `P (B i) x = x`, while `P (B i) x → 0`.
  have hfix : ∀ i ≥ (k : ι), P.proj (B i) (hB i) x = x := fun i hi ↦ by
    have hrange := Submodule.eq_of_le_of_finrank_le (P.range_proj_mono (hanti hi) (hB i) (hB k))
      (Function.argmin_le r ⟨i, k.property.trans hi⟩)
    obtain ⟨y, rfl⟩ := hrange ▸ hx
    exact P.proj_apply_proj _ _ y
  have : Nonempty ι := ⟨i₀⟩
  have hlim := P.tendsto_proj_apply_of_eventually_mem_iff (l := atTop) hB MeasurableSet.empty x
    (Eventually.of_forall fun t ↦ by
      obtain ⟨i, hi⟩ : ∃ i, t ∉ B i := by simpa using (hempty ▸ Set.notMem_empty t : t ∉ ⋂ i, B i)
      filter_upwards [eventually_ge_atTop i] with j hj using
        iff_of_false (fun h ↦ hi (hanti hj h)) (Set.notMem_empty t))
  rw [P.proj_empty, _root_.zero_apply] at hlim
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' <|
      (eventually_ge_atTop (k : ι)).mono fun i hi ↦ (hfix i hi).symm) hlim

/-- For a measurable function `f`, the spectral projections `P.proj {t | ‖f t‖ ≤ M}` converge
strongly to the identity on `H` as `M → ∞`. -/
theorem tendsto_proj_norm_le_apply {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (P : ProjValMeasure X H) {f : X → E} (hf : Measurable f) (ξ : H) :
    Tendsto (fun M : ℝ => P.proj {t | ‖f t‖ ≤ M}
      (measurableSet_le hf.norm measurable_const) ξ) atTop (𝓝 ξ) :=
  P.tendsto_proj_apply (fun _ => measurableSet_le hf.norm measurable_const) ξ
    (Eventually.of_forall fun t => eventually_ge_atTop ‖f t‖)

end ProjValMeasure
end TauCeti
