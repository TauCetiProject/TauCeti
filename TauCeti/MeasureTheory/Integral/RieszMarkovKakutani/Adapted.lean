/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Topology.ContinuousMap.Lattice
import TauCeti.Topology.UrysohnsLemma

/-!
# Positive functionals on adapted spaces

A subspace `E` of `C(X, ℝ)` is *adapted* (`TauCeti.IsAdapted`) when every element of `E` is a
difference of nonnegative elements of `E`, every point has a nonnegative element of `E` positive
there, and every nonnegative `f ∈ E` is dominated by a nonnegative `g ∈ E`: for every `ε > 0`,
`|f| ≤ ε |g|` off a compact set. The polynomials restricted to a closed subset of `ℝ^d` are the
example that matters: this is how Haviland's theorem on moment functionals reduces to the
representation theorem below.

The **representation theorem on adapted spaces** (Schmüdgen, Theorem 1.8) says that on a locally
compact Hausdorff space `X`, a linear functional `L` on an adapted space `E` is nonnegative on the
nonnegative elements of `E` exactly when some regular measure `μ` makes every `f ∈ E` integrable
with `∫ f dμ = L f`. Unlike in the Riesz–Markov–Kakutani theorem for `C_c(X, ℝ)`, `E` may contain
unbounded functions. As there, `μ` need not be finite.

## Main definitions and results

* `TauCeti.IsAdapted`: adapted subspaces of `C(X, ℝ)`.
* `TauCeti.isAdapted_of_one_mem` shows that when `X` is compact, every subspace of `C(X, ℝ)`
  containing `1` is adapted.
* `TauCeti.isAdapted_top`: on a compact space, `C(X, ℝ)` itself is adapted.
* `TauCeti.isAdapted_toSubmodule_of_tendsto_atTop`: a subalgebra of `C(X, ℝ)` containing a
  function that tends to infinity along the cocompact filter is adapted.
* `TauCeti.IsAdapted.compactSpace`: an adapted space of bounded functions containing `1` lives on
  a compact space, so the bounded continuous functions on `ℝ` are not adapted.
* `TauCeti.IsAdapted.exists_abs_le_of_hasCompactSupport`: every compactly supported continuous
  function is bounded in absolute value by a nonnegative element of an adapted space.
* `TauCeti.nonneg_iff_exists_measure_of_isAdapted`: the representation theorem on adapted spaces.

## Implementation notes

By `TauCeti.IsAdapted.exists_abs_le_of_hasCompactSupport`, the M. Riesz extension theorem
(`riesz_extension`) extends a nonnegative `L` to a nonnegative functional on `E + C_c(X, ℝ)`. Its
restriction to `C_c(X, ℝ)` gives the Riesz–Markov–Kakutani measure `μ`
(`RealRMK.integral_rieszMeasure`). For nonnegative `f ∈ E` and compact `K`, a Urysohn function
`φ` equal to `1` on `K` (`ContinuousMap.exists_compactlySupported_eqOn_nonneg_le`) gives
`∫_K f dμ ≤ ∫ f φ dμ ≤ L f`. If `g` dominates `f` with compact sets `Kₙ` for `ε = 1/(n + 1)`,
then `f` vanishes off `⋃ Kₙ`, so `∫ f dμ ≤ L f` by monotone convergence along the compact sets
`K₀ ∪ ⋯ ∪ Kₙ`. Conversely `f - ε g ≤ f φ` when `φ = 1` on `Kₙ`, which gives
`L f ≤ ∫ f dμ + ε L g` for every `ε > 0`. No σ-compactness of `X` is needed.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Definition 1.5, Lemma 1.6 and Theorem 1.8, pp. 15–17.
-/

public section

open MeasureTheory Set Filter Topology

open scoped CompactlySupported

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- A subspace `E` of `C(X, ℝ)` is **adapted** (Schmüdgen, Definition 1.5) when every element of
`E` is a difference of nonnegative elements of `E`, every point has a nonnegative element of `E`
positive there, and every nonnegative `f ∈ E` is dominated by a nonnegative `g ∈ E`: for every
`ε > 0`, `|f| ≤ ε |g|` off a compact set. -/
structure IsAdapted (E : Submodule ℝ C(X, ℝ)) : Prop where
  /-- Every element of `E` is a difference of nonnegative elements of `E`. -/
  exists_eq_sub : ∀ f ∈ E, ∃ g ∈ E, ∃ h ∈ E, 0 ≤ g ∧ 0 ≤ h ∧ f = g - h
  /-- Every point has a nonnegative element of `E` that is positive there. -/
  exists_pos : ∀ x : X, ∃ f ∈ E, 0 ≤ f ∧ 0 < f x
  /-- Every nonnegative element `f` of `E` is dominated by a nonnegative element `g` of `E`:
  for every `ε > 0`, `|f| ≤ ε |g|` off a compact set. -/
  exists_dominating : ∀ f ∈ E, 0 ≤ f → ∃ g ∈ E, 0 ≤ g ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, |f x| ≤ ε * |g x|

/-- On a compact space, every subspace of continuous real functions containing `1` is adapted. -/
theorem isAdapted_of_one_mem [CompactSpace X] {E : Submodule ℝ C(X, ℝ)} (h1 : 1 ∈ E) :
    IsAdapted E where
  exists_eq_sub f hf := by
    have hc : ContinuousMap.const X ‖f‖ ∈ E := by
      convert E.smul_mem ‖f‖ h1 using 1
      ext
      simp
    refine ⟨_, add_mem hf hc, _, hc, fun x ↦ ?_, fun _ ↦ norm_nonneg f, by simp⟩
    simpa using neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (f.norm_coe_le_norm x))
  exists_pos _ := ⟨1, h1, fun _ ↦ zero_le_one, one_pos⟩
  exists_dominating f hfE hf :=
    ⟨f, hfE, hf, fun _ _ ↦ ⟨univ, isCompact_univ, fun _ hx ↦ (hx (mem_univ _)).elim⟩⟩

/-- On a compact space, the space `C(X, ℝ)` of all continuous functions is adapted. -/
theorem isAdapted_top [CompactSpace X] : IsAdapted (⊤ : Submodule ℝ C(X, ℝ)) :=
  isAdapted_of_one_mem trivial

/-- A subalgebra of `C(X, ℝ)` containing a function that tends to infinity along the cocompact
filter is adapted. -/
theorem isAdapted_toSubmodule_of_tendsto_atTop (A : Subalgebra ℝ C(X, ℝ)) {u : C(X, ℝ)}
    (hu : u ∈ A) (hlim : Tendsto u (cocompact X) atTop) :
    IsAdapted (Subalgebra.toSubmodule A) where
  exists_eq_sub f hf := by
    -- `f = ((f + 1)² - (f - 1)²) / 4`
    refine ⟨(4⁻¹ : ℝ) • ((f + 1) * (f + 1)),
      A.smul_mem (A.mul_mem (A.add_mem hf A.one_mem) (A.add_mem hf A.one_mem)) _,
      (4⁻¹ : ℝ) • ((f - 1) * (f - 1)),
      A.smul_mem (A.mul_mem (A.sub_mem hf A.one_mem) (A.sub_mem hf A.one_mem)) _,
      ContinuousMap.le_def.2 fun x ↦ ?_, ContinuousMap.le_def.2 fun x ↦ ?_, ?_⟩
    · simpa using mul_self_nonneg (f x + 1)
    · simpa using mul_self_nonneg (f x - 1)
    · ext x
      simp only [sub_apply, smul_apply, mul_apply, add_apply, one_apply, smul_eq_mul]
      ring
  exists_pos _ := ⟨1, A.one_mem, fun _ ↦ zero_le_one, one_pos⟩
  exists_dominating f hf hf₀ := by
    -- `f` is dominated by `f u²`
    refine ⟨f * (u * u), A.mul_mem hf (A.mul_mem hu hu), ContinuousMap.le_def.2 fun x ↦
      mul_nonneg (ContinuousMap.le_def.1 hf₀ x) (mul_self_nonneg _), fun ε hε ↦ ?_⟩
    obtain ⟨K, hK, hKu⟩ := mem_cocompact.1 (hlim (Ici_mem_atTop (max 1 ε⁻¹)))
    refine ⟨K, hK, fun x hx ↦ ?_⟩
    have hx' : max 1 ε⁻¹ ≤ u x := hKu hx
    have h1 : 1 ≤ ε * (u x * u x) := by
      have h2 : ε⁻¹ ≤ u x * u x := by nlinarith [le_max_left 1 ε⁻¹, le_max_right 1 ε⁻¹]
      simpa [hε.ne'] using mul_le_mul_of_nonneg_left h2 hε.le
    simp only [mul_apply, abs_mul, abs_mul_abs_self]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (f x))]

namespace IsAdapted

variable {E : Submodule ℝ C(X, ℝ)}

/-- An adapted space of bounded functions containing the constant `1` lives on a compact space.
In particular the bounded continuous functions on `ℝ` do not form an adapted space. -/
theorem compactSpace (hE : IsAdapted E) (h1 : (1 : C(X, ℝ)) ∈ E)
    (hb : ∀ f ∈ E, ∃ C : ℝ, ∀ x, |f x| ≤ C) : CompactSpace X := by
  obtain ⟨g, hg, -, hdom⟩ := hE.exists_dominating 1 h1 fun _ ↦ zero_le_one
  obtain ⟨C, hC⟩ := hb g hg
  obtain ⟨K, hK, hKg⟩ := hdom (|C| + 1)⁻¹ (by positivity)
  refine ⟨hK.of_isClosed_subset isClosed_univ fun x _ ↦ by_contra fun hx ↦ ?_⟩
  have h := hKg x hx
  rw [one_apply, abs_one, inv_mul_eq_div, one_le_div (by positivity)] at h
  linarith [hC x, le_abs_self C]

/-- Every compactly supported continuous function is bounded in absolute value by a nonnegative
element of an adapted space (Schmüdgen, Lemma 1.6). -/
theorem exists_abs_le_of_hasCompactSupport (hE : IsAdapted E) {f : C(X, ℝ)}
    (hf : HasCompactSupport f) : ∃ g ∈ E, 0 ≤ g ∧ ∀ x, |f x| ≤ g x := by
  choose e heE he hepos using hE.exists_pos
  -- Finitely many of the `e x` cover the support of `f` by the sets where they are positive.
  obtain ⟨t, -, ht⟩ := hf.isCompact.elim_nhds_subcover (fun x ↦ {y | 0 < e x y})
    fun x _ ↦ (isOpen_lt continuous_const (e x).continuous).mem_nhds (hepos x)
  have he' (x y : X) : 0 ≤ e x y := ContinuousMap.le_def.1 (he x) y
  set e₀ := ∑ x ∈ t, e x
  have he₀ : 0 ≤ e₀ := Finset.sum_nonneg fun x _ ↦ he x
  have he₀pos : ∀ y ∈ tsupport f, 0 < e₀ y := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy)
    simpa [e₀] using Finset.sum_pos' (fun z _ ↦ he' z y) ⟨x, hx, hxy⟩
  obtain ⟨c, hc, hce⟩ := hf.isCompact.exists_forall_le' e₀.continuous.continuousOn he₀pos
  obtain ⟨M, hM⟩ := f.continuous.bounded_above_of_compact_support hf
  have hM₀ : 0 ≤ max M 0 / c := by positivity
  refine ⟨(max M 0 / c) • e₀, E.smul_mem _ (E.sum_mem fun x _ ↦ heE x),
    fun y ↦ mul_nonneg hM₀ (ContinuousMap.le_def.1 he₀ y), fun y ↦ ?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hy : y ∈ tsupport f
  · calc |f y| ≤ max M 0 := (Real.norm_eq_abs _ ▸ hM y).trans (le_max_left _ _)
      _ = max M 0 / c * c := by field_simp
      _ ≤ max M 0 / c * e₀ y := by gcongr; exact hce y hy
  · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]
    exact mul_nonneg hM₀ (ContinuousMap.le_def.1 he₀ y)

/-- A functional nonnegative on the nonnegative elements of an adapted space `E` extends to a
positive functional `Λ` on `C_c(X, ℝ)` compatible with the order: `Λ φ ≤ L f` when `φ ≤ f` and
`L f ≤ Λ φ` when `f ≤ φ`. -/
private theorem exists_positiveLinearMap_le (hE : IsAdapted E) {L : E →ₗ[ℝ] ℝ}
    (hL : ∀ f : E, 0 ≤ (f : C(X, ℝ)) → 0 ≤ L f) :
    ∃ Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ, ∀ (φ : C_c(X, ℝ)) (f : E),
      (φ.toContinuousMap ≤ f → Λ φ ≤ L f) ∧ ((f : C(X, ℝ)) ≤ φ.toContinuousMap → L f ≤ Λ φ) := by
  -- Extend `L` to a nonnegative functional `G` on `F = E + C_c(X, ℝ)` by M. Riesz's theorem.
  let Cc : Submodule ℝ C(X, ℝ) :=
    { carrier := {f | HasCompactSupport f}
      add_mem' := fun hf hg ↦ hf.add hg
      zero_mem' := HasCompactSupport.zero
      smul_mem' := fun _ _ hf ↦ hf.smul_left }
  set F := E ⊔ Cc
  let s : PointedCone ℝ F :=
    (PointedCone.nonneg ℝ (X → ℝ)).comap (FunLike.coeLinearMap ℝ C(X, ℝ) ∘ₗ F.subtype)
  let f : F →ₗ.[ℝ] ℝ := ⟨E.comap F.subtype, L ∘ₗ F.subtype.restrict fun _ hx ↦ hx⟩
  have hs (h : F) : h ∈ s ↔ 0 ≤ (h : C(X, ℝ)) := by
    simp [s, PointedCone.mem_comap, PointedCone.mem_nonneg, ContinuousMap.le_def, Pi.le_def]
  have hfL (x : f.domain) : f x = L ⟨x.val, x.property⟩ := by
    simp [f, LinearMap.restrict_apply]
  obtain ⟨G, hGf, hGs⟩ := riesz_extension s f
      (fun x hx ↦ by rw [hfL]; exact hL _ ((hs _).1 hx)) fun y ↦ by
    obtain ⟨e, he, c, hc, hy⟩ := Submodule.mem_sup.1 y.property
    obtain ⟨g, hgE, -, hcg⟩ := hE.exists_abs_le_of_hasCompactSupport hc
    refine ⟨⟨⟨g - e, Submodule.mem_sup_left (sub_mem hgE he)⟩, sub_mem hgE he⟩,
      (hs _).2 (ContinuousMap.le_def.2 fun x ↦ ?_)⟩
    have := congrArg (· x) hy
    simp only [Submodule.coe_add, add_apply, sub_apply, zero_apply] at this ⊢
    linarith [neg_abs_le (c x), hcg x]
  have hGE (e : E) : G ⟨e, Submodule.mem_sup_left e.property⟩ = L e :=
    (hGf ⟨⟨e, _⟩, e.property⟩).trans (hfL _)
  let ι : C_c(X, ℝ) →ₗ[ℝ] F :=
    { toFun φ := ⟨φ.toContinuousMap, Submodule.mem_sup_right φ.hasCompactSupport⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨.mk₀ (G ∘ₗ ι) fun φ hφ ↦ hGs (ι φ) ((hs _).2 (ContinuousMap.le_def.2 fun x ↦
    CompactlySupportedContinuousMap.le_def.1 hφ x)),
    fun φ e ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have := hGs (⟨e, Submodule.mem_sup_left e.property⟩ - ι φ) ((hs _).2 (sub_nonneg.2 h))
    rwa [map_sub, hGE, sub_nonneg] at this
  · have := hGs (ι φ - ⟨e, Submodule.mem_sup_left e.property⟩) ((hs _).2 (sub_nonneg.2 h))
    rwa [map_sub, hGE, sub_nonneg] at this

section Measure

variable [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {L : E →ₗ[ℝ] ℝ} {Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ}

/-- If `Λ φ ≤ L f` whenever `φ ≤ f`, then `∫_K f dμ ≤ L f` for the Riesz–Markov–Kakutani measure
`μ` of `Λ`, every nonnegative `f ∈ E` and every compact `K`. -/
private theorem setLIntegral_le
    (hΛ : ∀ (φ : C_c(X, ℝ)) (f : E), φ.toContinuousMap ≤ f → Λ φ ≤ L f)
    {f : E} (hf : 0 ≤ (f : C(X, ℝ))) {K : Set X} (hK : IsCompact K) :
    ∫⁻ x in K, ENNReal.ofReal ((f : C(X, ℝ)) x) ∂RealRMK.rieszMeasure Λ ≤
      ENNReal.ofReal (L f) := by
  obtain ⟨ψ, hψK, hψ₀, hψf⟩ := (f : C(X, ℝ)).exists_compactlySupported_eqOn_nonneg_le hf hK
  calc ∫⁻ x in K, ENNReal.ofReal ((f : C(X, ℝ)) x) ∂RealRMK.rieszMeasure Λ
      = ∫⁻ x in K, ENNReal.ofReal (ψ x) ∂RealRMK.rieszMeasure Λ :=
        setLIntegral_congr_fun hK.measurableSet fun x hx ↦ by rw [hψK hx]
    _ ≤ ∫⁻ x, ENNReal.ofReal (ψ x) ∂RealRMK.rieszMeasure Λ := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ x, ψ x ∂RealRMK.rieszMeasure Λ) :=
        (ofReal_integral_eq_lintegral_ofReal
          (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)
          (ae_of_all _ hψ₀)).symm
    _ ≤ ENNReal.ofReal (L f) := ENNReal.ofReal_le_ofReal
        ((RealRMK.integral_rieszMeasure Λ ψ).trans_le (hΛ ψ f (ContinuousMap.le_def.2 hψf)))

/-- Under the hypothesis of `setLIntegral_le`, `∫ f dμ ≤ L f` for every nonnegative `f` in an
adapted space `E`: `f` vanishes off the union of the compact sets off which `f ≤ g / (n + 1)` for
a dominating `g`, so monotone convergence applies along their finite unions. -/
private theorem lintegral_le (hE : IsAdapted E)
    (hΛ : ∀ (φ : C_c(X, ℝ)) (f : E), φ.toContinuousMap ≤ f → Λ φ ≤ L f)
    {f : E} (hf : 0 ≤ (f : C(X, ℝ))) :
    ∫⁻ x, ENNReal.ofReal ((f : C(X, ℝ)) x) ∂RealRMK.rieszMeasure Λ ≤ ENNReal.ofReal (L f) := by
  obtain ⟨g, -, -, hg⟩ := hE.exists_dominating f f.property hf
  choose K hK hfK using fun n : ℕ ↦ hg (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hsupp : (fun x ↦ ENNReal.ofReal ((f : C(X, ℝ)) x)).support ⊆ ⋃ n, accumulate K n := by
    rw [iUnion_accumulate]
    intro x hx
    by_contra hxK
    rw [mem_iUnion, not_exists] at hxK
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) * |g x|) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const |g x|
    exact hx (ENNReal.ofReal_eq_zero.2 (ge_of_tendsto' hlim fun n ↦
      (le_abs_self _).trans (hfK n x (hxK n))))
  rw [← setLIntegral_eq_of_support_subset hsupp,
    setLIntegral_iUnion_of_directed _ monotone_accumulate.directed_le]
  exact iSup_le fun n ↦ setLIntegral_le hΛ hf (isCompact_accumulate hK n)

/-- Under the hypothesis of `setLIntegral_le`, every nonnegative `f` in an adapted space `E` is
integrable with `∫ f dμ ≤ L f`. -/
private theorem integrable_and_integral_le (hE : IsAdapted E)
    (hΛ : ∀ (φ : C_c(X, ℝ)) (f : E), φ.toContinuousMap ≤ f → Λ φ ≤ L f)
    {f : E} (hf : 0 ≤ (f : C(X, ℝ))) :
    Integrable (f : C(X, ℝ)) (RealRMK.rieszMeasure Λ) ∧
      ∫ x, (f : C(X, ℝ)) x ∂RealRMK.rieszMeasure Λ ≤ L f := by
  have hf' : 0 ≤ᵐ[RealRMK.rieszMeasure Λ] (f : C(X, ℝ)) :=
    ae_of_all _ fun x ↦ ContinuousMap.le_def.1 hf x
  have hfi : Integrable (f : C(X, ℝ)) (RealRMK.rieszMeasure Λ) :=
    ⟨(f : C(X, ℝ)).continuous.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hf').2
      ((lintegral_le hE hΛ hf).trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi, (ENNReal.ofReal_le_ofReal_iff ((map_zero Λ).symm.trans_le
    (hΛ 0 f (ContinuousMap.le_def.2 fun x ↦ by simpa using ContinuousMap.le_def.1 hf x)))).1 ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hfi hf']
  exact lintegral_le hE hΛ hf

/-- If moreover `L f ≤ Λ φ` whenever `f ≤ φ`, then `L f ≤ ∫ f dμ` for every nonnegative `f` in an
adapted space `E`: if `g` dominates `f` and `φ = 1` on a compact set off which `f ≤ ε g`, then
`f - ε g ≤ f φ`, so `L f ≤ ∫ f φ dμ + ε L g ≤ ∫ f dμ + ε L g`. -/
private theorem le_integral (hE : IsAdapted E)
    (hΛ : ∀ (φ : C_c(X, ℝ)) (f : E), φ.toContinuousMap ≤ f → Λ φ ≤ L f)
    (hΛ' : ∀ (φ : C_c(X, ℝ)) (f : E), (f : C(X, ℝ)) ≤ φ.toContinuousMap → L f ≤ Λ φ)
    {f : E} (hf : 0 ≤ (f : C(X, ℝ))) :
    L f ≤ ∫ x, (f : C(X, ℝ)) x ∂RealRMK.rieszMeasure Λ := by
  obtain ⟨g, hgE, hg₀, hg⟩ := hE.exists_dominating f f.property hf
  have hf₀ (x : X) : 0 ≤ (f : C(X, ℝ)) x := by simpa using ContinuousMap.le_def.1 hf x
  have hg₀' (x : X) : 0 ≤ g x := by simpa using ContinuousMap.le_def.1 hg₀ x
  set g' : E := ⟨g, hgE⟩
  have hLg : 0 ≤ L g' := (map_zero Λ).symm.trans_le
    (hΛ 0 g' (ContinuousMap.le_def.2 fun x ↦ by simpa using hg₀' x))
  have hfi := (integrable_and_integral_le hE hΛ hf).1
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε := δ / (L g' + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨K, hK, hfK⟩ := hg ε hε
  obtain ⟨ψ, hψK, hψ₀, hψf⟩ := (f : C(X, ℝ)).exists_compactlySupported_eqOn_nonneg_le hf hK
  have h₁ : L (f - ε • g') ≤ Λ ψ := hΛ' ψ _ <| ContinuousMap.le_def.2 fun x ↦ by
    simp only [Submodule.coe_sub, Submodule.coe_smul, sub_apply, smul_apply, smul_eq_mul,
      CompactlySupportedContinuousMap.coe_toContinuousMap, g']
    by_cases hx : x ∈ K
    · rw [hψK hx]
      linarith [mul_nonneg hε.le (hg₀' x)]
    · have := hfK x hx
      rw [abs_of_nonneg (hf₀ x), abs_of_nonneg (hg₀' x)] at this
      linarith [hψ₀ x]
  have h₂ : Λ ψ ≤ ∫ x, (f : C(X, ℝ)) x ∂RealRMK.rieszMeasure Λ := by
    rw [← RealRMK.integral_rieszMeasure Λ ψ]
    exact integral_mono_of_nonneg (ae_of_all _ hψ₀) hfi (ae_of_all _ hψf)
  have h₃ : ε * L g' ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [map_sub, map_smul, smul_eq_mul] at h₁
  linarith

end Measure

end IsAdapted

open IsAdapted in
/-- **The representation theorem on adapted spaces** (Schmüdgen, Theorem 1.8). Let `E` be an
adapted subspace of `C(X, ℝ)` for a locally compact Hausdorff space `X`. A linear functional `L`
on `E` is nonnegative on the nonnegative elements of `E` exactly when some regular measure `μ`
makes every `f ∈ E` integrable with `∫ f dμ = L f`. -/
theorem nonneg_iff_exists_measure_of_isAdapted [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Submodule ℝ C(X, ℝ)} (hE : IsAdapted E)
    (L : E →ₗ[ℝ] ℝ) :
    (∀ f : E, 0 ≤ (f : C(X, ℝ)) → 0 ≤ L f) ↔
      ∃ μ : Measure X, μ.Regular ∧
        ∀ f : E, Integrable (f : C(X, ℝ)) μ ∧ ∫ x, (f : C(X, ℝ)) x ∂μ = L f := by
  refine ⟨fun hL ↦ ?_, fun ⟨μ, _, hμ⟩ f hf ↦ (hμ f).2 ▸ integral_nonneg fun x ↦
    ContinuousMap.le_def.1 hf x⟩
  obtain ⟨Λ, hΛ⟩ := hE.exists_positiveLinearMap_le hL
  have hΛ₁ (φ : C_c(X, ℝ)) (f : E) : φ.toContinuousMap ≤ f → Λ φ ≤ L f := (hΛ φ f).1
  have hΛ₂ (φ : C_c(X, ℝ)) (f : E) : (f : C(X, ℝ)) ≤ φ.toContinuousMap → L f ≤ Λ φ := (hΛ φ f).2
  -- Nonnegative elements of `E` are integrable with the right integral.
  have key {f : E} (hf : 0 ≤ (f : C(X, ℝ))) :
      Integrable (f : C(X, ℝ)) (RealRMK.rieszMeasure Λ) ∧
        ∫ x, (f : C(X, ℝ)) x ∂RealRMK.rieszMeasure Λ = L f :=
    have h := integrable_and_integral_le hE hΛ₁ hf
    ⟨h.1, h.2.antisymm (le_integral hE hΛ₁ hΛ₂ hf)⟩
  -- Every element of `E` is a difference of nonnegative ones.
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f ↦ ?_⟩
  obtain ⟨g, hgE, h, hhE, hg, hh, hf⟩ := hE.exists_eq_sub f f.property
  have hf' : f = ⟨g, hgE⟩ - ⟨h, hhE⟩ := Subtype.ext hf
  obtain ⟨hgi, hgL⟩ := key (f := ⟨g, hgE⟩) hg
  obtain ⟨hhi, hhL⟩ := key (f := ⟨h, hhE⟩) hh
  subst hf'
  simp only [Submodule.coe_sub, sub_apply, map_sub]
  exact ⟨hgi.sub hhi, (integral_sub hgi hhi).trans (by rw [hgL, hhL])⟩

end TauCeti
