/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import TauCeti.Analysis.Convex.Cone.Extension

/-!
# Positive functionals on adapted spaces of continuous functions

A subspace `E` of `C(X, ℝ)` is *adapted* when it is spanned by its nonnegative elements, every point
of `X` has a nonnegative element of `E` positive there, and every nonnegative `f ∈ E` is dominated
by a nonnegative `g ∈ E`: for every `ε > 0`, `|f| ≤ ε |g|` off a compact set. On a locally compact
Hausdorff space, a linear functional on an adapted space is nonnegative on the nonnegative elements
exactly when it is integration against a regular Borel measure. This is the common source of the
Riesz representation theorem on a compact space and of Haviland's theorem on polynomials.

## Main definitions

* `Submodule.IsAdapted`: adapted spaces of continuous functions.

## Main statements

* `Submodule.IsAdapted.nonneg_iff_exists_measure`: **positive functionals on an adapted space are
  integrals**.
* `Submodule.IsAdapted.exists_one_le_of_isCompact`: an adapted space has a nonnegative element that
  is at least `1` on a given compact set.
* `Subalgebra.isAdapted_toSubmodule`: a subalgebra containing a function that tends to infinity
  along the cocompact filter is adapted. In particular `C(X, ℝ)` is adapted for compact `X`
  (`Submodule.isAdapted_top`).
* `Submodule.IsAdapted.compactSpace`: an adapted space of bounded functions containing `1` lives on
  a compact space, so the bounded continuous functions on `ℝ` are not adapted.

## Implementation notes

Every compactly supported function lies below an element of `E`, so a positive functional on `E`
extends to the space of functions dominated by `E`, and restricts to a positive functional `Λ` on
`C_c(X, ℝ)`. The measure is the Riesz–Markov–Kakutani measure of `Λ`. Domination approximates a
nonnegative `f ∈ E` from below by compactly supported functions, up to `ε g`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Definition 1.5, Lemma 1.6, Proposition 1.7, Theorem 1.8 and Proposition 1.9, pp. 15–17.
-/

public section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported

variable {X : Type*} [TopologicalSpace X]

/-- An **adapted space** of continuous functions (Schmüdgen, Definition 1.5): every element is a
difference of nonnegative elements, every point has a nonnegative element positive there, and every
nonnegative element `f` is dominated by a nonnegative element `g`, in the sense that for every
`ε > 0` the inequality `|f| ≤ ε |g|` holds off a compact set. -/
structure Submodule.IsAdapted (E : Submodule ℝ C(X, ℝ)) : Prop where
  /-- Every element is a difference of nonnegative elements. -/
  eq_sub : ∀ f ∈ E, ∃ g ∈ E, ∃ h ∈ E, 0 ≤ g ∧ 0 ≤ h ∧ f = g - h
  /-- Every point has a nonnegative element positive there. -/
  exists_pos : ∀ x : X, ∃ f ∈ E, 0 ≤ f ∧ 0 < f x
  /-- Every nonnegative element is dominated by a nonnegative element. -/
  dominated : ∀ f ∈ E, 0 ≤ f → ∃ g ∈ E, 0 ≤ g ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, |f x| ≤ ε * |g x|

/-- A subalgebra of `C(X, ℝ)` containing a function `u` that tends to infinity along the cocompact
filter is an adapted space: `f = ((f + 1)² - (f - 1)²) / 4`, and `f ≥ 0` is dominated by `f u²`. -/
theorem Subalgebra.isAdapted_toSubmodule (A : Subalgebra ℝ C(X, ℝ)) {u : C(X, ℝ)} (hu : u ∈ A)
    (hlim : Tendsto u (cocompact X) atTop) : (Subalgebra.toSubmodule A).IsAdapted where
  eq_sub f hf := by
    refine ⟨(4⁻¹ : ℝ) • ((f + 1) * (f + 1)),
      A.smul_mem (A.mul_mem (A.add_mem hf A.one_mem) (A.add_mem hf A.one_mem)) _,
      (4⁻¹ : ℝ) • ((f - 1) * (f - 1)),
      A.smul_mem (A.mul_mem (A.sub_mem hf A.one_mem) (A.sub_mem hf A.one_mem)) _,
      fun x ↦ ?_, fun x ↦ ?_, ?_⟩
    · simpa using mul_self_nonneg (f x + 1)
    · simpa using mul_self_nonneg (f x - 1)
    · ext x
      simp only [sub_apply, smul_apply, mul_apply,
        add_apply, one_apply, smul_eq_mul]
      ring
  exists_pos _ := ⟨1, A.one_mem, zero_le_one, one_pos⟩
  dominated f hf hf0 := by
    refine ⟨f * (u * u), A.mul_mem hf (A.mul_mem hu hu),
      fun x ↦ mul_nonneg (hf0 x) (mul_self_nonneg _), fun ε hε ↦ ?_⟩
    obtain ⟨K, hK, hKu⟩ := mem_cocompact.1 (hlim (Ici_mem_atTop (max 1 ε⁻¹)))
    refine ⟨K, hK, fun x hx ↦ ?_⟩
    have hx' : max 1 ε⁻¹ ≤ u x := hKu hx
    have h1 : 1 ≤ ε * (u x * u x) := by
      have h2 : ε⁻¹ ≤ u x * u x := by nlinarith [le_max_left 1 ε⁻¹, le_max_right 1 ε⁻¹]
      simpa [hε.ne'] using mul_le_mul_of_nonneg_left h2 hε.le
    simp only [mul_apply, abs_mul, abs_mul_abs_self]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (f x))]

namespace Submodule

/-- On a compact space, the space of all continuous functions is adapted (Schmüdgen,
Proposition 1.9), and `Submodule.IsAdapted.nonneg_iff_exists_measure` is then the Riesz
representation theorem. -/
theorem isAdapted_top [CompactSpace X] : (⊤ : Submodule ℝ C(X, ℝ)).IsAdapted := by
  simpa using (⊤ : Subalgebra ℝ C(X, ℝ)).isAdapted_toSubmodule (u := 0) trivial (by simp)

namespace IsAdapted

variable {E : Submodule ℝ C(X, ℝ)}

/-- An adapted space contains, for every compact set `K`, a nonnegative element that is at least
`1` on `K`. -/
theorem exists_one_le_of_isCompact (hE : E.IsAdapted) {K : Set X} (hK : IsCompact K) :
    ∃ f ∈ E, 0 ≤ f ∧ ∀ x ∈ K, 1 ≤ f x := by
  refine hK.induction_on (p := fun s ↦ ∃ f ∈ E, 0 ≤ f ∧ ∀ x ∈ s, 1 ≤ f x)
    ⟨0, E.zero_mem, le_rfl, by simp⟩ (fun s t hst ⟨f, hf, hf0, h⟩ ↦ ⟨f, hf, hf0, fun x hx ↦
      h x (hst hx)⟩) ?_ fun x _ ↦ ?_
  · rintro s t ⟨f, hf, hf0, hs⟩ ⟨g, hg, hg0, ht⟩
    refine ⟨f + g, E.add_mem hf hg, add_nonneg hf0 hg0, ?_⟩
    rintro x (hx | hx)
    · exact (hs x hx).trans (le_add_of_nonneg_right (hg0 x))
    · exact (ht x hx).trans (le_add_of_nonneg_left (hf0 x))
  · obtain ⟨f, hf, hf0, hfx⟩ := hE.exists_pos x
    refine ⟨{y | f x / 2 < f y}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const f.continuous).mem_nhds (half_lt_self hfx)),
      (f x / 2)⁻¹ • f, E.smul_mem _ hf, smul_nonneg (by positivity) hf0, fun y hy ↦ ?_⟩
    rw [smul_apply, smul_eq_mul, inv_mul_eq_div, one_le_div (half_pos hfx)]
    exact le_of_lt hy

/-- An adapted space of bounded functions containing the constant `1` lives on a compact space.
In particular the bounded continuous functions on `ℝ` do not form an adapted space. -/
theorem compactSpace (hE : E.IsAdapted) (h1 : (1 : C(X, ℝ)) ∈ E)
    (hb : ∀ f ∈ E, ∃ C : ℝ, ∀ x, |f x| ≤ C) : CompactSpace X := by
  obtain ⟨g, hg, -, hdom⟩ := hE.dominated 1 h1 zero_le_one
  obtain ⟨C, hC⟩ := hb g hg
  obtain ⟨K, hK, hKg⟩ := hdom (|C| + 1)⁻¹ (by positivity)
  refine ⟨hK.of_isClosed_subset isClosed_univ fun x _ ↦ by_contra fun hx ↦ ?_⟩
  have h := hKg x hx
  rw [one_apply, abs_one, inv_mul_eq_div, one_le_div (by positivity)] at h
  linarith [hC x, le_abs_self C]

/-- Every compactly supported continuous function lies below an element of an adapted space. -/
private theorem exists_abs_le (hE : E.IsAdapted) (φ : C_c(X, ℝ)) :
    ∃ e ∈ E, ∀ x, |φ x| ≤ e x := by
  obtain ⟨f, hf, hf0, hfK⟩ := hE.exists_one_le_of_isCompact φ.hasCompactSupport
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  refine ⟨|C| • f, E.smul_mem _ hf, fun x ↦ ?_⟩
  rw [smul_apply, smul_eq_mul]
  by_cases hx : x ∈ tsupport φ
  · exact ((hC x).trans (le_abs_self C)).trans
      (le_mul_of_one_le_right (abs_nonneg C) (hfK x hx))
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact mul_nonneg (abs_nonneg C) (hf0 x)

/-- The continuous functions dominated in absolute value by an element of `E`. -/
private def dominatedBy (E : Submodule ℝ C(X, ℝ)) : Submodule ℝ C(X, ℝ) where
  carrier := {f | ∃ e ∈ E, ∀ x, |f x| ≤ e x}
  zero_mem' := ⟨0, E.zero_mem, by simp⟩
  add_mem' := by
    rintro f g ⟨d, hd, hf⟩ ⟨e, he, hg⟩
    exact ⟨d + e, E.add_mem hd he, fun x ↦ (abs_add_le _ _).trans (add_le_add (hf x) (hg x))⟩
  smul_mem' := by
    rintro c f ⟨e, he, hf⟩
    refine ⟨|c| • e, E.smul_mem _ he, fun x ↦ ?_⟩
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hf x) (abs_nonneg c)

private theorem le_dominatedBy (hE : E.IsAdapted) : E ≤ dominatedBy E := by
  intro f hf
  obtain ⟨g, hg, h, hh, hg0, hh0, rfl⟩ := hE.eq_sub f hf
  refine ⟨g + h, E.add_mem hg hh, fun x ↦ ?_⟩
  have hgx : 0 ≤ g x := hg0 x
  have hhx : 0 ≤ h x := hh0 x
  rw [sub_apply, add_apply, abs_le]
  constructor <;> linarith

/-- A functional nonnegative on the nonnegative elements of an adapted space `E` induces a positive
functional `Λ` on compactly supported functions, compatible with the order between the spaces. -/
private theorem exists_positiveLinearMap (hE : E.IsAdapted) {L : E →ₗ[ℝ] ℝ}
    (hL : ∀ f : E, 0 ≤ (f : C(X, ℝ)) → 0 ≤ L f) :
    ∃ Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ, ∀ (e : E) (φ : C_c(X, ℝ)),
      ((∀ x, (e : C(X, ℝ)) x ≤ φ x) → L e ≤ Λ φ) ∧
        ((∀ x, φ x ≤ (e : C(X, ℝ)) x) → Λ φ ≤ L e) := by
  let W := dominatedBy E
  let ι : E →ₗ[ℝ] W := Submodule.inclusion hE.le_dominatedBy
  let A : Submodule ℝ W := E.comap W.subtype
  let ℓ : A →ₗ[ℝ] ℝ := L ∘ₗ (W.subtype ∘ₗ A.subtype).codRestrict E fun a ↦ a.property
  -- the order on `A`, `W` and `C_c(X, ℝ)` is the pointwise order of the underlying functions, by
  -- definition; the `show`s below pass between these types
  have hℓ : Monotone ℓ := fun a b hab ↦ by
    rw [← sub_nonneg, ← map_sub]
    exact hL _ (sub_nonneg.2 (show (a : C(X, ℝ)) ≤ (b : C(X, ℝ)) from hab))
  have : PosSMulMono ℝ W := ⟨fun c hc a b hab ↦
    show c • (a : C(X, ℝ)) ≤ c • (b : C(X, ℝ)) from smul_le_smul_of_nonneg_left hab hc⟩
  obtain ⟨M, hM, -⟩ := TauCeti.exists_positiveLinearMap_extension_apply_eq_sInf (A := A)
    (fun ⟨u, e, he, hue⟩ ↦ ⟨⟨ι ⟨e, he⟩, he⟩, fun x ↦ (le_abs_self _).trans (hue x)⟩) ⟨ℓ, hℓ⟩ 0
  let j : C_c(X, ℝ) →ₗ[ℝ] W :=
    { toFun φ := ⟨φ.toContinuousMap, hE.exists_abs_le φ⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hMι (e : E) : M (ι e) = L e := hM ⟨ι e, e.property⟩
  refine ⟨PositiveLinearMap.mk₀ (M.toLinearMap ∘ₗ j) fun φ hφ ↦ M.map_nonneg hφ,
    fun e φ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [← hMι]
    exact OrderHomClass.mono M (show ι e ≤ j φ from h)
  · rw [← hMι]
    exact OrderHomClass.mono M (show j φ ≤ ι e from h)

/-- A nonnegative element `f` of an adapted space is approximated from below by compactly supported
functions, up to an arbitrarily small multiple of a fixed nonnegative element. -/
private theorem exists_compactlySupported_le [T2Space X] [LocallyCompactSpace X]
    (hE : E.IsAdapted) {f : C(X, ℝ)} (hf : f ∈ E) (hf0 : 0 ≤ f) :
    ∃ g ∈ E, 0 ≤ g ∧ ∀ ε : ℝ, 0 < ε → ∃ φ : C_c(X, ℝ), 0 ≤ φ ∧ (∀ x, φ x ≤ f x) ∧
      ∀ x, f x ≤ φ x + ε * g x := by
  obtain ⟨g, hg, hg0, hdom⟩ := hE.dominated f hf hf0
  refine ⟨g, hg, hg0, fun ε hε ↦ ?_⟩
  obtain ⟨K, hK, hKf⟩ := hdom ε hε
  obtain ⟨χ, hχK, -, hχc, hχ⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  have hf0' (x : X) : 0 ≤ f x := hf0 x
  have hg0' (x : X) : 0 ≤ g x := hg0 x
  refine ⟨⟨f * χ, hχc.mul_left⟩, fun x ↦ mul_nonneg (hf0 x) (hχ x).1,
    fun x ↦ mul_le_of_le_one_right (hf0 x) (hχ x).2, fun x ↦ ?_⟩
  rw [CompactlySupportedContinuousMap.coe_mk, mul_apply]
  by_cases hx : x ∈ K
  · rw [hχK hx, Pi.one_apply, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg hε.le (hg0 x))
  · have := hKf x hx
    rw [abs_of_nonneg (hf0' x), abs_of_nonneg (hg0' x)] at this
    exact this.trans (le_add_of_nonneg_left (mul_nonneg (hf0 x) (hχ x).1))

variable [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- If a measure and a functional on an adapted space are compatible on compactly supported
functions, then the measure represents the functional on nonnegative elements. -/
private theorem integrable_and_integral_eq (hE : E.IsAdapted) {L : E →ₗ[ℝ] ℝ} {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ (e : E) (φ : C_c(X, ℝ)),
      ((∀ x, (e : C(X, ℝ)) x ≤ φ x) → L e ≤ ∫ x, φ x ∂μ) ∧
        ((∀ x, φ x ≤ (e : C(X, ℝ)) x) → ∫ x, φ x ∂μ ≤ L e))
    (f : E) (hf0 : 0 ≤ (f : C(X, ℝ))) :
    Integrable (f : C(X, ℝ)) μ ∧ ∫ x, (f : C(X, ℝ)) x ∂μ = L f := by
  obtain ⟨g, hg, -, happrox⟩ := hE.exists_compactlySupported_le f.property hf0
  have hε (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  choose φ hφ0 hφf hfφ using fun n : ℕ ↦ happrox _ (hε n)
  have hε0 (c : ℝ) : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * c) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const c
  have hint (n : ℕ) : Integrable (φ n) μ :=
    (φ n).continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport
  have hφL (n : ℕ) : ∫ x, φ n x ∂μ ≤ L f := (hμ f (φ n)).2 (hφf n)
  have hlim (x : X) : Tendsto (fun n ↦ φ n x) atTop (𝓝 ((f : C(X, ℝ)) x)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (hε0 (g x)).const_sub ((f : C(X, ℝ)) x)) tendsto_const_nhds
      (fun n ↦ ?_) fun n ↦ hφf n x
    linarith [hfφ n x]
  -- the minorants `φ n` converge to `f`, so Fatou's lemma bounds the integral of `f` by `L f`
  have hfatou : ∫⁻ x, ENNReal.ofReal ((f : C(X, ℝ)) x) ∂μ ≤ ENNReal.ofReal (L f) := by
    calc ∫⁻ x, ENNReal.ofReal ((f : C(X, ℝ)) x) ∂μ
        = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (φ n x)) atTop ∂μ :=
          lintegral_congr fun x ↦ (ENNReal.tendsto_ofReal (hlim x)).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (φ n x) ∂μ) atTop :=
          lintegral_liminf_le fun n ↦ (φ n).continuous.measurable.ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal (L f)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n ↦ by
            rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ (hφ0 n))]
            exact ENNReal.ofReal_le_ofReal (hφL n))
      _ = ENNReal.ofReal (L f) := liminf_const _
  have hf0' : 0 ≤ᵐ[μ] (f : C(X, ℝ)) := ae_of_all _ hf0
  have hfm : AEStronglyMeasurable (f : C(X, ℝ)) μ :=
    (f : C(X, ℝ)).continuous.aestronglyMeasurable
  have hfi : Integrable (f : C(X, ℝ)) μ :=
    ⟨hfm, (hasFiniteIntegral_iff_ofReal hf0').2 (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  have hL0 : 0 ≤ L f := by simpa using (hμ f 0).2 hf0
  refine ⟨hfi, le_antisymm ?_ ?_⟩
  · rwa [← ofReal_integral_eq_lintegral_ofReal hfi hf0', ENNReal.ofReal_le_ofReal_iff hL0]
      at hfatou
  -- conversely `f - ε g ≤ φ ≤ f` for the minorant `φ`, so `L f - ε L g ≤ ∫ f`
  · refine le_of_tendsto (by simpa using (hε0 (L ⟨g, hg⟩)).const_sub (L f))
      (Eventually.of_forall fun n ↦ ?_)
    have h := (hμ (f - ((n : ℝ) + 1)⁻¹ • ⟨g, hg⟩) (φ n)).1 fun x ↦ by
      simpa [sub_le_iff_le_add] using hfφ n x
    rw [map_sub, map_smul, smul_eq_mul] at h
    exact h.trans (integral_mono (hint n) hfi (hφf n))

/-- **Positive functionals on an adapted space** (Schmüdgen, Theorem 1.8). On a locally compact
Hausdorff space, a linear functional on an adapted space `E` of continuous functions is nonnegative
on the nonnegative elements of `E` exactly when some regular Borel measure integrates every element
of `E` to its value under the functional. -/
theorem nonneg_iff_exists_measure (hE : E.IsAdapted) (L : E →ₗ[ℝ] ℝ) :
    (∀ f : E, 0 ≤ (f : C(X, ℝ)) → 0 ≤ L f) ↔
      ∃ μ : Measure X, μ.Regular ∧
        ∀ f : E, Integrable (f : C(X, ℝ)) μ ∧ ∫ x, (f : C(X, ℝ)) x ∂μ = L f := by
  refine ⟨fun hL ↦ ?_, fun ⟨μ, _, hμ⟩ f hf ↦ (hμ f).2 ▸ integral_nonneg hf⟩
  obtain ⟨Λ, hΛ⟩ := hE.exists_positiveLinearMap hL
  have H := hE.integrable_and_integral_eq (L := L) (μ := RealRMK.rieszMeasure Λ)
    (by simpa only [RealRMK.integral_rieszMeasure] using hΛ)
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨g, hg, h, hh, hg0, hh0, rfl⟩ := hE.eq_sub f hf
  obtain ⟨hgi, hgL⟩ := H ⟨g, hg⟩ hg0
  obtain ⟨hhi, hhL⟩ := H ⟨h, hh⟩ hh0
  refine ⟨hgi.sub hhi, (integral_sub hgi hhi).trans ?_⟩
  rw [hgL, hhL, ← map_sub]
  exact congrArg L (Subtype.ext rfl)

end IsAdapted

end Submodule
