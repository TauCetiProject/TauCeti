/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
public import TauCeti.Analysis.InnerProductSpace.PolarizedMeasure
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Positive operator-valued measures (POVMs)

A **positive operator-valued measure** (POVM) on a measurable outcome space `(X, Σ)` acting on a
complex Hilbert space `H` assigns to each measurable set `B` a bounded operator `E(B) : H →L[ℂ] H`
such that `E(X) = 1` and each diagonal set function `B ↦ ⟪ξ, E(B) ξ⟫_ℂ` is a finite positive
measure `E.diag ξ`.

As in `TauCeti.ProjValMeasure`, the diagonal scalar measures are carried as data and determine the
effects uniquely (`inner_effect`); this structure pattern follows
`TauCeti/Analysis/InnerProductSpace/ProjValMeasure/Basic.lean`. From these axioms follow
self-adjointness, positivity, finite additivity on disjoint sets, complementation
`E(Bᶜ) = 1 - E(B)`, the effect bounds `0 ≤ E(B) ≤ 1` and contractivity `‖E(B)‖ ≤ 1`, and
weak-operator countable additivity (`hasSum_inner_effect_of_pairwise_disjoint`) via the four-term
polarized complex measure `TauCeti.polarizedMeasure E.diag ψ ξ`.

## Main declarations

* `TauCeti.PosOpValMeasure X H`: the POVM structure.
* `TauCeti.PosOpValMeasure.effect_empty`, `effect_union`, `effect_compl`, `isSelfAdjoint_effect`,
  `isPositive_effect`, `effect_nonneg`, `effect_le_one`, `effect_mono`, `norm_effect_le_one`:
  the basic effect laws and contractivity.
* `TauCeti.PosOpValMeasure.diag_real_univ`, `diag_univ`, `diag_zero`, `diag_smul`: properties of
  the diagonal outcome measures.
* `TauCeti.PosOpValMeasure.polarizedComplexMeasure` and
  `TauCeti.PosOpValMeasure.hasSum_inner_effect_of_pairwise_disjoint`: weak-operator countable
  additivity.
* `TauCeti.PosOpValMeasure.ext_of_diag`, `ext`, `ext_iff_diag`: extensionality.
* `TauCeti.ProjValMeasure.toPosOpValMeasure`: every PVM is a POVM.
* `TauCeti.PosOpValMeasure.compress`: compression `B ↦ V† E(B) V` along an isometry `V`.
* `TauCeti.PosOpValMeasure.map`: pushforward along a measurable map.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press (2002),
  Chapter 4.
* E. B. Davies, *Quantum Theory of Open Systems*, Academic Press (1976), Chapter 3.
-/

public section

open MeasureTheory Filter Function
open scoped InnerProduct InnerProductSpace ENNReal Topology ComplexOrder

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A **positive operator-valued measure** (POVM) on the measurable sets of `X`, acting on a
complex Hilbert space `H`.

The diagonal scalar measures `diag ξ` are supplied as finite measures related to the effects by
`inner_effect`. They are uniquely determined by `effect` (see `ext`). Positivity,
self-adjointness, finite additivity, effect bounds `0 ≤ E(B) ≤ 1`, contractivity, and
weak-operator countable additivity all follow from these laws. -/
structure PosOpValMeasure (X : Type*) [MeasurableSpace X] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The effect operator assigned to each measurable set. -/
  effect : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H)
  /-- The diagonal scalar outcome measures, carried as data. -/
  diag : H → Measure X
  /-- Each diagonal measure is finite (its total mass is `‖ξ‖ ^ 2`, by `diag_real_univ`). -/
  diag_finite : ∀ ξ : H, IsFiniteMeasure (diag ξ)
  /-- Diagonal matrix elements of the effects are the diagonal measures. -/
  inner_effect : ∀ (B : Set X) (hB : MeasurableSet B) (ξ : H),
    ⟪ξ, effect B hB ξ⟫_ℂ = (((diag ξ) B).toReal : ℂ)
  /-- The whole outcome space carries the identity operator. -/
  effect_univ : effect Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H

attribute [simp] PosOpValMeasure.effect_univ

namespace PosOpValMeasure

/-- Each scalar diagonal measure of a POVM is finite. -/
instance instIsFiniteMeasureDiag (E : PosOpValMeasure X H) (ξ : H) :
    IsFiniteMeasure (E.diag ξ) :=
  E.diag_finite ξ

/-- The effects do not depend on the measurability witness. -/
lemma effect_congr (E : PosOpValMeasure X H) {B₁ B₂ : Set X} (h : B₁ = B₂)
    (h₁ : MeasurableSet B₁) (h₂ : MeasurableSet B₂) :
    E.effect B₁ h₁ = E.effect B₂ h₂ := by
  subst h; rfl

/-- The diagonal identity with the effect in the first inner-product slot. -/
lemma inner_effect_apply_left (E : PosOpValMeasure X H) (B : Set X)
    (hB : MeasurableSet B) (ξ : H) :
    ⟪E.effect B hB ξ, ξ⟫_ℂ = (((E.diag ξ) B).toReal : ℂ) := by
  rw [← inner_conj_symm (E.effect B hB ξ) ξ, E.inner_effect, Complex.conj_ofReal]

/-- The effect of the empty measurable set is zero. -/
@[simp]
lemma effect_empty (E : PosOpValMeasure X H) : E.effect ∅ MeasurableSet.empty = 0 := by
  apply ContinuousLinearMap.eq_of_diagonal
  intro ξ
  simp [E.inner_effect]

/-- Every effect of a POVM is self-adjoint. -/
lemma isSelfAdjoint_effect (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    IsSelfAdjoint (E.effect B hB) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  apply ContinuousLinearMap.eq_of_diagonal
  intro ξ
  rw [ContinuousLinearMap.adjoint_inner_right, E.inner_effect_apply_left, E.inner_effect]

/-- Every effect of a POVM is a positive operator. -/
theorem isPositive_effect (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    (E.effect B hB).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff_complex _).mpr fun ξ => ?_
  rw [E.inner_effect_apply_left B hB ξ]
  exact ⟨by simp, by simp⟩

/-- Every effect of a POVM is nonnegative in the Loewner order. -/
theorem effect_nonneg (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    0 ≤ E.effect B hB :=
  (ContinuousLinearMap.nonneg_iff_isPositive).mpr (E.isPositive_effect B hB)

/-- For disjoint measurable sets, the effect of their union is the sum of their effects. -/
lemma effect_union (E : PosOpValMeasure X H) {B₁ B₂ : Set X}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hd : Disjoint B₁ B₂) :
    E.effect (B₁ ∪ B₂) (hB₁.union hB₂) = E.effect B₁ hB₁ + E.effect B₂ hB₂ := by
  refine ContinuousLinearMap.eq_of_diagonal _ _ fun ξ => ?_
  rw [add_apply, inner_add_right, E.inner_effect, E.inner_effect,
    E.inner_effect, measure_union hd hB₂,
    ENNReal.toReal_add (measure_ne_top (μ := E.diag ξ) (s := B₁))
      (measure_ne_top (μ := E.diag ξ) (s := B₂))]
  push_cast
  ring

/-- **Complementation**: the effect of a complement is `1 - E(B)`. -/
@[simp]
lemma effect_compl (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    E.effect Bᶜ hB.compl = ContinuousLinearMap.id ℂ H - E.effect B hB := by
  have hsum := E.effect_union hB hB.compl disjoint_compl_right
  rw [E.effect_congr (Set.union_compl_self B) (hB.union hB.compl) MeasurableSet.univ,
    E.effect_univ] at hsum
  linear_combination (norm := module) -hsum

/-- **Contractivity in the Loewner order**: every effect satisfies `E(B) ≤ 1`. -/
theorem effect_le_one (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    E.effect B hB ≤ 1 := by
  rw [← sub_nonneg, ContinuousLinearMap.one_def, ← E.effect_compl B hB]
  exact E.effect_nonneg Bᶜ hB.compl

/-- Monotonicity of effects under inclusion of measurable sets. -/
theorem effect_mono (E : PosOpValMeasure X H) {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    E.effect B₁ hB₁ ≤ E.effect B₂ hB₂ := by
  have hsum : E.effect B₂ hB₂ = E.effect B₁ hB₁ + E.effect (B₂ \ B₁) (hB₂.diff hB₁) := by
    rw [← E.effect_union hB₁ (hB₂.diff hB₁) Set.disjoint_sdiff_right]
    exact E.effect_congr (Set.union_sdiff_cancel hsub).symm _ _
  rw [hsum]
  exact le_add_of_nonneg_right (E.effect_nonneg _ _)

/-- **Contractivity**: every effect of a POVM has operator norm at most `1`. -/
lemma norm_effect_le_one (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    ‖E.effect B hB‖ ≤ 1 :=
  (ContinuousLinearMap.norm_le_norm_of_nonneg_of_le (E.effect_nonneg B hB)
    (E.effect_le_one B hB)).trans ContinuousLinearMap.norm_id_le

/-- The total mass of the diagonal measure as a real number. -/
@[simp]
theorem diag_real_univ (E : PosOpValMeasure X H) (ξ : H) :
    (E.diag ξ).real Set.univ = ‖ξ‖ ^ 2 := by
  have h := congrArg Complex.re (E.inner_effect Set.univ MeasurableSet.univ ξ)
  rw [E.effect_univ, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h.symm

/-- The total mass of the diagonal measure in `ℝ≥0∞`. -/
@[simp]
theorem diag_univ (E : PosOpValMeasure X H) (ξ : H) :
    E.diag ξ Set.univ = ‖ξ‖ₑ ^ 2 := by
  calc E.diag ξ Set.univ = ENNReal.ofReal ((E.diag ξ).real Set.univ) := by
        rw [measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top (μ := E.diag ξ) (s := Set.univ))]
    _ = ENNReal.ofReal (‖ξ‖ ^ 2) := by rw [E.diag_real_univ]
    _ = ‖ξ‖ₑ ^ 2 := by rw [ENNReal.ofReal_pow (norm_nonneg ξ), ofReal_norm]

/-- The diagonal measure of the zero vector is the zero measure. -/
@[simp]
theorem diag_zero (E : PosOpValMeasure X H) : E.diag 0 = 0 := by
  refine Measure.ext fun B hB => ?_
  have h := E.inner_effect B hB 0
  rw [inner_zero_left] at h
  have h0 : E.diag 0 B = 0 :=
    (ENNReal.toReal_eq_zero_iff (E.diag 0 B)).mp (Complex.ofReal_eq_zero.mp h.symm)
      |>.resolve_right (measure_ne_top _ _)
  simp [h0]

/-- Scaling a vector by `c` scales its diagonal measure by `‖c‖ₑ ^ 2`. -/
theorem diag_smul (E : PosOpValMeasure X H) (c : ℂ) (ξ : H) :
    E.diag (c • ξ) = (‖c‖ₑ ^ 2) • E.diag ξ := by
  refine Measure.ext fun B hB => ?_
  have h : (((E.diag (c • ξ)) B).toReal : ℂ) =
      (((‖c‖ₑ ^ 2) • E.diag ξ) B).toReal := by
    have h1 := E.inner_effect B hB (c • ξ)
    have h2 := E.inner_effect B hB ξ
    rw [map_smul, inner_smul_left, inner_smul_right, h2] at h1
    have hmul : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← mul_assoc, hmul, ← Complex.ofReal_mul] at h1
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm]
    exact_mod_cast h1.symm
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (measure_ne_top _ _))).mp
    (by exact_mod_cast h)

/-! ## Weak-operator countable additivity -/

/-- The polarized complex measure `B ↦ ⟪ψ, E(B) ξ⟫_ℂ` of a POVM. -/
noncomputable def polarizedComplexMeasure (E : PosOpValMeasure X H) (ψ ξ : H) :
    ComplexMeasure X :=
  polarizedMeasure E.diag ψ ξ

/-- The polarized complex measure evaluates to the matrix element `⟪ψ, E(B) ξ⟫_ℂ`. -/
@[simp]
theorem polarizedComplexMeasure_apply (E : PosOpValMeasure X H) (ψ ξ : H)
    (B : Set X) (hB : MeasurableSet B) :
    E.polarizedComplexMeasure ψ ξ B = ⟪ψ, E.effect B hB ξ⟫_ℂ := by
  have hpol := LinearMap.inner_polarization (E.effect B hB) ψ ξ
  rw [ContinuousLinearMap.coe_coe, E.inner_effect B hB (ξ + ψ),
    E.inner_effect B hB (ξ + Complex.I • ψ), E.inner_effect B hB (ξ - ψ),
    E.inner_effect B hB (ξ - Complex.I • ψ)] at hpol
  rw [polarizedComplexMeasure, polarizedMeasure_apply _ ψ ξ hB]
  simpa only [measureReal_def] using hpol

/-- **Weak-operator countable additivity**: for pairwise disjoint measurable sets `f n` and any
vectors `ψ, ξ`, the series `∑ n, ⟪ψ, E(f n) ξ⟫_ℂ` converges unconditionally to
`⟪ψ, E(⋃ n, f n) ξ⟫_ℂ`. -/
theorem hasSum_inner_effect_of_pairwise_disjoint (E : PosOpValMeasure X H) {f : ℕ → Set X}
    (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) (ψ ξ : H) :
    HasSum (fun n => ⟪ψ, E.effect (f n) (hf n) ξ⟫_ℂ)
      ⟪ψ, E.effect (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ := by
  have h := (E.polarizedComplexMeasure ψ ξ).hasSum_of_disjoint_iUnion hf hdisj
  have hfun : (fun n => (E.polarizedComplexMeasure ψ ξ) (f n)) =
      fun n => ⟪ψ, E.effect (f n) (hf n) ξ⟫_ℂ :=
    funext fun n => E.polarizedComplexMeasure_apply ψ ξ (f n) (hf n)
  rw [hfun, E.polarizedComplexMeasure_apply ψ ξ (⋃ n, f n) (MeasurableSet.iUnion hf)] at h
  exact h

/-! ## Extensionality -/

private lemma ext_fields {E F : PosOpValMeasure X H} (heff : E.effect = F.effect)
    (hdiag : E.diag = F.diag) : E = F := by
  obtain ⟨p, d, _, _, _⟩ := E
  obtain ⟨q, e, _, _, _⟩ := F
  obtain rfl : p = q := heff
  obtain rfl : d = e := hdiag
  rfl

/-- Two POVMs with the same diagonal scalar measures are equal. -/
theorem ext_of_diag {E F : PosOpValMeasure X H} (h : ∀ ξ : H, E.diag ξ = F.diag ξ) : E = F := by
  refine ext_fields ?_ (funext h)
  funext B hB
  apply ContinuousLinearMap.eq_of_diagonal
  intro ξ
  rw [E.inner_effect, F.inner_effect, h ξ]

/-- Two POVMs agreeing on all measurable-set effects are equal. -/
@[ext]
theorem ext {E F : PosOpValMeasure X H}
    (h : ∀ (B : Set X) (hB : MeasurableSet B), E.effect B hB = F.effect B hB) : E = F := by
  refine ext_of_diag fun ξ => Measure.ext fun B hB => ?_
  have hr : (((E.diag ξ) B).toReal : ℂ) = (((F.diag ξ) B).toReal : ℂ) := by
    rw [← E.inner_effect B hB ξ, ← F.inner_effect B hB ξ, h B hB]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ := E.diag ξ) (s := B))
      (measure_ne_top (μ := F.diag ξ) (s := B))).mp
    (by exact_mod_cast hr)

/-- Equality of POVMs is equivalent to equality of all diagonal scalar measures. -/
theorem ext_iff_diag {E F : PosOpValMeasure X H} :
    E = F ↔ ∀ ξ : H, E.diag ξ = F.diag ξ :=
  ⟨fun h ξ => by rw [h], ext_of_diag⟩

/-! ## Compression and pushforward -/

/-- **Compression** of a POVM along an isometry `V : H →ₗᵢ[ℂ] K`: the effect on `B` is
`V† E(B) V`, and the diagonal measure at `ξ` is `E.diag (V ξ)`. -/
noncomputable def compress {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K]
    (E : PosOpValMeasure X K) (V : H →ₗᵢ[ℂ] K) : PosOpValMeasure X H where
  effect B hB := V.toContinuousLinearMap.adjoint.comp ((E.effect B hB).comp V.toContinuousLinearMap)
  diag ξ := E.diag (V ξ)
  diag_finite ξ := E.diag_finite (V ξ)
  inner_effect B hB ξ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    exact E.inner_effect B hB (V ξ)
  effect_univ := by
    ext ξ
    refine ext_inner_left ℂ fun ψ => ?_
    simp

/-- Evaluating the compressed POVM gives `V† E(B) V`. -/
@[simp]
theorem compress_effect {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : PosOpValMeasure X K) (V : H →ₗᵢ[ℂ] K) (B : Set X) (hB : MeasurableSet B) :
    (E.compress V).effect B hB =
      V.toContinuousLinearMap.adjoint.comp ((E.effect B hB).comp V.toContinuousLinearMap) :=
  (rfl)

/-- The diagonal measure of the compressed POVM at `ξ` is `E.diag (V ξ)`. -/
@[simp]
theorem compress_diag {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : PosOpValMeasure X K) (V : H →ₗᵢ[ℂ] K) (ξ : H) :
    (E.compress V).diag ξ = E.diag (V ξ) :=
  (rfl)

/-- Compressing by the identity isometry leaves the POVM unchanged. -/
@[simp]
theorem compress_id (E : PosOpValMeasure X H) :
    E.compress (LinearIsometry.id : H →ₗᵢ[ℂ] H) = E := by
  ext B hB ξ
  simp [ContinuousLinearMap.adjoint_id]

/-- Compressing along a composite isometry is iterated compression. -/
theorem compress_comp {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (E : PosOpValMeasure X L) (W : K →ₗᵢ[ℂ] L) (V : H →ₗᵢ[ℂ] K) :
    E.compress (W.comp V) = (E.compress W).compress V := by
  ext B hB ξ
  refine ext_inner_left ℂ fun ψ => ?_
  simp [ContinuousLinearMap.adjoint_inner_right]

/-- Push a POVM forward along a measurable map. -/
noncomputable def map {Y : Type*} [MeasurableSpace Y] (E : PosOpValMeasure X H)
    (f : X → Y) (hf : Measurable f) : PosOpValMeasure Y H where
  effect B hB := E.effect (f ⁻¹' B) (hf hB)
  diag ξ := Measure.map f (E.diag ξ)
  diag_finite _ := inferInstance
  inner_effect B hB ξ := by
    simpa only [Measure.map_apply hf hB] using E.inner_effect (f ⁻¹' B) (hf hB) ξ
  effect_univ := by simpa only [Set.preimage_univ] using E.effect_univ

/-- Evaluating the pushed-forward POVM evaluates the preimage. -/
@[simp]
theorem map_effect {Y : Type*} [MeasurableSpace Y] (E : PosOpValMeasure X H)
    (f : X → Y) (hf : Measurable f) (B : Set Y) (hB : MeasurableSet B) :
    (E.map f hf).effect B hB = E.effect (f ⁻¹' B) (hf hB) :=
  (rfl)

/-- Diagonal measures push forward along the same measurable map. -/
@[simp]
theorem map_diag {Y : Type*} [MeasurableSpace Y] (E : PosOpValMeasure X H)
    (f : X → Y) (hf : Measurable f) (ξ : H) :
    (E.map f hf).diag ξ = Measure.map f (E.diag ξ) :=
  (rfl)

/-- Pushing forward along the identity leaves the POVM unchanged. -/
@[simp]
theorem map_id (E : PosOpValMeasure X H) : E.map (id : X → X) measurable_id = E := by
  ext B hB
  simp

/-- Pushing forward along a composition is iterated pushforward. -/
@[simp]
theorem map_map {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (E : PosOpValMeasure X H)
    (f : X → Y) (g : Y → Z) (hf : Measurable f) (hg : Measurable g) :
    (E.map f hf).map g hg = E.map (g ∘ f) (hg.comp hf) := by
  ext B hB
  simp [Set.preimage_comp]

end PosOpValMeasure

namespace ProjValMeasure

/-- Every projection-valued measure is a positive operator-valued measure. -/
def toPosOpValMeasure (P : ProjValMeasure X H) : PosOpValMeasure X H where
  effect := P.proj
  diag := P.diag
  diag_finite := P.diag_finite
  inner_effect := P.inner_proj
  effect_univ := P.proj_univ

/-- The effects of `P.toPosOpValMeasure` are the projections of `P`. -/
@[simp]
theorem toPosOpValMeasure_effect (P : ProjValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    P.toPosOpValMeasure.effect B hB = P.proj B hB :=
  (rfl)

/-- The diagonal measures of `P.toPosOpValMeasure` are those of `P`. -/
@[simp]
theorem toPosOpValMeasure_diag (P : ProjValMeasure X H) (ξ : H) :
    P.toPosOpValMeasure.diag ξ = P.diag ξ :=
  (rfl)

/-- The forgetful map from PVMs to POVMs is injective. -/
theorem toPosOpValMeasure_injective :
    Function.Injective (toPosOpValMeasure : ProjValMeasure X H → PosOpValMeasure X H) :=
  fun _ _ h => ProjValMeasure.ext fun B hB =>
    congrArg (fun E : PosOpValMeasure X H => E.effect B hB) h

end ProjValMeasure

end TauCeti
