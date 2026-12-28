/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Extending an operator from `L^q ∩ Lᵖ` to `Lᵖ`

A linear map `T` initially defined on `L^q`, often `L²`, may admit an `Lᵖ → L^{p'}` estimate on
functions in both `L^q` and `Lᵖ`. For `1 ≤ p < ∞`, the intersection `MeasureTheory.memLpSubmodule`
is dense in `Lᵖ` (`MeasureTheory.Lp.dense_setOf_memLp`): finite-measure simple functions lie in
both spaces. A uniform estimate therefore gives a unique bounded operator from `Lᵖ` to `L^{p'}`
(`LinearMap.strongTypeExtension`). This is the final density step in the Calderón–Zygmund
strong-type theorem.

The construction uses `MeasureTheory.Lp.dense_setOf_memLp` (from Mathlib's `Lp.simpleFunc.dense`)
and `LinearMap.extendOfBound` from `TauCeti.Analysis.Normed.Operator.Extend`.

When the operator is composed with multiplication by an unbounded function `b`, as in a
commutator `[b, T]`, the dense domain must also keep `b u` in `L^q`. For `1 ≤ p < ∞` and a.e.
strongly measurable `b`, the `u ∈ Lᵖ` with `u ∈ L^q` and `b u ∈ L^q`, which form the submodule
`MeasureTheory.memLpSmulSubmodule b q`, are dense in `Lᵖ` for every `q`
(`MeasureTheory.dense_memLpSmulSubmodule`): truncating `u` to the sets where `‖u‖` is bounded
below and `‖u‖` and `‖b‖` are bounded above, which have finite measure, gives such functions
converging to `u` in `Lᵖ`. An `Lᵖ → L^{p'}` bound for `b T u - T (b u)` on these `u` therefore
extends it uniquely to a bounded operator from `Lᵖ` to `L^{p'}`
(`ContinuousLinearMap.exists_continuousLinearMap_apply_ae_eq_smul_sub`). A bound on a set `s`, for
`u` vanishing off `s`, extends it in the same way to a bounded operator from `Lᵖ(s)` to `L^{p'}(s)`
(`ContinuousLinearMap.exists_continuousLinearMap_restrict_apply_ae_eq_smul_sub`).

## Bounds from simple functions

A function `f ∈ Lʳ`, `r < ∞`, is the limit in `Lʳ` of simple functions `gₙ` with
`‖gₙ‖_p → ‖f‖_p` for every exponent `p`
(`MeasureTheory.MemLp.exists_simpleFunc_tendsto_eLpNorm_sub_and_eLpNorm`). A bound
`‖T g‖_q ≤ C ‖g‖_p` for a continuous map `T : Lʳ → Lˢ`, `r < ∞`, therefore needs only to be
checked on simple functions `g ∈ Lʳ`: it then holds for every `f ∈ Lʳ`, by Fatou's lemma for
`‖T f‖_q` (`Continuous.eLpNorm_apply_le_of_forall_simpleFunc`). The operator norm
bound of a bounded linear `T` reads `‖T f‖_s ≤ M ‖f‖_r` in `eLpNorm` form
(`ContinuousLinearMap.eLpNorm_apply_le_of_norm_le`).

The same argument applies to a map `S`, not necessarily linear, from functions in `Lʳ`, `r < ∞`,
to functions, once `S gₙ → S f` almost everywhere for simple `gₙ → f` in `Lʳ`, as for a Fourier
transform with `r = 1`: a bound `‖S g‖_q ≤ C ‖g‖_p` on simple functions `g ∈ Lʳ` then holds for
every `f ∈ Lʳ` (`MeasureTheory.MemLp.eLpNorm_le_of_forall_simpleFunc`).
-/

public section

noncomputable section

namespace MeasureTheory

open scoped ENNReal NNReal

section NormedRing

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedRing 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {p : ℝ≥0∞}

variable (𝕜) in
/-- The `Lᵖ` functions which also belong to `L^q`. -/
def memLpSubmodule (q : ℝ≥0∞) : Submodule 𝕜 (Lp E p μ) where
  carrier := {f | MemLp (f : α → E) q μ}
  zero_mem' := MemLp.zero.ae_eq (Lp.coeFn_zero E p μ).symm
  add_mem' hf hg := (hf.add hg).ae_eq (Lp.coeFn_add _ _).symm
  smul_mem' c f hf := (hf.const_smul c).ae_eq (Lp.coeFn_smul c f).symm

/-- Membership in `Lᵖ ∩ L^q` means that the `Lᵖ` representative also has finite `L^q` norm. -/
theorem mem_memLpSubmodule {q : ℝ≥0∞} {f : Lp E p μ} :
    f ∈ memLpSubmodule 𝕜 q ↔ MemLp (f : α → E) q μ :=
  Iff.rfl

/-- The `L^q` membership proof carried by an element of `Lᵖ ∩ L^q`. -/
theorem memLpSubmodule.memLp {q : ℝ≥0∞} (f : memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q) :
    MemLp (f.val : α → E) q μ := f.property

/-- An `Lᵖ ∩ L^q` function, read as an element of `L^q`. -/
def memLpSubmodule.toLp {q : ℝ≥0∞} :
    memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q →ₗ[𝕜] Lp E q μ where
  toFun f := (memLpSubmodule.memLp f).toLp (f.val : α → E)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Lp.coeFn_add f.val g.val)
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c f.val)

/-- The `L^q` and `Lᵖ` views of an `Lᵖ ∩ L^q` function agree almost everywhere. -/
theorem memLpSubmodule.toLp_ae {q : ℝ≥0∞} (f : memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q) :
    (memLpSubmodule.toLp f : α → E) =ᵐ[μ] (f.val : α → E) :=
  (memLpSubmodule.memLp f).coeFn_toLp

/-- The `L^q` view of an `Lᵖ ∩ L^q` function still lies in `Lᵖ`. -/
theorem memLpSubmodule.memLp_toLp {q : ℝ≥0∞} (f : memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q) :
    MemLp (memLpSubmodule.toLp f : α → E) p μ :=
  (Lp.memLp f.val).ae_eq (memLpSubmodule.toLp_ae f).symm

end NormedRing

section NormedCommRing

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedCommRing 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {p : ℝ≥0∞}

/-- The `u ∈ Lᵖ` with `u ∈ L^q` and `b u ∈ L^q`. This subspace is dense in `Lᵖ` for
`1 ≤ p < ∞` and a.e. strongly measurable `b`
(`MeasureTheory.dense_memLpSmulSubmodule`). -/
def memLpSmulSubmodule (b : α → 𝕜) (q : ℝ≥0∞) : Submodule 𝕜 (Lp E p μ) where
  carrier := {u | MemLp u q μ ∧ MemLp (fun x => b x • u x) q μ}
  zero_mem' := by
    refine ⟨MemLp.zero.ae_eq (Lp.coeFn_zero E p μ).symm, MemLp.zero.ae_eq ?_⟩
    filter_upwards [Lp.coeFn_zero E p μ] with x h
    simp only [h, Pi.zero_apply, smul_zero]
  add_mem' {u v} hu hv := by
    refine ⟨(hu.1.add hv.1).ae_eq (Lp.coeFn_add u v).symm, (hu.2.add hv.2).ae_eq ?_⟩
    filter_upwards [Lp.coeFn_add u v] with x h
    simp only [h, Pi.add_apply, smul_add]
  smul_mem' c u hu := by
    refine ⟨(hu.1.const_smul c).ae_eq (Lp.coeFn_smul c u).symm, (hu.2.const_smul c).ae_eq ?_⟩
    filter_upwards [Lp.coeFn_smul c u] with x h
    simp only [h, Pi.smul_apply, smul_comm c (b x)]

/-- Membership in `memLpSmulSubmodule b q` means that `u` and `b u` have finite `L^q` norm. -/
theorem mem_memLpSmulSubmodule {b : α → 𝕜} {q : ℝ≥0∞} {u : Lp E p μ} :
    u ∈ memLpSmulSubmodule (μ := μ) b q ↔ MemLp u q μ ∧ MemLp (fun x => b x • u x) q μ :=
  Iff.rfl

/-- An element `u` of `memLpSmulSubmodule b q`, read as the pair `(u, b u)` in `L^q × L^q`. -/
def memLpSmulSubmodule.toLpPair (b : α → 𝕜) (q : ℝ≥0∞) :
    memLpSmulSubmodule (E := E) (p := p) (μ := μ) b q →ₗ[𝕜] Lp E q μ × Lp E q μ where
  toFun u := ((mem_memLpSmulSubmodule.1 u.property).1.toLp u,
    (mem_memLpSmulSubmodule.1 u.property).2.toLp fun x => b x • u.val x)
  map_add' u v := by
    rw [Prod.mk_add_mk, ← MemLp.toLp_add, ← MemLp.toLp_add]
    congr 1
    · exact MemLp.toLp_congr _ _ (Lp.coeFn_add u.val v.val)
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add u.val v.val] with x h
    simp only [Submodule.coe_add, h, Pi.add_apply, smul_add]
  map_smul' c u := by
    rw [RingHom.id_apply, Prod.smul_mk, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul]
    congr 1
    · exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c u.val)
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c u.val] with x h
    simp only [Submodule.coe_smul, h, Pi.smul_apply, smul_comm (b x) c]

/-- The first component of `toLpPair b q u` is `u` almost everywhere. -/
theorem memLpSmulSubmodule.toLpPair_fst_ae {b : α → 𝕜} {q : ℝ≥0∞}
    (u : memLpSmulSubmodule (E := E) (p := p) (μ := μ) b q) :
    ((toLpPair b q u).1 : α → E) =ᵐ[μ] (u : Lp E p μ) :=
  (mem_memLpSmulSubmodule.1 u.property).1.coeFn_toLp

/-- The second component of `toLpPair b q u` is `b u` almost everywhere. -/
theorem memLpSmulSubmodule.toLpPair_snd_ae {b : α → 𝕜} {q : ℝ≥0∞}
    (u : memLpSmulSubmodule (E := E) (p := p) (μ := μ) b q) :
    ((toLpPair b q u).2 : α → E) =ᵐ[μ] fun x => b x • (u : Lp E p μ) x :=
  (mem_memLpSmulSubmodule.1 u.property).2.coeFn_toLp

/-- A function `φ ∈ Lᵖ`, `p ≠ 0, ∞`, truncated to `Sₖ = {1 / (k + 1) ≤ ‖φ‖} ∩ {‖φ‖ ≤ k, ‖b‖ ≤ k}`,
lies in every `Lʳ`, and so does its product with `b`: both are bounded and vanish off
`{1 / (k + 1) ≤ ‖φ‖}`, which has finite measure by Chebyshev's inequality. (The sup norm of
`(φ x, b x)` is the larger of `‖φ x‖` and `‖b x‖`.) -/
private theorem memLp_indicator_and_memLp_smul_indicator {φ : α → E} (hφp : MemLp φ p μ)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {b : α → 𝕜} (hb : AEStronglyMeasurable b μ) (k : ℕ) (r : ℝ≥0∞) :
    MemLp (({x | 1 / ((k : ℝ≥0) + 1) ≤ ‖φ x‖₊} ∩ {x | ‖((φ x, b x) : E × 𝕜)‖ ≤ k}).indicator φ)
        r μ ∧
      MemLp (fun x => b x • ({x | 1 / ((k : ℝ≥0) + 1) ≤ ‖φ x‖₊} ∩
        {x | ‖((φ x, b x) : E × 𝕜)‖ ≤ k}).indicator φ x) r μ := by
  have hφ := hφp.aestronglyMeasurable
  set s := {x | 1 / ((k : ℝ≥0) + 1) ≤ ‖φ x‖₊}
  set S := s ∩ {x | ‖((φ x, b x) : E × 𝕜)‖ ≤ k}
  have hS : NullMeasurableSet S μ :=
    (aestronglyMeasurable_const.nullMeasurableSet_le hφ.nnNorm).inter
      ((hφ.prodMk hb).norm.nullMeasurableSet_le aestronglyMeasurable_const)
  have hzero (x : α) (hx : x ∉ s) : S.indicator φ x = 0 :=
    Set.indicator_of_notMem (s := S) (fun h => hx h.1) _
  have hs : μ s ≠ ∞ := (hφp.meas_ge_lt_top hp0 hp (by positivity)).ne
  refine ⟨memLp_of_norm_le_of_measure_support_ne_top (c := k) (hφ.indicator₀ hS)
      (.of_forall fun x => ?_) hs hzero r,
    memLp_of_norm_le_of_measure_support_ne_top (u := fun x => b x • S.indicator φ x)
      (c := k * k) (hb.smul (hφ.indicator₀ hS)) (.of_forall fun x => ?_) hs
      (fun x hx => by rw [hzero x hx, smul_zero]) r⟩
  · by_cases hx : x ∈ S
    · simpa [hx] using (norm_fst_le ((φ x, b x) : E × 𝕜)).trans hx.2
    · simp [hx]
  · by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact (norm_smul_le _ _).trans <| mul_le_mul ((norm_snd_le ((φ x, b x) : E × 𝕜)).trans hx.2)
        ((norm_fst_le ((φ x, b x) : E × 𝕜)).trans hx.2) (norm_nonneg _) (Nat.cast_nonneg k)
    · simp [hx, mul_nonneg]

/-- Let `1 ≤ p < ∞` and let `b` be an a.e. strongly measurable scalar function. For every
exponent `q`, the functions `u ∈ Lᵖ` with `u ∈ L^q` and `b u ∈ L^q` are dense in `Lᵖ`. This is a
dense domain on which an operator given on `L^q` can be composed with multiplication by an
unbounded `b`, as in the commutator `[b, T]` of a singular integral operator `T` with a function
`b` of bounded mean oscillation. -/
theorem dense_memLpSmulSubmodule [Fact (1 ≤ p)] {b : α → 𝕜}
    (hb : AEStronglyMeasurable b μ) (hp : p ≠ ∞) (q : ℝ≥0∞) :
    Dense (memLpSmulSubmodule (E := E) (p := p) (μ := μ) b q : Set (Lp E p μ)) := by
  intro φ
  -- Truncate `φ` to `Sₖ = {1 / (k + 1) ≤ ‖φ‖} ∩ {‖φ‖ ≤ k, ‖b‖ ≤ k}`. The truncations converge
  -- to `φ` in `Lᵖ` by dominated convergence.
  set S : ℕ → Set α := fun k =>
    {x | 1 / ((k : ℝ≥0) + 1) ≤ ‖φ x‖₊} ∩ {x | ‖((φ x, b x) : E × 𝕜)‖ ≤ k}
  set φs : ℕ → α → E := fun k => (S k).indicator φ
  have hφs (k : ℕ) (r : ℝ≥0∞) : MemLp (φs k) r μ ∧ MemLp (fun x => b x • φs k x) r μ :=
    memLp_indicator_and_memLp_smul_indicator (Lp.memLp φ) (zero_lt_one.trans_le Fact.out).ne' hp
      hb k r
  have hmem (k : ℕ) : (hφs k p).1.toLp (φs k) ∈ memLpSmulSubmodule (μ := μ) b q := by
    refine mem_memLpSmulSubmodule.2
      ⟨(hφs k q).1.ae_eq (hφs k p).1.coeFn_toLp.symm, (hφs k q).2.ae_eq ?_⟩
    filter_upwards [(hφs k p).1.coeFn_toLp] with x h
    rw [h]
  refine mem_closure_of_tendsto (TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le (l := Filter.atTop)
    hp (fun k => (hφs k p).1) Filter.EventuallyEq.rfl
    (fun k => .of_forall fun x => norm_indicator_le_norm_self _ _) (.of_forall fun x => ?_))
    (.of_forall hmem)
  -- Where `φ x ≠ 0`, the point `x` eventually lies in every `Sₖ`; elsewhere both sides vanish.
  rcases eq_or_ne (φ x) 0 with h0 | h0
  · refine tendsto_const_nhds.congr fun k => ?_
    simp only [φs, Set.indicator_apply, h0, ite_self]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (nnNorm_pos.2 h0),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖((φ x, b x) : E × 𝕜)‖] with k h₁ h₂
  exact (Set.indicator_of_mem (show x ∈ S k from ⟨h₁, h₂⟩) φ).symm

end NormedCommRing

end MeasureTheory

namespace LinearMap

open MeasureTheory
open scoped ENNReal NNReal

section NormedRing

variable {α β 𝕜 E F : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {ν : Measure β} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {p p' q q' : ℝ≥0∞} [Fact (1 ≤ p')]

/-- A strong-type bound on `T` puts `T f` in `L^{p'}` whenever `f ∈ Lᵖ ∩ L^q`, for `1 ≤ p'`. -/
private theorem memLp_apply_strongType (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ)
    (f : memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q) :
    MemLp (T (memLpSubmodule.toLp f)) p' ν :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p')).ne').2
    ((hT _ (memLpSubmodule.memLp_toLp f)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (memLpSubmodule.memLp_toLp f).eLpNorm_lt_top))

/-- The strong-type operator on the dense intersection `Lᵖ ∩ L^q`, with values read in
`L^{p'}`. -/
def strongTypeOnIntersection (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ) :
    memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q →ₗ[𝕜] Lp F p' ν where
  toFun f := (memLp_apply_strongType T C hT f).toLp (T (memLpSubmodule.toLp f))
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    rw [map_add, map_add]
    exact Lp.coeFn_add _ _
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    rw [map_smul, map_smul]
    exact Lp.coeFn_smul _ _

private theorem strongTypeOnIntersection_apply (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ)
    (f : memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q) :
    strongTypeOnIntersection T C hT f =
      (memLp_apply_strongType T C hT f).toLp (T (memLpSubmodule.toLp f)) :=
  rfl

/-- On the intersection, the strong-type map has the same pointwise values almost everywhere
as the given linear map. -/
theorem strongTypeOnIntersection_ae (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ)
    (f : memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q) :
    (strongTypeOnIntersection T C hT f : β → F) =ᵐ[ν] T (memLpSubmodule.toLp f) := by
  rw [strongTypeOnIntersection_apply]
  exact (memLp_apply_strongType T C hT f).coeFn_toLp

/-- The `Lᵖ → L^{p'}` bound on `Lᵖ ∩ L^q`, expressed in ordinary norms. -/
theorem norm_strongTypeOnIntersection_le [Fact (1 ≤ p)] (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ)
    (f : memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q) :
    ‖strongTypeOnIntersection T C hT f‖ ≤ C * ‖f‖ := by
  rw [strongTypeOnIntersection_apply, ← Submodule.norm_coe]
  exact (memLp_apply_strongType T C hT f).norm_toLp_le_of_eLpNorm_le (memLpSubmodule.toLp_ae f)
    (hT _ (memLpSubmodule.memLp_toLp f))

section Complete

variable [CompleteSpace F] [Fact (1 ≤ p)]

/-- The continuous `Lᵖ → L^{p'}` extension of a linear map on `L^q` satisfying a strong-type
estimate. For `p < ∞`, where `Lᵖ ∩ L^q` is dense in `Lᵖ`, it agrees with the original map
on `Lᵖ ∩ L^q` (`LinearMap.strongTypeExtension_apply_of_memLp`) and is the only bounded
operator that does (`LinearMap.strongTypeExtension_unique_of_ae`). -/
def strongTypeExtension (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ) :
    Lp E p μ →L[𝕜] Lp F p' ν :=
  (strongTypeOnIntersection T C hT).extendOfBound
    (memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q).subtype C
    (fun f => by
      rw [Submodule.subtype_apply, Submodule.norm_coe]
      exact norm_strongTypeOnIntersection_le T C hT f)

/-- On the dense intersection the extension equals the original map, interpreted in `L^{p'}`. -/
theorem strongTypeExtension_apply (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ) (hp : p ≠ ∞)
    (f : memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q) :
    strongTypeExtension T C hT f.val = strongTypeOnIntersection T C hT f :=
  LinearMap.extendOfBound_apply _ _ _ _ (denseRange_subtypeVal.2 (Lp.dense_setOf_memLp hp q)) f

/-- The extension agrees almost everywhere with the original map on every function in
`Lᵖ ∩ L^q`. -/
theorem strongTypeExtension_apply_of_memLp (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ) (hp : p ≠ ∞)
    (f : Lp E q μ) (hf : MemLp f p μ) :
    (strongTypeExtension T C hT (hf.toLp f) : β → F) =ᵐ[ν] T f := by
  have hq : MemLp (hf.toLp f : α → E) q μ := (Lp.memLp f).ae_eq hf.coeFn_toLp.symm
  let g : memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q := ⟨hf.toLp f, hq⟩
  have hg : memLpSubmodule.toLp g = f := Lp.ext (hq.coeFn_toLp.trans hf.coeFn_toLp)
  rw [strongTypeExtension_apply T C hT hp g]
  simpa only [hg] using strongTypeOnIntersection_ae T C hT g

/-- A bounded operator from `Lᵖ` to `L^{p'}` agreeing with the strong-type map on the dense
intersection is the extension constructed above. -/
theorem strongTypeExtension_unique (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ) (hp : p ≠ ∞)
    (S : Lp E p μ →L[𝕜] Lp F p' ν)
    (hS : ∀ f : memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q,
      S f.val = strongTypeOnIntersection T C hT f) :
    S = strongTypeExtension T C hT :=
  (LinearMap.extendOfBound_unique _ _ _ _ (denseRange_subtypeVal.2 (Lp.dense_setOf_memLp hp q))
    S hS).symm

/-- Agreement almost everywhere on every `Lᵖ ∩ L^q` function characterizes the extension. -/
theorem strongTypeExtension_unique_of_ae (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ) (hp : p ≠ ∞)
    (S : Lp E p μ →L[𝕜] Lp F p' ν)
    (hS : ∀ (f : Lp E q μ) (hf : MemLp f p μ), (S (hf.toLp f) : β → F) =ᵐ[ν] T f) :
    S = strongTypeExtension T C hT := by
  refine Lp.continuousLinearMap_ext_of_memLp (absurd · hp) (r := q) fun g hg => Lp.ext ?_
  have hp' : MemLp (hg.toLp g : α → E) p μ := (Lp.memLp g).ae_eq hg.coeFn_toLp.symm
  have heq : hp'.toLp (hg.toLp g : α → E) = g := Lp.ext (hp'.coeFn_toLp.trans hg.coeFn_toLp)
  have hSg := hS _ hp'
  have hEg := strongTypeExtension_apply_of_memLp T C hT hp _ hp'
  rw [heq] at hSg hEg
  exact hSg.trans hEg.symm

end Complete

end NormedRing

/-- The operator norm of the extension is bounded by the strong-type constant. -/
theorem norm_strongTypeExtension_le {α β 𝕜 E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {p p' q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ) :
    ‖strongTypeExtension T C hT‖ ≤ C := by
  by_cases h : DenseRange (memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q).subtype
  · exact ContinuousLinearMap.opNorm_le_bound _ C.val_nonneg
      (LinearMap.norm_extendOfBound_apply_le _ _ _ _ h)
  · rw [strongTypeExtension, LinearMap.extendOfBound_eq_zero_of_not_denseRange _ _ _ _ h, norm_zero]
    exact C.val_nonneg

end LinearMap

/-! ### Extending an operator composed with multiplication

For a bounded operator `T : L^q → L^{q'}` and an unbounded scalar function `b`, the expression
`b T f - T (b f)`, as in a commutator `[b, T]`, is defined a priori only for `f ∈ L^q` with
`b f ∈ L^q`. An `Lᵖ → L^{p'}` bound for it on the dense set of such `f ∈ Lᵖ` extends it uniquely
to a bounded operator from `Lᵖ` to `L^{p'}`
(`ContinuousLinearMap.exists_continuousLinearMap_apply_ae_eq_smul_sub`). -/

namespace ContinuousLinearMap

open MeasureTheory
open scoped ENNReal NNReal

variable {α 𝕜 E F : Type*} [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {p p' q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]

/-- The map `u ↦ b T u - T (b u)` on `memLpSmulSubmodule b q`, with values in `L^{p'}`, given
that it takes values in `L^{p'}`. -/
private def memLpSmulSubmodule.smulSub (T : Lp E q μ →L[𝕜] Lp F q' μ) {b : α → 𝕜}
    (hmem : ∀ u : memLpSmulSubmodule (E := E) (p := p) (μ := μ) b q,
      MemLp (fun x => b x • T (memLpSmulSubmodule.toLpPair b q u).1 x -
        T (memLpSmulSubmodule.toLpPair b q u).2 x) p' μ) :
    memLpSmulSubmodule (E := E) (p := p) (μ := μ) b q →ₗ[𝕜] Lp F p' μ where
  toFun u := (hmem u).toLp _
  map_add' u v := by
    refine (MemLp.toLp_congr _ _ ?_).trans (MemLp.toLp_add _ _)
    filter_upwards [Lp.coeFn_add (T (memLpSmulSubmodule.toLpPair b q u).1)
        (T (memLpSmulSubmodule.toLpPair b q v).1),
      Lp.coeFn_add (T (memLpSmulSubmodule.toLpPair b q u).2)
        (T (memLpSmulSubmodule.toLpPair b q v).2)] with x h₁ h₂
    simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, h₁, h₂, smul_add]
    abel
  map_smul' a u := by
    refine (MemLp.toLp_congr _ _ ?_).trans (MemLp.toLp_const_smul _ _)
    filter_upwards [Lp.coeFn_smul a (T (memLpSmulSubmodule.toLpPair b q u).1),
      Lp.coeFn_smul a (T (memLpSmulSubmodule.toLpPair b q u).2)] with x h₁ h₂
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, h₁, h₂,
      smul_sub, smul_comm (b x) a]

private theorem memLpSmulSubmodule.smulSub_apply (T : Lp E q μ →L[𝕜] Lp F q' μ) {b : α → 𝕜}
    (hmem : ∀ u : memLpSmulSubmodule (E := E) (p := p) (μ := μ) b q,
      MemLp (fun x => b x • T (memLpSmulSubmodule.toLpPair b q u).1 x -
        T (memLpSmulSubmodule.toLpPair b q u).2 x) p' μ)
    (u : memLpSmulSubmodule (E := E) (p := p) (μ := μ) b q) :
    memLpSmulSubmodule.smulSub T hmem u = (hmem u).toLp _ :=
  rfl

/-- **Extension of an operator composed with multiplication.** Let `1 ≤ p < ∞` and `1 ≤ p'`, let
`T : L^q → L^{q'}` be a bounded operator, and let `b` be an a.e. strongly measurable scalar
function. If `‖b T f - T g‖_{p'} ≤ B ‖f‖_p` for all `f, g ∈ L^q` with `g = b f` and `f ∈ Lᵖ`, as
for a commutator `[b, T]`, then there is a bounded operator `S : Lᵖ → L^{p'}` with `‖S‖ ≤ B` and
`S f = b T f - T g` for all such `f, g`. These `f` are dense in `Lᵖ`
(`MeasureTheory.dense_memLpSmulSubmodule`), so `S` is the only bounded operator with the latter
property. -/
theorem exists_continuousLinearMap_apply_ae_eq_smul_sub [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [CompleteSpace F]
    (T : Lp E q μ →L[𝕜] Lp F q' μ) {b : α → 𝕜} (hb : AEStronglyMeasurable b μ) (hp : p ≠ ∞)
    {B : ℝ≥0} (hB : ∀ f g : Lp E q μ, MemLp f p μ → g =ᵐ[μ] (fun x => b x • f x) →
      eLpNorm (fun x => b x • T f x - T g x) p' μ ≤ B * eLpNorm f p μ) :
    ∃ S : Lp E p μ →L[𝕜] Lp F p' μ, ‖S‖ ≤ B ∧
      (∀ (f g : Lp E q μ) (hf : MemLp f p μ), g =ᵐ[μ] (fun x => b x • f x) →
        S (hf.toLp f) =ᵐ[μ] fun x => b x • T f x - T g x) ∧
      ∀ S' : Lp E p μ →L[𝕜] Lp F p' μ,
        (∀ (f g : Lp E q μ) (hf : MemLp f p μ), g =ᵐ[μ] (fun x => b x • f x) →
          S' (hf.toLp f) =ᵐ[μ] fun x => b x • T f x - T g x) → S' = S := by
  set D := memLpSmulSubmodule (E := E) (p := p) (μ := μ) b q
  set j := memLpSmulSubmodule.toLpPair (E := E) (p := p) (μ := μ) b q
  -- `j u = (u, b u)`, read in `L^q × L^q`.
  have hj₁ (u : D) : ((j u).1 : α → E) =ᵐ[μ] u := memLpSmulSubmodule.toLpPair_fst_ae u
  have hj₂ (u : D) : ((j u).2 : α → E) =ᵐ[μ] fun x => b x • (j u).1 x := by
    filter_upwards [memLpSmulSubmodule.toLpPair_snd_ae u, hj₁ u] with x h₁ h₂
    rw [h₂]
    exact h₁
  have hjp (u : D) : MemLp (j u).1 p μ := (Lp.memLp u.val).ae_eq (hj₁ u).symm
  have hmem (u : D) : MemLp (fun x => b x • T (j u).1 x - T (j u).2 x) p' μ :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p')).ne').2
      ((hB _ _ (hjp u) (hj₂ u)).trans_lt
        (ENNReal.mul_lt_top (by finiteness) (hjp u).eLpNorm_lt_top))
  set c := memLpSmulSubmodule.smulSub T hmem
  have hc (u : D) : c u =ᵐ[μ] fun x => b x • T (j u).1 x - T (j u).2 x := (hmem u).coeFn_toLp
  have hnorm (u : D) : ‖c u‖ ≤ B * ‖D.subtype u‖ := by
    rw [memLpSmulSubmodule.smulSub_apply, Submodule.subtype_apply]
    exact (hmem u).norm_toLp_le_of_eLpNorm_le (hj₁ u) (hB _ _ (hjp u) (hj₂ u))
  have hdense : DenseRange D.subtype :=
    denseRange_subtypeVal.2 (dense_memLpSmulSubmodule hb hp q)
  refine ⟨c.extendOfNorm D.subtype, LinearMap.opNorm_extendOfNorm_le hdense B.val_nonneg hnorm,
    fun f g hf hg => ?_, fun S' hS' => ?_⟩
  · -- `f`, read in `Lᵖ`, lies in `D`, and `j` sends it back to `(f, g)`.
    have hu : hf.toLp f ∈ D := mem_memLpSmulSubmodule.2
      ⟨(Lp.memLp f).ae_eq hf.coeFn_toLp.symm, (Lp.memLp g).ae_eq (hg.trans
        (by filter_upwards [hf.coeFn_toLp] with x h; rw [h]))⟩
    have hju : j ⟨_, hu⟩ = (f, g) := by
      refine Prod.ext (Lp.ext ((hj₁ _).trans hf.coeFn_toLp)) (Lp.ext ((hj₂ _).trans ?_))
      filter_upwards [hj₁ ⟨_, hu⟩, hf.coeFn_toLp, hg] with x h₁ h₂ h₃
      rw [h₁, h₂, h₃]
    have h := LinearMap.extendOfNorm_eq hdense ⟨B, hnorm⟩ ⟨_, hu⟩
    rw [Submodule.subtype_apply, Submodule.coe_mk] at h
    rw [h]
    simpa only [hju] using hc ⟨_, hu⟩
  · refine (LinearMap.extendOfNorm_unique hdense B hnorm S'
      (LinearMap.ext fun u => Lp.ext ?_)).symm
    have hu : (hjp u).toLp (j u).1 = u.val := Lp.ext ((hjp u).coeFn_toLp.trans (hj₁ u))
    have h := hS' (j u).1 (j u).2 (hjp u) (hj₂ u)
    rw [hu] at h
    exact h.trans (hc u).symm

/-- **Extension of a localized operator composed with multiplication.** Let `1 ≤ p < ∞` and
`1 ≤ p'`, let `T : L^q → L^{q'}` be a bounded operator, let `s` be a null-measurable set and let `b`
be a scalar function, a.e. strongly measurable on `s`. If `‖b T f - T g‖_{L^{p'}(s)} ≤ B ‖f‖_p` for
all `f, g ∈ L^q` with `f` vanishing off `s`, `g = b f` and `f ∈ Lᵖ`, then there is a bounded
operator `S : Lᵖ(s) → L^{p'}(s)` with `‖S‖ ≤ B` and `S f = b T f - T g` on `s` for all such `f, g`,
and `S` is the only bounded operator with the latter property. This is
`ContinuousLinearMap.exists_continuousLinearMap_apply_ae_eq_smul_sub` for the compression of `T` to
functions on `s`. -/
theorem exists_continuousLinearMap_restrict_apply_ae_eq_smul_sub [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [CompleteSpace F] (T : Lp E q μ →L[𝕜] Lp F q' μ) {s : Set α} (hs : NullMeasurableSet s μ)
    {b : α → 𝕜} (hb : AEStronglyMeasurable b (μ.restrict s)) (hp : p ≠ ∞) {B : ℝ≥0}
    (hB : ∀ f g : Lp E q μ, (∀ᵐ x ∂μ, x ∉ s → f x = 0) → MemLp f p μ →
      g =ᵐ[μ] (fun x => b x • f x) →
      eLpNorm (fun x => b x • T f x - T g x) p' (μ.restrict s) ≤ B * eLpNorm f p μ) :
    ∃ S : Lp E p (μ.restrict s) →L[𝕜] Lp F p' (μ.restrict s), ‖S‖ ≤ B ∧
      (∀ (f g : Lp E q μ) (hf : MemLp f p (μ.restrict s)), (∀ᵐ x ∂μ, x ∉ s → f x = 0) →
        g =ᵐ[μ] (fun x => b x • f x) →
          S (hf.toLp f) =ᵐ[μ.restrict s] fun x => b x • T f x - T g x) ∧
      ∀ S' : Lp E p (μ.restrict s) →L[𝕜] Lp F p' (μ.restrict s),
        (∀ (f g : Lp E q μ) (hf : MemLp f p (μ.restrict s)), (∀ᵐ x ∂μ, x ∉ s → f x = 0) →
          g =ᵐ[μ] (fun x => b x • f x) →
            S' (hf.toLp f) =ᵐ[μ.restrict s] fun x => b x • T f x - T g x) → S' = S := by
  set Z := TauCeti.extendByZeroRestrict (F := E) (p := q) 𝕜 μ hs
  -- The compression of `T` to functions on `s`.
  set T' : Lp E q (μ.restrict s) →L[𝕜] Lp F q' (μ.restrict s) :=
    (LpToLpRestrictCLM α F 𝕜 μ q' s).comp (T.comp Z.toContinuousLinearMap)
  have hZ (f : Lp E q (μ.restrict s)) : Z f =ᵐ[μ] s.indicator f :=
    TauCeti.coeFn_extendByZeroRestrict 𝕜 hs f
  have hZs (f : Lp E q (μ.restrict s)) : Z f =ᵐ[μ.restrict s] f :=
    ((hZ f).filter_mono (ae_mono Measure.restrict_le_self)).trans (indicator_ae_eq_restrict hs)
  have hZ0 (f : Lp E q (μ.restrict s)) : ∀ᵐ x ∂μ, x ∉ s → Z f x = 0 :=
    (hZ f).mono fun x hx hxs => hx.trans (Set.indicator_of_notMem hxs _)
  have hZb {f g : Lp E q (μ.restrict s)} (hg : g =ᵐ[μ.restrict s] fun x => b x • f x) :
      Z g =ᵐ[μ] fun x => b x • Z f x := by
    filter_upwards [hZ f, hZ g, (ae_restrict_iff'₀ hs).1 hg] with x h₁ h₂ h₃
    by_cases hx : x ∈ s
    · simp [h₁, h₂, hx, h₃ hx]
    · simp [h₁, h₂, hx]
  have hT' (f g : Lp E q (μ.restrict s)) :
      (fun x => b x • T' f x - T' g x) =ᵐ[μ.restrict s] fun x => b x • T (Z f) x - T (Z g) x := by
    filter_upwards [LpToLpRestrictCLM_coeFn 𝕜 s (T (Z f)),
      LpToLpRestrictCLM_coeFn 𝕜 s (T (Z g))] with x h₁ h₂
    exact congr_arg₂ (fun u v => b x • u - v) h₁ h₂
  obtain ⟨S, hS, hSf, hSu⟩ := T'.exists_continuousLinearMap_apply_ae_eq_smul_sub
    (p := p) (p' := p') hb hp (B := B) fun f g hf hg => by
      rw [eLpNorm_congr_ae (hT' f g), ← eLpNorm_indicator_eq_eLpNorm_restrict (f := f) hs,
        ← eLpNorm_congr_ae (hZ f)]
      exact hB _ _ (hZ0 f) (((memLp_indicator_iff_restrict hs).2 hf).ae_eq (hZ f).symm) (hZb hg)
  refine ⟨S, hS, fun f g hf hf0 hg => ?_, fun S' hS' => hSu S' fun f g hf hg => ?_⟩
  · -- `f` and `g` are the extensions by zero of their restrictions to `s`.
    have hZR {h : Lp E q μ} (h0 : ∀ᵐ x ∂μ, x ∉ s → h x = 0) :
        Z (LpToLpRestrictCLM α E 𝕜 μ q s h) = h := by
      rw [TauCeti.extendByZeroRestrict_apply]
      exact TauCeti.castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM_of_ae_compl_eq_zero 𝕜 hs h0
    have hg0 : ∀ᵐ x ∂μ, x ∉ s → g x = 0 := by
      filter_upwards [hf0, hg] with x h₁ h₂ hx
      rw [h₂, h₁ hx, smul_zero]
    have hRf := LpToLpRestrictCLM_coeFn 𝕜 s f
    have h := hSf (LpToLpRestrictCLM α E 𝕜 μ q s f) (LpToLpRestrictCLM α E 𝕜 μ q s g)
      (hf.ae_eq hRf.symm) (by
        filter_upwards [hRf, LpToLpRestrictCLM_coeFn 𝕜 s g, ae_restrict_of_ae hg] with x h₁ h₂ h₃
        rw [h₁, h₂, h₃])
    rw [MemLp.toLp_congr _ hf hRf] at h
    simpa only [hZR hf0, hZR hg0] using h.trans (hT' _ _)
  · have h := hS' (Z f) (Z g) (hf.ae_eq (hZs f).symm) (hZ0 f) (hZb hg)
    rw [MemLp.toLp_congr _ hf (hZs f)] at h
    exact h.trans (hT' f g).symm

end ContinuousLinearMap

/-! ### Bounds from simple functions -/

namespace ContinuousLinearMap

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {α β 𝕜 E F : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p q r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)]

/-- An operator norm bound `‖T‖ ≤ M` for `T : Lʳ → Lˢ` is the bound `‖T f‖_s ≤ M ‖f‖_r` in
`eLpNorm` form. -/
theorem eLpNorm_apply_le_of_norm_le (T : Lp E r μ →L[𝕜] Lp F s ν) {M : ℝ≥0} (hT : ‖T‖ ≤ M)
    (f : Lp E r μ) : eLpNorm (T f) s ν ≤ M * eLpNorm f r μ := by
  rw [← Lp.eNorm_def, ← Lp.eNorm_def]
  refine T.le_of_opENorm_le ?_ f
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hT

end ContinuousLinearMap

namespace Continuous

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {α β E F : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NormedAddCommGroup E] [NormedAddCommGroup F] {p q r s : ℝ≥0∞}
  [Fact (1 ≤ r)] [Fact (1 ≤ s)]

/-- A bound `‖T g‖_q ≤ C ‖g‖_p` for a continuous map `T : Lʳ → Lˢ`, `r < ∞`, on simple functions
`g ∈ Lʳ` passes to every `f ∈ Lʳ`, for any exponents `p` and `q` and any constant `C`. The map
need not be linear. -/
theorem eLpNorm_apply_le_of_forall_simpleFunc {T : Lp E r μ → Lp F s ν} (hT : Continuous T)
    (hr : r ≠ ∞) {C : ℝ≥0∞}
    (h : ∀ (g : SimpleFunc α E) (hg : MemLp g r μ), eLpNorm (T (hg.toLp g)) q ν ≤
      C * eLpNorm g p μ)
    (f : Lp E r μ) : eLpNorm (T f) q ν ≤ C * eLpNorm f p μ := by
  -- Simple `gₙ` converge to `f` in `Lʳ` with `‖gₙ‖_p → ‖f‖_p`. Their images converge to `T f` in
  -- `Lˢ`, so almost everywhere along a subsequence, and Fatou's lemma bounds `‖T f‖_q`.
  obtain ⟨g, hgr, hgf, hgp⟩ :=
    (Lp.memLp f).exists_simpleFunc_tendsto_eLpNorm_sub_and_eLpNorm hr
  have hTf : Tendsto (fun n ↦ T ((hgr n).toLp (g n))) atTop (𝓝 (T f)) :=
    (hT.tendsto f).comp ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (hgf.congr fun n ↦
      eLpNorm_congr_ae ((hgr n).coeFn_toLp.sub .rfl).symm))
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hTf).exists_seq_tendsto_ae
  have hle : eLpNorm (T f) q ν ≤ atTop.liminf fun k ↦ C * eLpNorm (g (ns k)) p μ :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
      (Lp.aestronglyMeasurable _) hae).trans (liminf_le_liminf (.of_forall fun k ↦ h _ _))
  by_cases hC : eLpNorm f p μ ≠ 0 ∨ C ≠ ∞
  · exact hle.trans_eq (ENNReal.Tendsto.const_mul ((hgp p).comp hns.tendsto_atTop) hC).liminf_eq
  -- Otherwise `C = ∞` and `‖f‖_p = 0`, where multiplication by `C` is not continuous.
  obtain ⟨h0, rfl⟩ : eLpNorm f p μ = 0 ∧ C = ∞ := by simpa [not_or] using hC
  rw [h0, mul_zero]
  rcases eq_or_ne p 0 with rfl | hp0
  · -- For `p = 0` every `‖gₙ‖_p` vanishes.
    have hg0 (k : ℕ) : ∞ * eLpNorm (g (ns k)) 0 μ = 0 := by
      rw [eLpNorm_exponent_zero (g (ns k)).aestronglyMeasurable, mul_zero]
    simpa only [hg0, liminf_const] using hle
  · -- For `p ≠ 0` the function `f` vanishes, and the bound is the one for the simple function `0`.
    have hg : MemLp (⇑(0 : SimpleFunc α E)) r μ := by simp
    have hf0 : f = hg.toLp _ :=
      Lp.ext (((eLpNorm_eq_zero_iff hp0).1 h0).trans hg.coeFn_toLp.symm)
    exact (congrArg (fun f ↦ eLpNorm (T f) q ν) hf0).trans_le ((h 0 hg).trans (by simp))

end Continuous

namespace MeasureTheory.MemLp

open Filter
open scoped ENNReal Topology

variable {α β E F : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [SeminormedAddCommGroup E] [SeminormedAddGroup F] {p q r : ℝ≥0∞}

/-- A bound `‖S g‖_q ≤ C ‖g‖_p` on simple functions `g ∈ Lʳ`, `r < ∞`, passes to every `f ∈ Lʳ`,
for any exponents `p` and `q` and any constant `C`, for a map `S` that is continuous from `Lʳ` in
the weak sense that `S gₙ → S f` almost everywhere whenever simple `gₙ ∈ Lʳ` converge to `f` in
`Lʳ`. There are such `gₙ` with `‖gₙ‖_p → ‖f‖_p`, and Fatou's lemma bounds `‖S f‖_q`. -/
theorem eLpNorm_le_of_forall_simpleFunc {f : α → E} (hf : MemLp f r μ) (hr : r ≠ ∞)
    {S : (α → E) → β → F} {C : ℝ≥0∞}
    (hS : ∀ g : SimpleFunc α E, MemLp g r μ → eLpNorm (S g) q ν ≤ C * eLpNorm g p μ)
    (hlim : ∀ g : ℕ → SimpleFunc α E, (∀ n, MemLp (g n) r μ) →
      Tendsto (fun n ↦ eLpNorm (⇑(g n) - f) r μ) atTop (𝓝 0) →
      ∀ᵐ y ∂ν, Tendsto (fun n ↦ S (g n) y) atTop (𝓝 (S f y))) :
    eLpNorm (S f) q ν ≤ C * eLpNorm f p μ := by
  rcases eq_or_ne (C * eLpNorm f p μ) ∞ with h | h
  · exact h ▸ le_top
  -- Simple `gₙ ∈ Lʳ` converging to `f` in `Lʳ` with `C ‖gₙ‖_p → C ‖f‖_p`.
  obtain ⟨g, hg, hgf, hmul⟩ : ∃ g : ℕ → SimpleFunc α E, (∀ n, MemLp (g n) r μ) ∧
      Tendsto (fun n ↦ eLpNorm (⇑(g n) - f) r μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ C * eLpNorm (g n) p μ) atTop (𝓝 (C * eLpNorm f p μ)) := by
    obtain ⟨g, hg, hgf, hgp⟩ := hf.exists_simpleFunc_tendsto_eLpNorm_sub_and_eLpNorm hr
    by_cases hC : eLpNorm f p μ ≠ 0 ∨ C ≠ ∞
    · exact ⟨g, hg, hgf, ENNReal.Tendsto.const_mul (hgp p) hC⟩
    -- Otherwise `C = ∞` and `‖f‖_p = 0`, where multiplication by `C` is not continuous.
    obtain ⟨h0, rfl⟩ : eLpNorm f p μ = 0 ∧ C = ∞ := by simpa [not_or] using hC
    rcases eq_or_ne p 0 with rfl | hp0
    · -- For `p = 0` every `‖gₙ‖_p` vanishes.
      refine ⟨g, hg, hgf, ?_⟩
      simp [eLpNorm_exponent_zero, SimpleFunc.aestronglyMeasurable, hf.aestronglyMeasurable]
    · -- For `p ≠ 0` the norm of `f` vanishes almost everywhere; take `gₙ = 0`.
      have hfm := hf.aestronglyMeasurable
      have hf0 : (fun x ↦ ‖f x‖ₑ) =ᵐ[μ] 0 :=
        (eLpNorm_eq_zero_iff hp0).1 ((eLpNorm_eNorm f hfm).trans h0)
      have hfr : eLpNorm (⇑(0 : SimpleFunc α E) - f) r μ = 0 :=
        (eLpNorm_congr_eNorm_ae ((SimpleFunc.aestronglyMeasurable 0).sub hfm)
          (aestronglyMeasurable_zero (β := E)) (hf0.mono fun x hx ↦ by simpa using hx)).trans
          eLpNorm_zero
      exact ⟨fun _ ↦ 0, fun _ ↦ by simp, tendsto_const_nhds.congr fun _ ↦ hfr.symm, by simp [h0]⟩
  -- The bounds `C ‖gₙ‖_p` are eventually finite, so the `S gₙ` have finite `L^q` norm and are
  -- a.e. strongly measurable from some index `N` on.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmul.eventually (gt_mem_nhds h.lt_top))
  have hae := hlim (fun n ↦ g (n + N)) (fun n ↦ hg _) (hgf.comp (tendsto_add_atTop_nat N))
  have hSm (n : ℕ) : AEStronglyMeasurable (S (g (n + N))) ν :=
    aestronglyMeasurable_of_eLpNorm_lt_top ((hS _ (hg _)).trans_lt (hN _ (Nat.le_add_left N n)))
  -- Fatou's lemma and the bound for the simple functions `gₙ`.
  calc eLpNorm (S f) q ν
      ≤ atTop.liminf fun n ↦ eLpNorm (S (g (n + N))) q ν :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm hSm _ (aestronglyMeasurable_of_tendsto_ae _ hSm hae) hae
    _ ≤ atTop.liminf fun n ↦ C * eLpNorm (g (n + N)) p μ :=
        liminf_le_liminf (.of_forall fun n ↦ hS _ (hg _))
    _ = C * eLpNorm f p μ := (hmul.comp (tendsto_add_atTop_nat N)).liminf_eq

end MeasureTheory.MemLp
