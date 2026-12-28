/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Truncation
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Function.SimpleFunc.Lp

/-!
# Extending an operator from `L^{p₀} ∩ L^{p₁}` to `Lᵖ`

Let `T` be a linear map defined on the intersection `L^{p₀} ∩ L^{p₁}`
(`MeasureTheory.memLpSubmodule`) only, with values in almost everywhere classes of functions, and
let `Lᵖ`, `p ≥ 1`, contain the intersection. If `p < ∞`, then the intersection is dense in `Lᵖ`,
since finite-measure simple functions lie in every Lebesgue space, and if `p₀ = p₁ = p = ∞`, it is
all of `Lᵖ` (`MeasureTheory.Lp.dense_setOf_memLp_and_memLp`). Whenever the intersection is dense,
`q ≥ 1` and the target space `F` is complete, a bound `‖T f‖_q ≤ C ‖f‖_p` gives a unique bounded
operator `Lᵖ → L^q` that agrees with `T` on the intersection (`LinearMap.memLpSubmoduleExtension`,
`LinearMap.coeFn_memLpSubmoduleExtension_of_ae_eq`, `LinearMap.eq_memLpSubmoduleExtension`), and its
norm is at most `C` (`LinearMap.norm_memLpSubmoduleExtension_apply_le`,
`LinearMap.opNorm_memLpSubmoduleExtension_le`); otherwise the construction gives `0`
(`LinearMap.memLpSubmoduleExtension_eq_zero`). For `p < ∞` or `p₀ = p₁ = ∞` it is
consistent with every bounded extension of `T` to another Lebesgue space
(`LinearMap.coeFn_memLpSubmoduleExtension_ae_eq`).

A linear map `T` initially defined on all of `L^q`, often `L²`, may admit an `Lᵖ → L^{p'}` estimate
on functions in both `L^q` and `Lᵖ`. Restricted to `L^q ∩ Lᵖ` (`LinearMap.domRestrictMemLp`), it is
an operator as above, so for `p < ∞`, `p' ≥ 1` and complete `F` it has a unique bounded extension
from `Lᵖ` to `L^{p'}` (`LinearMap.strongTypeExtension`). This is the final density step in the
Calderón–Zygmund strong-type theorem.

The construction uses `LinearMap.extendOfBound` from `TauCeti.Analysis.Normed.Operator.Extend`.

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

## Operators that agree on the functions lying in every Lebesgue space

For `f ∈ Lᵖ`, `0 < p < ∞`, there are functions lying in every `Lˢ` that converge to `f` in every
`Lʳ` containing `f`, including `r = ∞` (`MeasureTheory.MemLp.exists_memLp_tendsto_eLpNorm_sub`).
Hence continuous maps `Lᵖ → L^q`, `p < ∞`, and `L^{p'} → L^{q'}` that agree on the functions lying
in every Lebesgue space agree on all of `Lᵖ ∩ L^{p'}` (`Continuous.ae_eq_of_forall_memLp`). This
is how extensions of one operator to different Lebesgue spaces are seen to be consistent.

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

For an operator `T` given only on `L^{p₀} ∩ L^{p₁}` with a bound `‖T f‖_s ≤ M ‖f‖_r`, `r < ∞`,
`s ≠ 0`, a bound `‖T g‖_q ≤ C ‖g‖_p` on simple functions `g` with support of finite measure
likewise passes to every `f ∈ Lʳ` in the intersection
(`LinearMap.eLpNorm_apply_le_of_forall_simpleFunc`). Such a `g` is supported in a set `s` of
finite measure, and `φ ↦ φ 1_s` maps all simple functions linearly into the intersection
(`MeasureTheory.memLpSubmodule.simpleFuncRestrict`), so a bound for `T` on simple functions can
be obtained from a theorem about operators on simple functions.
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

/-- For a set `s` of finite measure, the linear map sending a simple function `φ` to the class of
its restriction `φ.restrict s` in `Lᵖ ∩ L^q`, which lies in every Lebesgue space
(`MeasureTheory.SimpleFunc.memLp_restrict`,
`MeasureTheory.memLpSubmodule.coeFn_simpleFuncRestrict_ae_eq_restrict`). For measurable `s` this is
the class of `φ 1_s` (`MeasureTheory.memLpSubmodule.coeFn_simpleFuncRestrict`). -/
def memLpSubmodule.simpleFuncRestrict {q : ℝ≥0∞} {s : Set α} (hμs : μ s ≠ ∞) :
    SimpleFunc α E →ₗ[𝕜] memLpSubmodule 𝕜 (E := E) (p := p) (μ := μ) q where
  toFun φ := ⟨(φ.memLp_restrict hμs).toLp _, mem_memLpSubmodule.2
    ((φ.memLp_restrict hμs).ae_eq (φ.memLp_restrict hμs).coeFn_toLp.symm)⟩
  map_add' φ ψ := Subtype.ext <| (((φ + ψ).memLp_restrict hμs).toLp_congr
    ((φ.memLp_restrict hμs).add (ψ.memLp_restrict hμs)) (.of_eq (by
      by_cases hs : MeasurableSet s
      · simp only [SimpleFunc.coe_restrict _ hs, FunLike.coe_add, Set.indicator_add']
      · simp only [SimpleFunc.restrict_of_not_measurable hs, FunLike.coe_zero, add_zero]))).trans
    ((φ.memLp_restrict hμs).toLp_add (ψ.memLp_restrict hμs))
  map_smul' a φ := Subtype.ext <| (((a • φ).memLp_restrict hμs).toLp_congr
    ((φ.memLp_restrict hμs).const_smul a) (.of_eq (by
      by_cases hs : MeasurableSet s
      · simp only [SimpleFunc.coe_restrict _ hs, FunLike.coe_smul]
        exact Set.indicator_const_smul s a φ
      · simp only [SimpleFunc.restrict_of_not_measurable hs, FunLike.coe_zero, smul_zero]))).trans
    ((φ.memLp_restrict hμs).toLp_const_smul a)

/-- The class `memLpSubmodule.simpleFuncRestrict hμs φ` is represented by `φ.restrict s`. -/
theorem memLpSubmodule.coeFn_simpleFuncRestrict_ae_eq_restrict {q : ℝ≥0∞} {s : Set α}
    (hμs : μ s ≠ ∞) (φ : SimpleFunc α E) :
    (simpleFuncRestrict (𝕜 := 𝕜) (p := p) (q := q) hμs φ).val =ᵐ[μ] φ.restrict s :=
  (φ.memLp_restrict (p := p) hμs).coeFn_toLp

/-- For a measurable set `s` of finite measure, the class
`memLpSubmodule.simpleFuncRestrict hμs φ` is represented by `φ 1_s`. -/
theorem memLpSubmodule.coeFn_simpleFuncRestrict {q : ℝ≥0∞} {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (φ : SimpleFunc α E) :
    (simpleFuncRestrict (𝕜 := 𝕜) (p := p) (q := q) hμs φ).val =ᵐ[μ] s.indicator φ := by
  rw [← SimpleFunc.coe_restrict _ hs]
  exact coeFn_simpleFuncRestrict_ae_eq_restrict hμs φ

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
lies in every `Lʳ` (`MeasureTheory.MemLp.memLp_indicator_nnNorm_ge_inter`), and so does its product
with `b`, which is bounded on `Sₖ`. (The sup norm of `(φ x, b x)` is the larger of `‖φ x‖` and
`‖b x‖`.) -/
private theorem memLp_indicator_and_memLp_smul_indicator {φ : α → E} (hφp : MemLp φ p μ)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {b : α → 𝕜} (hb : AEStronglyMeasurable b μ) (k : ℕ) (r : ℝ≥0∞) :
    MemLp (({x | 1 / ((k : ℝ≥0) + 1) ≤ ‖φ x‖₊} ∩ {x | ‖((φ x, b x) : E × 𝕜)‖ ≤ k}).indicator φ)
        r μ ∧
      MemLp (fun x => b x • ({x | 1 / ((k : ℝ≥0) + 1) ≤ ‖φ x‖₊} ∩
        {x | ‖((φ x, b x) : E × 𝕜)‖ ≤ k}).indicator φ x) r μ := by
  set S := {x | 1 / ((k : ℝ≥0) + 1) ≤ ‖φ x‖₊} ∩ {x | ‖((φ x, b x) : E × 𝕜)‖ ≤ k}
  have h : MemLp (S.indicator φ) r μ :=
    hφp.memLp_indicator_nnNorm_ge_inter hp0 hp (by positivity)
      ((hφp.aestronglyMeasurable.prodMk hb).norm.nullMeasurableSet_le aestronglyMeasurable_const)
      (fun x hx => (norm_fst_le ((φ x, b x) : E × 𝕜)).trans hx) r
  refine ⟨h, h.of_le_mul (c := k) (hb.smul h.aestronglyMeasurable) (.of_forall fun x => ?_)⟩
  by_cases hx : x ∈ S
  · refine (norm_smul_le _ _).trans ?_
    gcongr
    exact (norm_snd_le ((φ x, b x) : E × 𝕜)).trans hx.2
  · simp [hx]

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
  exact tendsto_indicator_nnNorm_ge_inter φ
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖((φ x, b x) : E × 𝕜)‖)

end NormedCommRing

end MeasureTheory

namespace LinearMap

open MeasureTheory
open scoped ENNReal NNReal

/-! ### Extending an operator from `L^{p₀} ∩ L^{p₁}` to `Lᵖ` -/

section Intersection

variable {α β 𝕜 E F : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {ν : Measure β} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {p₀ p₁ p q : ℝ≥0∞}

/-- The inclusion of `L^{p₀} ∩ L^{p₁}` in a space `Lᵖ` that contains it. -/
private def memLpSubmoduleInclusion
    (hincl : ∀ f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁, MemLp f.val p μ) :
    memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁ →ₗ[𝕜] Lp E p μ :=
  LinearMap.codRestrict (Lp.LpSubmodule 𝕜 E p μ)
    ((Lp.LpSubmodule 𝕜 E p₀ μ).subtype ∘ₗ (memLpSubmodule 𝕜 p₁).subtype)
    fun f ↦ Lp.mem_Lp_iff_memLp.2 (hincl f)

/-- The inclusion of `L^{p₀} ∩ L^{p₁}` in `Lᵖ` does not change the underlying function. -/
@[simp]
private theorem coeFn_memLpSubmoduleInclusion
    (hincl : ∀ f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁, MemLp f.val p μ)
    (f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁) :
    ⇑(memLpSubmoduleInclusion hincl f) = ⇑f.val :=
  (rfl)

/-- The range of the inclusion of `L^{p₀} ∩ L^{p₁}` in `Lᵖ` consists of the `Lᵖ` functions that
lie in `L^{p₀}` and in `L^{p₁}`. -/
private theorem range_memLpSubmoduleInclusion
    (hincl : ∀ f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁, MemLp f.val p μ) :
    Set.range (memLpSubmoduleInclusion hincl) = {f : Lp E p μ | MemLp f p₀ μ ∧ MemLp f p₁ μ} := by
  ext f
  refine ⟨?_, fun hf ↦ ⟨⟨hf.1.toLp f, mem_memLpSubmodule.2 (hf.2.ae_eq hf.1.coeFn_toLp.symm)⟩,
    Lp.ext (by rw [coeFn_memLpSubmoduleInclusion]; exact hf.1.coeFn_toLp)⟩⟩
  rintro ⟨g, rfl⟩
  rw [Set.mem_ofPred_eq, coeFn_memLpSubmoduleInclusion]
  exact ⟨Lp.memLp g.val, memLpSubmodule.memLp g⟩

/-- The inclusion of `L^{p₀} ∩ L^{p₁}` in `Lᵖ` has dense range exactly when the `Lᵖ` functions
lying in `L^{p₀}` and in `L^{p₁}` are dense. -/
private theorem denseRange_memLpSubmoduleInclusion_iff [Fact (1 ≤ p)]
    (hincl : ∀ f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁, MemLp f.val p μ) :
    DenseRange (memLpSubmoduleInclusion hincl) ↔
      Dense {f : Lp E p μ | MemLp f p₀ μ ∧ MemLp f p₁ μ} := by
  rw [DenseRange, range_memLpSubmoduleInclusion]

variable (T : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁ →ₗ[𝕜] (β →ₘ[ν] F)) (C : ℝ≥0)
  (hincl : ∀ f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁, MemLp f.val p μ)
  (hT : ∀ f, eLpNorm (T f) q ν ≤ C * eLpNorm f.val p μ)

/-- The operator `T`, with values read in `L^q`. -/
private def memLpSubmoduleToLp [Fact (1 ≤ q)] :
    memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁ →ₗ[𝕜] Lp F q ν :=
  LinearMap.codRestrict (Lp.LpSubmodule 𝕜 F q ν) T fun f ↦ Lp.mem_Lp_iff_memLp.2 <|
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne').2 <|
      (hT f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hincl f).eLpNorm_lt_top)

variable [Fact (1 ≤ q)]

/-- The values of `T`, read in `L^q`, are those of `T`. -/
@[simp]
private theorem coeFn_memLpSubmoduleToLp (f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁) :
    ⇑(memLpSubmoduleToLp T C hincl hT f) = ⇑(T f) :=
  (rfl)

private theorem norm_memLpSubmoduleToLp_le
    (f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁) :
    ‖memLpSubmoduleToLp T C hincl hT f‖ ≤ C * ‖memLpSubmoduleInclusion hincl f‖ :=
  Lp.norm_le_mul_norm_of_eLpNorm_le (.of_eq (coeFn_memLpSubmoduleToLp T C hincl hT f))
    (.of_eq (coeFn_memLpSubmoduleInclusion hincl f)) (hT f)

variable [Fact (1 ≤ p)] [CompleteSpace F]

/-- **Extension of an operator on `L^{p₀} ∩ L^{p₁}`.** Let `T` be a linear map from
`L^{p₀} ∩ L^{p₁}`, a subspace of `Lᵖ`, to almost everywhere classes, with
`‖T f‖_q ≤ C ‖f‖_p`, where `p, q ≥ 1` and `F` is complete. This is a bounded operator `Lᵖ → L^q`
of norm at most `C` (`LinearMap.norm_memLpSubmoduleExtension_apply_le`, and
`LinearMap.opNorm_memLpSubmoduleExtension_le` for the operator norm). If `L^{p₀} ∩ L^{p₁}` is dense
in `Lᵖ`, as it is when `p < ∞` or `p₀ = p₁ = ∞`
(`MeasureTheory.Lp.dense_setOf_memLp_and_memLp`), it agrees with `T` on `L^{p₀} ∩ L^{p₁}`
(`LinearMap.coeFn_memLpSubmoduleExtension_of_ae_eq`) and is the only bounded operator that does
(`LinearMap.eq_memLpSubmoduleExtension`). Otherwise it is zero
(`LinearMap.memLpSubmoduleExtension_eq_zero`). -/
def memLpSubmoduleExtension : Lp E p μ →L[𝕜] Lp F q ν :=
  (memLpSubmoduleToLp T C hincl hT).extendOfBound (memLpSubmoduleInclusion hincl) C
    (norm_memLpSubmoduleToLp_le T C hincl hT)

/-- If `L^{p₀} ∩ L^{p₁}` is dense in `Lᵖ`, then the extension agrees with `T` on it. -/
theorem coeFn_memLpSubmoduleExtension_of_ae_eq
    (hd : Dense {f : Lp E p μ | MemLp f p₀ μ ∧ MemLp f p₁ μ}) {f : Lp E p μ}
    {g : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁} (hfg : f =ᵐ[μ] g.val) :
    T.memLpSubmoduleExtension C hincl hT f =ᵐ[ν] T g := by
  obtain rfl : memLpSubmoduleInclusion hincl g = f :=
    Lp.ext (by rw [coeFn_memLpSubmoduleInclusion]; exact hfg.symm)
  rw [memLpSubmoduleExtension, extendOfBound_apply _ _ _ _
    ((denseRange_memLpSubmoduleInclusion_iff hincl).2 hd), coeFn_memLpSubmoduleToLp]

/-- If `L^{p₀} ∩ L^{p₁}` is dense in `Lᵖ`, then a bounded operator `Lᵖ → L^q` that agrees with `T`
on it is the extension `LinearMap.memLpSubmoduleExtension`. -/
theorem eq_memLpSubmoduleExtension (hd : Dense {f : Lp E p μ | MemLp f p₀ μ ∧ MemLp f p₁ μ})
    {S : Lp E p μ →L[𝕜] Lp F q ν}
    (hS : ∀ (f : Lp E p μ) (g : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁),
      f =ᵐ[μ] g.val → S f =ᵐ[ν] T g) :
    S = T.memLpSubmoduleExtension C hincl hT :=
  (extendOfBound_unique _ _ _ _ ((denseRange_memLpSubmoduleInclusion_iff hincl).2 hd) S
    fun g ↦ Lp.ext <| by
      rw [coeFn_memLpSubmoduleToLp]
      exact hS _ g (.of_eq (coeFn_memLpSubmoduleInclusion hincl g))).symm

/-- If `L^{p₀} ∩ L^{p₁}` is not dense in `Lᵖ`, then the extension is zero. -/
theorem memLpSubmoduleExtension_eq_zero
    (hd : ¬ Dense {f : Lp E p μ | MemLp f p₀ μ ∧ MemLp f p₁ μ}) :
    T.memLpSubmoduleExtension C hincl hT = 0 :=
  extendOfBound_eq_zero_of_not_denseRange _ _ _ _
    (mt (denseRange_memLpSubmoduleInclusion_iff hincl).1 hd)

/-- The extension from `L^{p₀} ∩ L^{p₁}` to `Lᵖ` is bounded by the constant `C` in the bound
`‖T f‖_q ≤ C ‖f‖_p`, whether or not the intersection is dense in `Lᵖ`. -/
theorem norm_memLpSubmoduleExtension_apply_le (f : Lp E p μ) :
    ‖T.memLpSubmoduleExtension C hincl hT f‖ ≤ C * ‖f‖ := by
  by_cases hd : Dense {f : Lp E p μ | MemLp f p₀ μ ∧ MemLp f p₁ μ}
  · exact norm_extendOfBound_apply_le _ _ _ _
      ((denseRange_memLpSubmoduleInclusion_iff hincl).2 hd) f
  · rw [T.memLpSubmoduleExtension_eq_zero C hincl hT hd, zero_apply, norm_zero]
    positivity

end Intersection

/-- The operator norm of the extension from `L^{p₀} ∩ L^{p₁}` to `Lᵖ` is at most the constant `C`
in the bound `‖T f‖_q ≤ C ‖f‖_p`. -/
theorem opNorm_memLpSubmoduleExtension_le {α β 𝕜 E F : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {p₀ p₁ p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (T : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁ →ₗ[𝕜] (β →ₘ[ν] F)) (C : ℝ≥0)
    (hincl : ∀ f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁, MemLp f.val p μ)
    (hT : ∀ f, eLpNorm (T f) q ν ≤ C * eLpNorm f.val p μ) :
    ‖T.memLpSubmoduleExtension C hincl hT‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ C.val_nonneg
    (T.norm_memLpSubmoduleExtension_apply_le C hincl hT)

/-! ### Extending an operator on `L^q` with a strong-type bound -/

section NormedRing

variable {α β 𝕜 E F : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {ν : Measure β} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {p p' q q' : ℝ≥0∞}

variable (p) in
/-- A linear map `T : L^q → L^{q'}`, restricted to `L^q ∩ Lᵖ`, with values read as almost everywhere
classes. -/
def domRestrictMemLp (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) :
    memLpSubmodule 𝕜 (E := E) (p := q) (μ := μ) p →ₗ[𝕜] (β →ₘ[ν] F) :=
  (Lp.LpSubmodule 𝕜 F q' ν).subtype ∘ₗ T ∘ₗ (memLpSubmodule 𝕜 p).subtype

/-- The values of `T.domRestrictMemLp p` are those of `T`. -/
@[simp]
theorem domRestrictMemLp_apply (T : Lp E q μ →ₗ[𝕜] Lp F q' ν)
    (f : memLpSubmodule 𝕜 (E := E) (p := q) (μ := μ) p) :
    T.domRestrictMemLp p f = (T f.val : β →ₘ[ν] F) :=
  (rfl)

variable [CompleteSpace F] [Fact (1 ≤ p)] [Fact (1 ≤ p')]

/-- The continuous `Lᵖ → L^{p'}` extension of a linear map on `L^q` satisfying a strong-type
estimate: the case of `LinearMap.memLpSubmoduleExtension` where one of the two intersected spaces is
`Lᵖ` itself (`LinearMap.strongTypeExtension_eq_memLpSubmoduleExtension`). For `p < ∞`, where
`Lᵖ ∩ L^q` is dense in `Lᵖ`, it agrees with the original map on `Lᵖ ∩ L^q`
(`LinearMap.strongTypeExtension_apply_of_memLp`) and is the only bounded operator that does
(`LinearMap.strongTypeExtension_unique_of_ae`). -/
def strongTypeExtension (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ) :
    Lp E p μ →L[𝕜] Lp F p' ν :=
  (T.domRestrictMemLp p).memLpSubmoduleExtension C memLpSubmodule.memLp
    fun f ↦ by rw [domRestrictMemLp_apply]; exact hT f.val (memLpSubmodule.memLp f)

/-- The strong-type extension of `T` is the extension of its restriction to `L^q ∩ Lᵖ`. Through this
equality the results on `LinearMap.memLpSubmoduleExtension` apply for every `p ≥ 1`. At `p = ∞`
the extension agrees with `T` on `L^q ∩ L^∞` when `q = ∞`, where this intersection is all of
`L^∞`, and it is zero (`LinearMap.memLpSubmoduleExtension_eq_zero`) whenever `L^q ∩ L^∞` is not
dense in `L^∞`. -/
theorem strongTypeExtension_eq_memLpSubmoduleExtension (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ) :
    strongTypeExtension T C hT =
      (T.domRestrictMemLp p).memLpSubmoduleExtension C memLpSubmodule.memLp
        fun f ↦ by rw [domRestrictMemLp_apply]; exact hT f.val (memLpSubmodule.memLp f) :=
  (rfl)

/-- For `p < ∞`, the extension agrees almost everywhere with the original map on every function in
`Lᵖ ∩ L^q`. -/
theorem strongTypeExtension_apply_of_memLp (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ) (hp : p ≠ ∞)
    (f : Lp E q μ) (hf : MemLp f p μ) :
    (strongTypeExtension T C hT (hf.toLp f) : β → F) =ᵐ[ν] T f :=
  (T.domRestrictMemLp p).coeFn_memLpSubmoduleExtension_of_ae_eq C _ _
    (Lp.dense_setOf_memLp_and_memLp (.inl hp))
    (g := ⟨f, mem_memLpSubmodule.2 hf⟩) hf.coeFn_toLp

/-- For `p < ∞`, agreement almost everywhere on every `Lᵖ ∩ L^q` function characterizes the
extension. -/
theorem strongTypeExtension_unique_of_ae (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ) (hp : p ≠ ∞)
    (S : Lp E p μ →L[𝕜] Lp F p' ν)
    (hS : ∀ (f : Lp E q μ) (hf : MemLp f p μ), (S (hf.toLp f) : β → F) =ᵐ[ν] T f) :
    S = strongTypeExtension T C hT :=
  (T.domRestrictMemLp p).eq_memLpSubmoduleExtension C _ _
    (Lp.dense_setOf_memLp_and_memLp (.inl hp)) fun f g hfg ↦ by
    have hg := memLpSubmodule.memLp g
    rw [← Lp.ext (hg.coeFn_toLp.trans hfg.symm), domRestrictMemLp_apply]
    exact hS g.val hg

end NormedRing

/-- The operator norm of the extension is bounded by the strong-type constant. -/
theorem norm_strongTypeExtension_le {α β 𝕜 E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {p p' q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    (T : Lp E q μ →ₗ[𝕜] Lp F q' ν) (C : ℝ≥0)
    (hT : ∀ f : Lp E q μ, MemLp f p μ → eLpNorm (T f) p' ν ≤ C * eLpNorm f p μ) :
    ‖strongTypeExtension T C hT‖ ≤ C :=
  opNorm_memLpSubmoduleExtension_le _ _ _ _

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

/-! ### Operators that agree on the functions lying in every Lebesgue space -/

namespace Continuous

open MeasureTheory Filter
open scoped ENNReal Topology

variable {α β E F : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NormedAddCommGroup E] [NormedAddCommGroup F] {p p' q q' : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]

/-- **Consistency of extensions to different Lebesgue spaces.** Let `T : Lᵖ → L^q` and
`T' : L^{p'} → L^{q'}` be continuous, with `p < ∞`. If they agree on the functions that lie in
every Lebesgue space, then they agree on all of `Lᵖ ∩ L^{p'}`. The exponent `p'` may be infinite,
and the maps need not be linear. -/
theorem ae_eq_of_forall_memLp {T : Lp E p μ → Lp F q ν} {T' : Lp E p' μ → Lp F q' ν}
    (hT : Continuous T) (hT' : Continuous T') (hp : p ≠ ∞)
    (h : ∀ (f : Lp E p μ) (f' : Lp E p' μ), (∀ s, MemLp f s μ) → f =ᵐ[μ] f' → T f =ᵐ[ν] T' f')
    {f : Lp E p μ} {f' : Lp E p' μ} (hf : f =ᵐ[μ] f') : T f =ᵐ[ν] T' f' := by
  obtain ⟨g, hg, hlim⟩ := (Lp.memLp f).exists_memLp_tendsto_eLpNorm_sub
    (zero_lt_one.trans_le Fact.out).ne' hp
  have hgf : Tendsto (fun n ↦ (hg n p).toLp (g n)) atTop (𝓝 f) := by
    simpa only [Lp.toLp_coeFn] using (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g (fun n ↦ hg n p) f
      (Lp.memLp f)).2 (hlim p (Lp.memLp f))
  have hgf' : Tendsto (fun n ↦ (hg n p').toLp (g n)) atTop (𝓝 f') := by
    simpa only [Lp.toLp_coeFn] using (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g (fun n ↦ hg n p') f'
      (Lp.memLp f')).2 ((hlim p' ((Lp.memLp f').ae_eq hf.symm)).congr fun n ↦
        eLpNorm_congr_ae (EventuallyEq.rfl.sub hf))
  -- The images of the common approximations converge in measure to both sides.
  refine tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp ((hT.tendsto f).comp hgf))
    ((tendstoInMeasure_of_tendsto_Lp ((hT'.tendsto f').comp hgf')).congr_left fun n ↦ ?_)
  exact (h _ _ (fun s ↦ (hg n s).ae_eq (hg n p).coeFn_toLp.symm)
    ((hg n p).coeFn_toLp.trans (hg n p').coeFn_toLp.symm)).symm

end Continuous

namespace LinearMap

open MeasureTheory
open scoped ENNReal NNReal

variable {α β 𝕜 E F : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {p₀ p₁ p q r s : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [Fact (1 ≤ s)] [CompleteSpace F]

/-- **Consistency of extensions from `L^{p₀} ∩ L^{p₁}`.** Let `p < ∞` or `p₀ = p₁ = ∞`, and let
`S : Lʳ → Lˢ` be a bounded operator that agrees with `T` on `L^{p₀} ∩ L^{p₁} ∩ Lʳ`. Then `S` agrees
with the extension of `T` to `Lᵖ` on `Lᵖ ∩ Lʳ`. The exponent `r` may be infinite. -/
theorem coeFn_memLpSubmoduleExtension_ae_eq
    (T : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁ →ₗ[𝕜] (β →ₘ[ν] F)) (C : ℝ≥0)
    (hincl : ∀ f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁, MemLp f.val p μ)
    (hT : ∀ f, eLpNorm (T f) q ν ≤ C * eLpNorm f.val p μ) (hp : p ≠ ∞ ∨ p₀ = ∞ ∧ p₁ = ∞)
    {S : Lp E r μ →L[𝕜] Lp F s ν}
    (hS : ∀ (f : Lp E r μ) (g : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁),
      f =ᵐ[μ] g.val → S f =ᵐ[ν] T g) {f : Lp E p μ} {f' : Lp E r μ} (hf : f =ᵐ[μ] f') :
    T.memLpSubmoduleExtension C hincl hT f =ᵐ[ν] S f' := by
  -- The two operators agree on functions in `L^{p₀} ∩ L^{p₁}`.
  have key (f : Lp E p μ) (f' : Lp E r μ) (hf₀ : MemLp f p₀ μ) (hf₁ : MemLp f p₁ μ)
      (hf : f =ᵐ[μ] f') : T.memLpSubmoduleExtension C hincl hT f =ᵐ[ν] S f' := by
    let g : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁ :=
      ⟨hf₀.toLp f, mem_memLpSubmodule.2 (hf₁.ae_eq hf₀.coeFn_toLp.symm)⟩
    have hg : f =ᵐ[μ] g.val := hf₀.coeFn_toLp.symm
    exact (T.coeFn_memLpSubmoduleExtension_of_ae_eq C hincl hT
      (Lp.dense_setOf_memLp_and_memLp hp) hg).trans
      (hS f' g (hf.symm.trans hg)).symm
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain ⟨rfl, rfl⟩ := hp.resolve_left (· rfl)
    exact key f f' (Lp.memLp f) (Lp.memLp f) hf
  · exact (T.memLpSubmoduleExtension C hincl hT).continuous.ae_eq_of_forall_memLp
      S.continuous hp_top (fun f f' hf ↦ key f f' (hf p₀) (hf p₁)) hf

end LinearMap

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
  -- `Lˢ`, so in measure, and bounds on `L^q` norms pass to limits in measure.
  obtain ⟨g, hgr, hgf, hgp⟩ :=
    (Lp.memLp f).exists_simpleFunc_tendsto_eLpNorm_sub_and_eLpNorm hr
  have hgf' : Tendsto (fun n ↦ (hgr n).toLp (g n)) atTop (𝓝 f) := by
    simpa only [Lp.toLp_coeFn] using
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ ⇑(g n)) hgr f (Lp.memLp f)).2 hgf
  have hTf := tendstoInMeasure_of_tendsto_Lp ((hT.tendsto f).comp hgf')
  have hle {b : ℝ≥0∞} (hb : Tendsto (fun n ↦ C * eLpNorm (g n) p μ) atTop (𝓝 b)) :
      eLpNorm (T f) q ν ≤ b :=
    le_of_forall_gt_imp_ge_of_dense fun _ hc ↦
      hTf.eLpNorm_le (.of_forall fun _ ↦ Lp.aestronglyMeasurable _)
        ((hb.eventually_le_const hc).mono fun n ↦ (h _ (hgr n)).trans)
  by_cases hC : eLpNorm f p μ ≠ 0 ∨ C ≠ ∞
  · exact hle (ENNReal.Tendsto.const_mul (hgp p) hC)
  -- Otherwise `C = ∞` and `‖f‖_p = 0`, where multiplication by `C` is not continuous.
  obtain ⟨h0, rfl⟩ : eLpNorm f p μ = 0 ∧ C = ∞ := by simpa [not_or] using hC
  rw [h0, mul_zero]
  rcases eq_or_ne p 0 with rfl | hp0
  · -- For `p = 0` every `‖gₙ‖_p` vanishes.
    refine hle (tendsto_const_nhds.congr fun n ↦ ?_)
    rw [eLpNorm_exponent_zero (g n).aestronglyMeasurable, mul_zero]
  · -- For `p ≠ 0` the function `f` vanishes, and the bound is the one for the simple function `0`.
    have hg : MemLp (⇑(0 : SimpleFunc α E)) r μ := by simp
    have hf0 : f = hg.toLp _ :=
      Lp.ext (((eLpNorm_eq_zero_iff hp0).1 h0).trans hg.coeFn_toLp.symm)
    exact (congrArg (fun f ↦ eLpNorm (T f) q ν) hf0).trans_le ((h 0 hg).trans (by simp))

end Continuous

namespace LinearMap

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {α β 𝕜 E F : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {p₀ p₁ p q r s : ℝ≥0∞}

/-- Let `T` be a linear map from `L^{p₀} ∩ L^{p₁}` to almost everywhere classes, with
`‖T f‖_s ≤ M ‖f‖_r` for some `r < ∞` and `s ≠ 0`. Then a bound `‖T u‖_q ≤ C ‖g‖_p` for the
classes `u` of simple functions `g` with support of finite measure passes to every
`f ∈ L^{p₀} ∩ L^{p₁}` that lies in `Lʳ`, for any exponents `p` and `q`. -/
theorem eLpNorm_apply_le_of_forall_simpleFunc
    (T : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁ →ₗ[𝕜] (β →ₘ[ν] F)) (hr : r ≠ ∞)
    (hs : s ≠ 0) {M C : ℝ≥0} (hT : ∀ f, eLpNorm (T f) s ν ≤ M * eLpNorm f.val r μ)
    (h : ∀ (g : SimpleFunc α E) (u : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁),
      μ (Function.support g) ≠ ∞ → u.val =ᵐ[μ] g → eLpNorm (T u) q ν ≤ C * eLpNorm g p μ)
    {f : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁} (hf : MemLp f.val r μ) :
    eLpNorm (T f) q ν ≤ C * eLpNorm f.val p μ := by
  obtain ⟨g, hg, hgf, hgp⟩ := hf.exists_simpleFunc_tendsto_eLpNorm_sub_and_eLpNorm hr
  have hμg (n : ℕ) : μ (Function.support (g n)) ≠ ∞ :=
    ((g n).measure_support_lt_top_of_memLp (hg n) hr).ne
  have hmem (n : ℕ) (t : ℝ≥0∞) : MemLp (g n) t μ :=
    SimpleFunc.memLp_of_support_subset subset_rfl (hμg n)
  let u (n : ℕ) : memLpSubmodule 𝕜 (E := E) (p := p₀) (μ := μ) p₁ :=
    ⟨(hmem n p₀).toLp _, mem_memLpSubmodule.2 ((hmem n p₁).ae_eq (hmem n p₀).coeFn_toLp.symm)⟩
  have hu (n : ℕ) : (u n).val =ᵐ[μ] g n := (hmem n p₀).coeFn_toLp
  -- By the bound from `Lʳ` to `Lˢ`, `T uₙ → T f` in `Lˢ`.
  have hlim : Tendsto (fun n ↦ eLpNorm (⇑(T (u n)) - ⇑(T f)) s ν) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul (a := (M : ℝ≥0∞)) hgf (Or.inr ENNReal.coe_ne_top))
      (fun _ ↦ zero_le) fun n ↦ ?_
    calc eLpNorm (⇑(T (u n)) - ⇑(T f)) s ν = eLpNorm (T (u n - f)) s ν := by
          rw [map_sub, eLpNorm_congr_ae (AEEqFun.coeFn_sub _ _)]
      _ ≤ M * eLpNorm (u n - f).val r μ := hT _
      _ = M * eLpNorm (⇑(g n) - ⇑f.val) r μ := by
          rw [Submodule.coe_sub, eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((hu n).sub .rfl))]
  have hb := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (hgp p) (.inr ENNReal.coe_ne_top)
  exact le_of_forall_gt_imp_ge_of_dense fun _ hc ↦
    (tendstoInMeasure_of_tendsto_eLpNorm hs hlim).eLpNorm_le
      (.of_forall fun _ ↦ AEEqFun.aestronglyMeasurable _)
      ((hb.eventually_le_const hc).mono fun n ↦ (h _ _ (hμg n) (hu n)).trans)

end LinearMap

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
