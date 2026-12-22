/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Iterated
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Analysis.Normed.Module.Multilinear.Basic

/-!
# Composition with linear maps in bounded Hölder spaces

Precomposition by a continuous linear map acts boundedly on `CkHolderSpace`. The derivative
of order `i` is pulled back in all `i` arguments, and the top Hölder seminorm acquires the
additional factor `‖e‖^α`. The Hölder part needs no bounds on `f`: precomposing any `Cᵏ` map
whose `k`-th derivative is `α`-Hölder with constant `C` gives one whose `k`-th derivative is
`α`-Hölder with constant `‖e‖^k C ‖e‖^α`
(`ContinuousLinearMap.holderWith_iteratedFDeriv_comp_right`). Invertible linear coordinate
changes therefore give continuous linear equivalences, and linear isometric equivalences induce
linear isometric equivalences.
These maps transport spatial initial data together with parabolic changes of coordinates.

Postcomposition by a continuous linear map `g : F →L[ℝ] G` of the values also acts boundedly
(`TauCeti.CkHolderSpace.compLeftL`), with operator norm at most `‖g‖`: every derivative of `g ∘ f`
is `g` applied to the corresponding derivative of `f`. For instance, the real part of a
complex-valued bounded `C^{k,α}` map is a real-valued one. The same holds locally: on an open set,
postcomposition by `T` multiplies the Hölder constant of the top derivative by `‖T‖`
(`ContinuousLinearMap.holderOnWith_iteratedFDeriv_comp_left`), and this also holds on a set that
need not be open, at each point of which the map is `Cⁿ`
(`ContinuousLinearMap.holderOnWith_iteratedFDeriv_comp_left_of_contDiffAt`), for derivatives
within a set with unique derivatives
(`ContinuousLinearMap.holderOnWith_iteratedFDerivWithin_comp_left`), and for finite sums
`x ↦ ∑ₗ A l (g l x)` on such a set (`TauCeti.holderOnWith_iteratedFDeriv_sum_comp_left`), in
particular for combinations `x ↦ ∑ₗ g l x • v l` of fixed vectors
(`TauCeti.holderOnWith_iteratedFDeriv_sum_smul_const`). Bounds in norm and Hölder bounds of the
components `g l` combine into such bounds for the sum
(`TauCeti.norm_iteratedFDeriv_le_and_holderOnWith_sum_comp_left`), which assembles a map with
finite-dimensional values from its coordinates in a basis.

Precomposition also keeps a Hölder bound on a derivative field within a set with unique derivatives
(`ContinuousLinearMap.holderOnWith_iteratedFDerivWithin_comp_right`), and a map of the first factor
keeps its Hölder constant as a map on a product `s ×ˢ t` of sets with unique derivatives
(`TauCeti.holderOnWith_iteratedFDerivWithin_comp_fst`).

The constructions use Mathlib's `ContinuousLinearMap.iteratedFDeriv_comp_right`,
`ContinuousMultilinearMap.compContinuousLinearMapL`,
`ContinuousLinearMap.iteratedFDeriv_comp_left` and
`ContinuousLinearMap.compContinuousMultilinearMapL`.
-/

public section
noncomputable section

/-- Composing on the right with a continuous linear map `e` keeps a global Hölder bound on the
`k`-th derivative field of a `Cᵏ` map, multiplying its constant by `‖e‖ ^ k ‖e‖ ^ α`: the
`k`-th derivative of `f ∘ e` at `x` is that of `f` at `e x` pulled back by `e` in each of its `k`
arguments, an operation of norm at most `‖e‖ ^ k`, and `e` is `‖e‖`-Lipschitz. -/
theorem ContinuousLinearMap.holderWith_iteratedFDeriv_comp_right {𝕜 X Y Z : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (e : X →L[𝕜] Y) {f : Y → Z}
    {k : ℕ} {C α : NNReal} (hf : ContDiff 𝕜 k f) (h : HolderWith C α (iteratedFDeriv 𝕜 k f)) :
    HolderWith (‖e‖₊ ^ k * C * ‖e‖₊ ^ (α : ℝ)) α (iteratedFDeriv 𝕜 k (f ∘ e)) := by
  set L := ContinuousMultilinearMap.compContinuousLinearMapL (F := Z) (fun _ : Fin k ↦ e)
  have hL : ‖L‖₊ ≤ ‖e‖₊ ^ k := by
    apply NNReal.coe_le_coe.mp
    simpa using ContinuousMultilinearMap.norm_compContinuousLinearMapL_le Z (fun _ : Fin k ↦ e)
  have hLf := L.lipschitzWith.holderWith.comp (h.comp e.lipschitzWith.holderWith)
  simp only [mul_one, one_mul] at hLf
  have heq : iteratedFDeriv 𝕜 k (f ∘ e) = fun x ↦ L (iteratedFDeriv 𝕜 k f (e x)) :=
    funext fun x ↦ e.iteratedFDeriv_comp_right hf x le_rfl
  rw [heq]
  convert hLf.mono (mul_le_mul_of_nonneg_right hL (by positivity)) using 1
  · simp [mul_assoc]
  · rfl

/-- Composing on the left with a continuous linear map `T` keeps a Hölder bound on the top
derivative field over a set `s` at each point of which `f` is `Cⁿ`, multiplying its constant by
`‖T‖`: on `s`, the top derivative of `T ∘ f` is that of `f` followed by `A ↦ T ∘ A`, an operator
of norm at most `‖T‖`. The set `s` need not be open, e.g. a closed half-disc inside an open set
on which `f` is `Cⁿ`. -/
theorem ContinuousLinearMap.holderOnWith_iteratedFDeriv_comp_left_of_contDiffAt {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : Y →L[ℝ] Z) {f : X → Y} {s : Set X} {n : ℕ}
    {C α : NNReal} (hf : ∀ z ∈ s, ContDiffAt ℝ n f z)
    (h : HolderOnWith C α (iteratedFDeriv ℝ n f) s) :
    HolderOnWith (‖T‖₊ * C) α (iteratedFDeriv ℝ n fun x ↦ T (f x)) s := by
  set L := compContinuousMultilinearMapL ℝ (fun _ : Fin n ↦ X) Y Z T
  have hL : ‖L‖₊ ≤ ‖T‖₊ := NNReal.coe_le_coe.mp T.norm_compContinuousMultilinearMapL_le
  have hLf := L.lipschitzWith.holderWith.comp_holderOnWith h
  simp only [NNReal.coe_one, NNReal.rpow_one, one_mul] at hLf
  have hd (z : X) (hz : z ∈ s) : iteratedFDeriv ℝ n (fun x ↦ T (f x)) z =
      L (iteratedFDeriv ℝ n f z) := by
    rw [compContinuousMultilinearMapL_apply]
    exact T.iteratedFDeriv_comp_left (hf z hz) le_rfl
  intro x hx y hy
  rw [hd x hx, hd y hy]
  exact hLf.mono_const (mul_le_mul_of_nonneg_right hL zero_le) x hx y hy

/-- Composing on the left with a continuous linear map `T` keeps a Hölder bound on the top
derivative field over an open set, multiplying its constant by `‖T‖`: on the set, the top
derivative of `T ∘ f` is that of `f` followed by `A ↦ T ∘ A`, an operator of norm at most `‖T‖`. -/
theorem ContinuousLinearMap.holderOnWith_iteratedFDeriv_comp_left {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : Y →L[ℝ] Z) {f : X → Y} {s : Set X} {n : ℕ}
    {C α : NNReal} (hs : IsOpen s) (hf : ContDiffOn ℝ n f s)
    (h : HolderOnWith C α (iteratedFDeriv ℝ n f) s) :
    HolderOnWith (‖T‖₊ * C) α (iteratedFDeriv ℝ n fun x ↦ T (f x)) s :=
  T.holderOnWith_iteratedFDeriv_comp_left_of_contDiffAt
    (fun _ hz ↦ hf.contDiffAt (hs.mem_nhds hz)) h

/-- Composing on the left with a continuous linear map `T` keeps a Hölder bound on the derivative
field within a set `s` with unique derivatives on which `f` is `Cⁿ`, multiplying its constant by
`‖T‖`. The set need not be open, e.g. a relative ball of a model with corners. -/
theorem ContinuousLinearMap.holderOnWith_iteratedFDerivWithin_comp_left {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : Y →L[ℝ] Z) {f : X → Y} {s : Set X} {n : ℕ}
    {C α : NNReal} (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ n f s)
    (h : HolderOnWith C α (iteratedFDerivWithin ℝ n f s) s) :
    HolderOnWith (‖T‖₊ * C) α (iteratedFDerivWithin ℝ n (fun x ↦ T (f x)) s) s := by
  set L := compContinuousMultilinearMapL ℝ (fun _ : Fin n ↦ X) Y Z T
  have hL : ‖L‖₊ ≤ ‖T‖₊ := NNReal.coe_le_coe.mp T.norm_compContinuousMultilinearMapL_le
  refine ((L.lipschitzWith.comp_holderOnWith h).mono_const
    (mul_le_mul_of_nonneg_right hL zero_le)).congr fun x hx ↦ ?_
  exact (T.iteratedFDerivWithin_comp_left (hf x hx) hs hx le_rfl).symm

/-- Composing on the right with a continuous linear map `e` keeps a Hölder bound on the derivative
field within a set `s` with unique derivatives, on the preimage `e ⁻¹' s`, multiplying its constant
by `‖e‖ ^ k ‖e‖ ^ α`. This is the within-set form of
`ContinuousLinearMap.holderWith_iteratedFDeriv_comp_right`. -/
theorem ContinuousLinearMap.holderOnWith_iteratedFDerivWithin_comp_right {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (e : X →L[ℝ] Y) {f : Y → Z} {s : Set Y} {k : ℕ}
    {C α : NNReal} (hs : UniqueDiffOn ℝ s) (hs' : UniqueDiffOn ℝ (e ⁻¹' s))
    (hf : ContDiffOn ℝ k f s) (h : HolderOnWith C α (iteratedFDerivWithin ℝ k f s) s) :
    HolderOnWith (‖e‖₊ ^ k * C * ‖e‖₊ ^ (α : ℝ)) α (iteratedFDerivWithin ℝ k (f ∘ e) (e ⁻¹' s))
      (e ⁻¹' s) := by
  set L := ContinuousMultilinearMap.compContinuousLinearMapL (F := Z) (fun _ : Fin k ↦ e)
  have hL : ‖L‖₊ ≤ ‖e‖₊ ^ k := by
    apply NNReal.coe_le_coe.mp
    simpa using ContinuousMultilinearMap.norm_compContinuousLinearMapL_le Z (fun _ : Fin k ↦ e)
  have hLf := L.lipschitzWith.comp_holderOnWith
    (h.comp (e.lipschitzWith.holderWith.holderOnWith (e ⁻¹' s)) fun _ hx ↦ hx)
  simp only [mul_one] at hLf
  refine (hLf.mono_const ?_).congr fun x hx ↦
    (e.iteratedFDerivWithin_comp_right hf hs hs' hx le_rfl).symm
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hL zero_le

namespace TauCeti

/-- A map of the first factor keeps the Hölder bound of its derivative field within `s`, with the
same constant, as a map on `s ×ˢ t` for `t` with unique derivatives: the derivative of
`p ↦ f p.1` within `s ×ˢ t` is that of `f` within `s`, pulled back by the first projection, which
has norm at most one. -/
theorem holderOnWith_iteratedFDerivWithin_comp_fst {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {f : X → Z} {s : Set X} {t : Set Y} {k : ℕ} {C α : NNReal}
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hf : ContDiffOn ℝ k f s)
    (h : HolderOnWith C α (iteratedFDerivWithin ℝ k f s) s) :
    HolderOnWith C α (iteratedFDerivWithin ℝ k (fun p : X × Y ↦ f p.1) (s ×ˢ t)) (s ×ˢ t) := by
  set e := ContinuousLinearMap.fst ℝ X Y
  have hs' : UniqueDiffOn ℝ (e ⁻¹' s) := by
    simpa [e, ← Set.prod_univ] using hs.prod uniqueDiffOn_univ
  have hst : s ×ˢ t ⊆ e ⁻¹' s := fun _ hp ↦ hp.1
  have he : ‖e‖₊ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ X Y
  refine (((e.holderOnWith_iteratedFDerivWithin_comp_right hs hs' hf h).mono hst).mono_const
    ?_).congr fun p hp ↦ ?_
  · calc ‖e‖₊ ^ k * C * ‖e‖₊ ^ (α : ℝ) ≤ 1 * C * 1 := by
          gcongr <;> [exact pow_le_one₀ zero_le he; exact NNReal.rpow_le_one he α.coe_nonneg]
      _ = C := by ring
  · exact (iteratedFDerivWithin_subset hst (hs.prod ht) hs' (hf.comp_continuousLinearMap e)
      hp).symm

/-- **Hölder bounds for finite sums of postcompositions, on any set.** If each `g l` is `Cⁿ` at
every point of `s` and its `n`-th derivative is `α`-Hölder on `s` with constant `C l`, then the
`n`-th derivative of `x ↦ ∑ₗ A l (g l x)` is `α`-Hölder on `s` with constant `∑ₗ ‖A l‖ C l`. The
set `s` need not be open, e.g. a closed half-disc inside an open set on which each `g l` is
`Cⁿ`. -/
theorem holderOnWith_iteratedFDeriv_sum_comp_left {ι X Y Z : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : ι → Y →L[ℝ] Z) {g : ι → X → Y} {s : Set X}
    {n : ℕ} {α : NNReal} {C : ι → NNReal} (hg : ∀ l, ∀ z ∈ s, ContDiffAt ℝ n (g l) z)
    (h : ∀ l, HolderOnWith (C l) α (iteratedFDeriv ℝ n (g l)) s) :
    HolderOnWith (∑ l, ‖A l‖₊ * C l) α (iteratedFDeriv ℝ n fun x ↦ ∑ l, A l (g l x)) s :=
  (HolderOnWith.sum (s := Finset.univ) fun l _ ↦
    (A l).holderOnWith_iteratedFDeriv_comp_left_of_contDiffAt (hg l) (h l)).congr fun z hz ↦
      (iteratedFDeriv_fun_sum_apply (f := fun l x ↦ A l (g l x)) fun l _ ↦
        (A l).contDiff.contDiffAt.comp z (hg l z hz)).symm

/-- **Hölder bounds for combinations of fixed vectors, on any set.** If each scalar function
`g l` is `Cⁿ` at every point of `s` and its `n`-th derivative is `α`-Hölder on `s` with constant
`C l`, then the `n`-th derivative of `x ↦ ∑ₗ g l x • v l` is `α`-Hölder on `s` with constant
`∑ₗ ‖v l‖ C l`. This is `TauCeti.holderOnWith_iteratedFDeriv_sum_comp_left` for
`A l t = t • v l`. -/
theorem holderOnWith_iteratedFDeriv_sum_smul_const {ι X Y : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : ι → Y) {g : ι → X → ℝ} {s : Set X} {n : ℕ} {α : NNReal} {C : ι → NNReal}
    (hg : ∀ l, ∀ z ∈ s, ContDiffAt ℝ n (g l) z)
    (h : ∀ l, HolderOnWith (C l) α (iteratedFDeriv ℝ n (g l)) s) :
    HolderOnWith (∑ l, ‖v l‖₊ * C l) α (iteratedFDeriv ℝ n fun x ↦ ∑ l, g l x • v l) s := by
  simpa only [ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.nnNorm_toSpanSingleton] using
    holderOnWith_iteratedFDeriv_sum_comp_left
      (fun l ↦ ContinuousLinearMap.toSpanSingleton ℝ (v l)) hg h

/-- **Assembling `Cⁿ` and Hölder bounds of finitely many components.** Let each `g l` be `Cⁿ` at
every point of a set `s`, with `n`-th derivative bounded in norm by `K c l` and `α`-Hölder on `s`
with constant `K c l`. Then the `n`-th derivative of `x ↦ ∑ₗ A l (g l x)` is bounded in norm by
`(∑ₗ ‖A l‖) K ∑ₗ c l` and `α`-Hölder on `s` with that constant. For the coordinates `g l` of a map
in a finite basis `b` and `A l t = t • b l`, this turns coordinatewise bounds into bounds for the
map. -/
theorem norm_iteratedFDeriv_le_and_holderOnWith_sum_comp_left {ι X Y Z : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : ι → Y →L[ℝ] Z) {g : ι → X → Y} {s : Set X}
    {n : ℕ} {α K : NNReal} {c : ι → NNReal} (hg : ∀ l, ∀ z ∈ s, ContDiffAt ℝ n (g l) z)
    (hb : ∀ l, (∀ z ∈ s, ‖iteratedFDeriv ℝ n (g l) z‖ ≤ K * c l) ∧
      HolderOnWith (K * c l) α (iteratedFDeriv ℝ n (g l)) s) :
    (∀ z ∈ s, ‖iteratedFDeriv ℝ n (fun x ↦ ∑ l, A l (g l x)) z‖ ≤
        ((∑ l, ‖A l‖₊) * K * ∑ l, c l : NNReal)) ∧
      HolderOnWith ((∑ l, ‖A l‖₊) * K * ∑ l, c l) α
        (iteratedFDeriv ℝ n fun x ↦ ∑ l, A l (g l x)) s := by
  have hc (l : ι) : c l ≤ ∑ l', c l' :=
    Finset.single_le_sum (f := c) (fun _ _ ↦ zero_le) (Finset.mem_univ l)
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · refine (norm_iteratedFDeriv_sum_comp_left_le Finset.univ A fun l _ ↦ hg l z hz).trans ?_
    calc
      _ ≤ ∑ l, ‖A l‖ * (K * ∑ l', (c l' : ℝ)) :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
          (((hb l).1 z hz).trans (by
            gcongr
            exact_mod_cast hc l)) (norm_nonneg _)
      _ = _ := by
        rw [← Finset.sum_mul]
        push_cast
        ring
  · have hC : ∑ l, ‖A l‖₊ * (K * ∑ l', c l') = (∑ l, ‖A l‖₊) * K * ∑ l, c l := by
      rw [← Finset.sum_mul]
      ring
    rw [← hC]
    exact holderOnWith_iteratedFDeriv_sum_comp_left A hg
      fun l ↦ (hb l).2.mono_const (mul_le_mul' le_rfl (hc l))

end TauCeti

namespace TauCeti.CkHolderSpace

open scoped NNReal BoundedContinuousFunction

variable {k : ℕ} {α : ℝ≥0} {E E' E'' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section compLinear

/-- Precomposition of a bounded `C^{k,α}` function by a continuous linear map. -/
private def compLinear (e : E →L[ℝ] E') (f : CkHolderSpace k α E' F) : CkHolderSpace k α E F :=
  ofContDiff (f ∘ e) (f.contDiff.comp e.contDiff)
    (fun i hi ↦ ⟨‖f.iteratedFDeriv ⟨i, by omega⟩‖ * ‖e‖ ^ i, fun x ↦ by
      refine (e.norm_iteratedFDeriv_comp_right_le f.contDiff x (by exact_mod_cast hi)).trans ?_
      gcongr
      rw [iteratedFDeriv_eq f ⟨i, by omega⟩]
      exact BoundedContinuousFunction.norm_coe_le_norm _ _⟩)
    (e.holderWith_iteratedFDeriv_comp_right f.contDiff
      f.memHolder_iteratedFDeriv.holderWith).memHolder

@[simp]
private theorem compLinear_apply (e : E →L[ℝ] E') (f : CkHolderSpace k α E' F) (x : E) :
    compLinear e f x = f (e x) := by
  simp [compLinear]

@[simp]
private theorem coe_compLinear (e : E →L[ℝ] E') (f : CkHolderSpace k α E' F) :
    ⇑(compLinear e f) = f ∘ e :=
  funext (compLinear_apply e f)

private theorem iteratedFDeriv_compLinear (e : E →L[ℝ] E') (f : CkHolderSpace k α E' F)
    (i : Fin (k + 1)) (x : E) :
    (compLinear e f).iteratedFDeriv i x =
      (f.iteratedFDeriv i (e x)).compContinuousLinearMap (fun _ ↦ e) := by
  rw [← iteratedFDeriv_eq, ← iteratedFDeriv_eq]
  rw [coe_compLinear]
  exact e.iteratedFDeriv_comp_right f.contDiff x (by exact_mod_cast Nat.le_of_lt_succ i.isLt)

/-- A linear change of coordinates multiplies the norm by at most
`max(1, ‖e‖)^k max(1, ‖e‖^α)`. -/
private theorem norm_compLinear_le (e : E →L[ℝ] E') (f : CkHolderSpace k α E' F) :
    ‖compLinear e f‖ ≤ (max 1 ‖e‖) ^ k * max 1 (‖e‖ ^ (α : ℝ)) * ‖f‖ := by
  let C := (max 1 ‖e‖) ^ k * max 1 (‖e‖ ^ (α : ℝ))
  have hpow (i : Fin (k + 1)) : ‖e‖ ^ (i : ℕ) ≤ C := by
    calc
      ‖e‖ ^ (i : ℕ) ≤ (max 1 ‖e‖) ^ (i : ℕ) := by gcongr; exact le_max_right _ _
      _ ≤ (max 1 ‖e‖) ^ k := pow_le_pow_right₀ (le_max_left _ _) (by omega)
      _ ≤ C := le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  have hfield (i : Fin (k + 1)) :
      ‖(compLinear e f).iteratedFDeriv i‖ ≤ C * ‖f.iteratedFDeriv i‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
    rw [← iteratedFDeriv_eq, coe_compLinear]
    refine (e.norm_iteratedFDeriv_comp_right_le f.contDiff x
      (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).trans ?_
    rw [iteratedFDeriv_eq f i]
    calc
      _ ≤ ‖f.iteratedFDeriv i‖ * C := mul_le_mul
        (BoundedContinuousFunction.norm_coe_le_norm _ _) (hpow i) (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have htop : (nnHolderNorm α (_root_.iteratedFDeriv ℝ k (compLinear e f)) : ℝ) ≤
      C * nnHolderNorm α (_root_.iteratedFDeriv ℝ k f) := by
    rw [coe_compLinear]
    have h := (e.holderWith_iteratedFDeriv_comp_right f.contDiff
      f.memHolder_iteratedFDeriv.holderWith).nnholderNorm_le
    have hk : ‖e‖ ^ k ≤ (max 1 ‖e‖) ^ k := by gcongr; exact le_max_right _ _
    have he' : ‖e‖ ^ k * ‖e‖ ^ (α : ℝ) ≤ C :=
      mul_le_mul hk (le_max_right _ _) (by positivity) (by positivity)
    have h' : (nnHolderNorm α (_root_.iteratedFDeriv ℝ k (f ∘ e)) : ℝ) ≤
        ‖e‖ ^ k * nnHolderNorm α (_root_.iteratedFDeriv ℝ k f) * ‖e‖ ^ (α : ℝ) := by
      exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_right he'
      (NNReal.coe_nonneg (nnHolderNorm α (_root_.iteratedFDeriv ℝ k f)))
    exact h'.trans (by nlinarith only [hmul])
  rw [norm_eq, norm_eq, mul_add, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun i _ ↦ hfield i) htop

/-- Precomposition by a continuous linear map as a bounded linear operator. -/
def compLinearL (e : E →L[ℝ] E') : CkHolderSpace k α E' F →L[ℝ] CkHolderSpace k α E F :=
  LinearMap.mkContinuous
    { toFun := compLinear e
      map_add' f g := ext fun x ↦ by simp [coe_add]
      map_smul' c f := ext fun x ↦ by simp [coe_smul] }
    _ (norm_compLinear_le e)

private theorem compLinearL_eq_compLinear (e : E →L[ℝ] E') (f : CkHolderSpace k α E' F) :
    compLinearL e f = compLinear e f :=
  (rfl)

@[simp]
theorem compLinearL_apply (e : E →L[ℝ] E') (f : CkHolderSpace k α E' F) (x : E) :
    compLinearL e f x = f (e x) := by
  rw [compLinearL_eq_compLinear, compLinear_apply]

@[simp]
theorem coe_compLinearL (e : E →L[ℝ] E') (f : CkHolderSpace k α E' F) :
    ⇑(compLinearL e f) = f ∘ e :=
  funext (compLinearL_apply e f)

/-- The exact pullback formula for every recorded derivative field. -/
@[simp]
theorem iteratedFDeriv_compLinearL (e : E →L[ℝ] E') (f : CkHolderSpace k α E' F)
    (i : Fin (k + 1)) (x : E) :
    (compLinearL e f).iteratedFDeriv i x =
      (f.iteratedFDeriv i (e x)).compContinuousLinearMap (fun _ ↦ e) := by
  rw [compLinearL_eq_compLinear, iteratedFDeriv_compLinear]

/-- The operator norm bound for linear precomposition. -/
theorem norm_compLinearL_le (e : E →L[ℝ] E') :
    ‖compLinearL (k := k) (α := α) (F := F) e‖ ≤
      (max 1 ‖e‖) ^ k * max 1 (‖e‖ ^ (α : ℝ)) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_compLinear_le e)

/-- Linear precomposition by a contraction (`‖e‖ ≤ 1`) has operator norm at most `1`. -/
theorem norm_compLinearL_le_one {e : E →L[ℝ] E'} (he : ‖e‖ ≤ 1) :
    ‖compLinearL (k := k) (α := α) (F := F) e‖ ≤ 1 := by
  refine (norm_compLinearL_le (k := k) (α := α) (F := F) e).trans ?_
  have h1 : max 1 ‖e‖ ≤ 1 := max_le le_rfl he
  have h2 : max 1 (‖e‖ ^ (α : ℝ)) ≤ 1 :=
    max_le le_rfl ((Real.rpow_le_rpow (norm_nonneg _) he (NNReal.coe_nonneg α)).trans
      (by rw [Real.one_rpow]))
  calc (max 1 ‖e‖) ^ k * max 1 (‖e‖ ^ (α : ℝ))
      ≤ 1 ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) h1 k) h2
        (by positivity) (by positivity)
    _ = 1 := by simp

/-- Precomposing a `C^{k,α}` function with a linear map of norm at most `1` does not increase its
norm. -/
theorem norm_compLinearL_apply_le_of_norm_le_one {e : E →L[ℝ] E'} (he : ‖e‖ ≤ 1)
    (f : CkHolderSpace k α E' F) :
    ‖compLinearL e f‖ ≤ ‖f‖ :=
  ((compLinearL e).le_of_opNorm_le (norm_compLinearL_le_one he) f).trans_eq (one_mul _)

@[simp]
theorem compLinearL_id (f : CkHolderSpace k α E F) : compLinearL (.id ℝ E) f = f :=
  ext fun _ ↦ by simp

@[simp]
theorem compLinearL_compLinearL (e : E →L[ℝ] E') (e' : E' →L[ℝ] E'')
    (f : CkHolderSpace k α E'' F) :
    compLinearL e (compLinearL e' f) = compLinearL (e'.comp e) f :=
  ext fun _ ↦ by simp

/-- Invertible linear coordinate changes on bounded `C^{k,α}` functions. -/
def compLinearCLE (e : E ≃L[ℝ] E') : CkHolderSpace k α E' F ≃L[ℝ] CkHolderSpace k α E F :=
  { compLinearL (k := k) (α := α) (F := F) (e : E →L[ℝ] E') with
    invFun := compLinearL (e.symm : E' →L[ℝ] E)
    left_inv f := ext fun x ↦ by simp
    right_inv f := ext fun x ↦ by simp
    continuous_toFun := (compLinearL (e : E →L[ℝ] E')).continuous
    continuous_invFun := (compLinearL (e.symm : E' →L[ℝ] E)).continuous }

@[simp]
theorem compLinearCLE_apply (e : E ≃L[ℝ] E') (f : CkHolderSpace k α E' F) :
    compLinearCLE e f = compLinearL (e : E →L[ℝ] E') f :=
  (rfl)

@[simp]
theorem compLinearCLE_symm_apply (e : E ≃L[ℝ] E') (f : CkHolderSpace k α E F) :
    (compLinearCLE e).symm f = compLinearL (e.symm : E' →L[ℝ] E) f :=
  (rfl)

/-- Isometric linear coordinate changes on bounded `C^{k,α}` functions, as a linear isometric
equivalence. -/
def compLinearLIE (e : E ≃ₗᵢ[ℝ] E') : CkHolderSpace k α E' F ≃ₗᵢ[ℝ] CkHolderSpace k α E F :=
  LinearIsometryEquiv.ofBounds
    (compLinearCLE e.toContinuousLinearEquiv).toLinearEquiv
    (norm_compLinearL_apply_le_of_norm_le_one e.toLinearIsometry.norm_toContinuousLinearMap_le)
    (norm_compLinearL_apply_le_of_norm_le_one
      e.symm.toLinearIsometry.norm_toContinuousLinearMap_le)

/-- Applying `compLinearLIE` agrees with `compLinearL` on the underlying continuous linear map. -/
@[simp]
theorem compLinearLIE_apply (e : E ≃ₗᵢ[ℝ] E') (f : CkHolderSpace k α E' F) :
    compLinearLIE e f = compLinearL e.toLinearIsometry.toContinuousLinearMap f :=
  (rfl)

/-- The inverse of `compLinearLIE e` is `compLinearLIE e.symm`. -/
@[simp]
theorem compLinearLIE_symm (e : E ≃ₗᵢ[ℝ] E') :
    (compLinearLIE (k := k) (α := α) (F := F) e).symm = compLinearLIE e.symm := by
  ext f x
  rfl

end compLinear

section compLeft

variable {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']

private theorem iteratedFDeriv_comp_left (g : F →L[ℝ] G) (f : CkHolderSpace k α E F) {i : ℕ}
    (hi : i ≤ k) (x : E) :
    _root_.iteratedFDeriv ℝ i (g ∘ f) x =
      g.compContinuousMultilinearMap (_root_.iteratedFDeriv ℝ i f x) :=
  g.iteratedFDeriv_comp_left f.contDiff.contDiffAt (by exact_mod_cast hi)

private theorem holderWith_iteratedFDeriv_comp_left (g : F →L[ℝ] G)
    (f : CkHolderSpace k α E F) :
    HolderWith (‖g‖₊ * nnHolderNorm α (_root_.iteratedFDeriv ℝ k f)) α
      (_root_.iteratedFDeriv ℝ k (g ∘ f)) :=
  holderOnWith_univ.mp (g.holderOnWith_iteratedFDeriv_comp_left isOpen_univ
    f.contDiff.contDiffOn (holderOnWith_univ.mpr f.memHolder_iteratedFDeriv.holderWith))

/-- Postcomposition of a bounded `C^{k,α}` map with a continuous linear map. -/
private def compLeft (g : F →L[ℝ] G) (f : CkHolderSpace k α E F) : CkHolderSpace k α E G :=
  ofContDiff (g ∘ f) (g.contDiff.comp f.contDiff)
    (fun i hi ↦ ⟨‖g‖ * ‖f‖, fun x ↦ by
      rw [iteratedFDeriv_comp_left g f hi x]
      exact (g.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul_of_nonneg_left (f.norm_iteratedFDeriv_apply_le hi x) (norm_nonneg g))⟩)
    (holderWith_iteratedFDeriv_comp_left g f).memHolder

private theorem coe_compLeft (g : F →L[ℝ] G) (f : CkHolderSpace k α E F) :
    ⇑(compLeft g f) = g ∘ f := by
  simp [compLeft]

/-- Postcomposition with `g` multiplies the norm by at most `‖g‖`. -/
private theorem norm_compLeft_le (g : F →L[ℝ] G) (f : CkHolderSpace k α E F) :
    ‖compLeft g f‖ ≤ ‖g‖ * ‖f‖ := by
  have hfield (i : Fin (k + 1)) :
      ‖(compLeft g f).iteratedFDeriv i‖ ≤ ‖g‖ * ‖f.iteratedFDeriv i‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
    rw [← iteratedFDeriv_eq, coe_compLeft, iteratedFDeriv_comp_left g f (Nat.lt_succ_iff.1 i.isLt),
      iteratedFDeriv_eq f i]
    exact (g.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm _ _) (norm_nonneg g))
  have htop : (nnHolderNorm α (_root_.iteratedFDeriv ℝ k (compLeft g f)) : ℝ) ≤
      ‖g‖ * nnHolderNorm α (_root_.iteratedFDeriv ℝ k f) := by
    rw [coe_compLeft]
    exact_mod_cast (holderWith_iteratedFDeriv_comp_left g f).nnholderNorm_le
  rw [norm_eq, norm_eq, mul_add, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun i _ ↦ hfield i) htop

/-- Postcomposition with a continuous linear map `g` of the values, as a bounded linear operator
between spaces of bounded `C^{k,α}` maps. -/
def compLeftL (g : F →L[ℝ] G) : CkHolderSpace k α E F →L[ℝ] CkHolderSpace k α E G :=
  LinearMap.mkContinuous
    { toFun := compLeft g
      map_add' f₁ f₂ := ext fun x ↦ by simp [coe_compLeft, coe_add]
      map_smul' c f := ext fun x ↦ by simp [coe_compLeft, coe_smul] }
    ‖g‖ (norm_compLeft_le g)

private theorem compLeftL_eq_compLeft (g : F →L[ℝ] G) (f : CkHolderSpace k α E F) :
    compLeftL g f = compLeft g f :=
  (rfl)

@[simp]
theorem compLeftL_apply (g : F →L[ℝ] G) (f : CkHolderSpace k α E F) (x : E) :
    compLeftL g f x = g (f x) := by
  rw [compLeftL_eq_compLeft, coe_compLeft, Function.comp_apply]

theorem coe_compLeftL (g : F →L[ℝ] G) (f : CkHolderSpace k α E F) :
    ⇑(compLeftL g f) = g ∘ f :=
  funext (compLeftL_apply g f)

/-- The derivative fields of `g ∘ f` are those of `f` followed by `g`. -/
@[simp]
theorem iteratedFDeriv_compLeftL (g : F →L[ℝ] G) (f : CkHolderSpace k α E F)
    (i : Fin (k + 1)) (x : E) :
    (compLeftL g f).iteratedFDeriv i x = g.compContinuousMultilinearMap (f.iteratedFDeriv i x) := by
  rw [← iteratedFDeriv_eq, ← iteratedFDeriv_eq, coe_compLeftL]
  exact iteratedFDeriv_comp_left g f (Nat.lt_succ_iff.1 i.isLt) x

/-- The operator norm of postcomposition with `g` is at most `‖g‖`. -/
theorem norm_compLeftL_le (g : F →L[ℝ] G) :
    ‖compLeftL (k := k) (α := α) (E := E) g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

@[simp]
theorem compLeftL_id (f : CkHolderSpace k α E F) : compLeftL (.id ℝ F) f = f :=
  ext fun _ ↦ by simp

@[simp]
theorem compLeftL_compLeftL (g : F →L[ℝ] G) (g' : G →L[ℝ] G') (f : CkHolderSpace k α E F) :
    compLeftL g' (compLeftL g f) = compLeftL (g'.comp g) f :=
  ext fun _ ↦ by simp

end compLeft

end TauCeti.CkHolderSpace
