/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Uniformly smooth functions on a set

`TauCeti.UniformContDiffOn 𝕜 n G s` says that a function `G : X → Y` between normed spaces has a
chain of derivative families `G', G'', …` up to order `n`, each the derivative at every point of
`s` of the previous one, such that `G` and all these derivatives are uniformly continuous on `s`
and the derivatives of orders `1` to `n` are bounded on `s` (`G` itself need not be bounded). On any
set `s`, `G` is `C^n` on `s` (`UniformContDiffOn.contDiffOn`). The derivatives are carried
along as functions `X → (X →L[𝕜] ⋯ →L[𝕜] Y)` rather than as iterated Fréchet derivatives,
so a proof by induction on `n` applies the case `n` to the derivative of `G`. The domain and
target may lie in different universes. After the first derivative, the target universe is the
maximum of their universes and is closed under further derivatives.

This is the regularity needed for superposition operators on bounded continuous functions: the
uniform control is what makes the derivative of `f ↦ G ∘ f` converge at all the points `f t` at
once.

## Main declarations

* `TauCeti.UniformContDiffOn`: the definition, with `TauCeti.uniformContDiffOn_zero_iff` and
  `TauCeti.uniformContDiffOn_succ_iff` unfolding it.
* `TauCeti.UniformContDiffOn.uniformContinuousOn`, `.continuousOn`, `.differentiableAt` and
  `.contDiffOn`: the relation to Mathlib's `ContDiffOn`.
* `TauCeti.UniformContDiffOn.mono` and `TauCeti.UniformContDiffOn.of_le`: shrinking the set and
  lowering the order. `TauCeti.UniformContDiffOn.congr`: the predicate depends only on the values
  of the function on a neighborhood of the set.
* `TauCeti.UniformContDiffOn.neg` and `TauCeti.UniformContDiffOn.continuousLinearMap_comp`:
  negation and postcomposition with a continuous linear map preserve the predicate.
* `TauCeti.uniformContDiffOn_succ_iff_fderiv_of_isOpen`: on an open set, the derivative family is
  `fderiv`.
* `ContDiffAt.exists_uniformContDiffOn_closedBall`: a function that is `C^n` at a point is
  uniformly `C^n` on a small closed ball about it.
* `ContDiffOn.uniformContDiffOn`: a function that is `C^n` on a neighborhood of a compact set is
  uniformly `C^n` on it.
-/

public section

universe u v w

open Set Filter Topology

namespace TauCeti

variable (𝕜 : Type w) [NontriviallyNormedField 𝕜] {X : Type u} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Derivative chains whose target universe already contains the domain universe. -/
private def uniformContDiffOnAux : (n : ℕ) → {Y : Type (max u v)} →
    [NormedAddCommGroup Y] → [NormedSpace 𝕜 Y] → (X → Y) → Set X → Prop
  | 0 => fun G s ↦ UniformContinuousOn G s
  | n + 1 => fun G s ↦ UniformContinuousOn G s ∧
    ∃ G' : X → X →L[𝕜] _, (∀ x ∈ s, HasFDerivAt G (G' x) x) ∧
      (∃ C, ∀ x ∈ s, ‖G' x‖ ≤ C) ∧ uniformContDiffOnAux n G' s

/-- A function `G : X → Y` is **uniformly `C^n` on `s`** if it is uniformly continuous on `s`, and
for `n + 1` it also has a derivative `G' x` at every point `x` of `s`, bounded on `s`, such that
`G'` is uniformly `C^n` on `s`. Domain and target universes are independent. -/
def UniformContDiffOn {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    (n : ℕ) → (X → Y) → Set X → Prop
  | 0 => fun G s ↦ UniformContinuousOn G s
  | n + 1 => fun G s ↦ UniformContinuousOn G s ∧
    ∃ G' : X → X →L[𝕜] Y, (∀ x ∈ s, HasFDerivAt G (G' x) x) ∧
      (∃ C, ∀ x ∈ s, ‖G' x‖ ≤ C) ∧ uniformContDiffOnAux.{u, v, w} 𝕜 n G' s

-- Raising the auxiliary target universe does not change the derivative-chain predicate.
private theorem uniformContDiffOnAux_universe {Y : Type (max u v)} [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] (n : ℕ) (G : X → Y) (s : Set X) :
    uniformContDiffOnAux.{u, v, w} 𝕜 n G s =
      uniformContDiffOnAux.{u, max u v, w} 𝕜 n G s := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih => simp only [uniformContDiffOnAux, ih]

-- The public predicate agrees with the auxiliary recursion at derivative targets.
private theorem uniformContDiffOnAux_eq {Y : Type (max u v)} [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] (n : ℕ) (G : X → Y) (s : Set X) :
    uniformContDiffOnAux.{u, v, w} 𝕜 n G s = UniformContDiffOn 𝕜 n G s := by
  cases n <;> simp only [uniformContDiffOnAux, UniformContDiffOn,
    uniformContDiffOnAux_universe.{u, v, w}]

variable {𝕜} {s : Set X} {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {G : X → Y}

/-- Uniform `C^0` regularity is uniform continuity. -/
@[simp]
theorem uniformContDiffOn_zero_iff : UniformContDiffOn 𝕜 0 G s ↔ UniformContinuousOn G s :=
  Iff.rfl

/-- Uniform `C^{n+1}` regularity: uniform continuity, and a derivative that is bounded on `s` and
uniformly `C^n`. -/
theorem uniformContDiffOn_succ_iff {n : ℕ} :
    UniformContDiffOn 𝕜 (n + 1) G s ↔ UniformContinuousOn G s ∧
      ∃ G' : X → X →L[𝕜] Y, (∀ x ∈ s, HasFDerivAt G (G' x) x) ∧ (∃ C, ∀ x ∈ s, ‖G' x‖ ≤ C) ∧
        UniformContDiffOn 𝕜 n G' s :=
  by
    -- Unfold only the successor at `G`; the derivative chain has a stable target universe.
    change (UniformContinuousOn G s ∧
      ∃ G' : X → X →L[𝕜] Y, (∀ x ∈ s, HasFDerivAt G (G' x) x) ∧
        (∃ C, ∀ x ∈ s, ‖G' x‖ ≤ C) ∧ uniformContDiffOnAux.{u, v, w} 𝕜 n G' s) ↔ _
    simp only [uniformContDiffOnAux_eq.{u, v, w}]

-- The recursive proof is closed under the derivative target universe.
private theorem uniformContDiffOn_mono_aux {t : Set X} (hts : t ⊆ s) :
    ∀ {n : ℕ} {Z : Type (max u v)} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {G : X → Z},
      UniformContDiffOn 𝕜 n G s → UniformContDiffOn 𝕜 n G t := by
  intro n
  induction n with
  | zero => exact fun h ↦ UniformContinuousOn.mono h hts
  | succ n ih =>
    intro Z _ _ G h
    obtain ⟨hu, G', hG', ⟨C, hC⟩, hG'n⟩ := uniformContDiffOn_succ_iff.1 h
    exact uniformContDiffOn_succ_iff.2 ⟨hu.mono hts, G', fun x hx ↦ hG' x (hts hx),
      ⟨C, fun x hx ↦ hC x (hts hx)⟩, ih hG'n⟩

/-- Uniform `C^n` regularity on `s` implies it on every subset of `s`. -/
theorem UniformContDiffOn.mono {t : Set X} (hts : t ⊆ s) {n : ℕ}
    (h : UniformContDiffOn 𝕜 n G s) : UniformContDiffOn 𝕜 n G t := by
  cases n with
  | zero => exact UniformContinuousOn.mono h hts
  | succ n =>
    obtain ⟨hu, G', hG', ⟨C, hC⟩, hG'n⟩ := uniformContDiffOn_succ_iff.1 h
    exact uniformContDiffOn_succ_iff.2 ⟨hu.mono hts, G', fun x hx ↦ hG' x (hts hx),
      ⟨C, fun x hx ↦ hC x (hts hx)⟩, uniformContDiffOn_mono_aux.{u, v, w} hts hG'n⟩

private theorem uniformContDiffOn_of_succ_aux :
    ∀ {n : ℕ} {Z : Type (max u v)} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {G : X → Z},
      UniformContDiffOn 𝕜 (n + 1) G s → UniformContDiffOn 𝕜 n G s := by
  intro n
  induction n with
  | zero => exact fun h ↦ (uniformContDiffOn_succ_iff.1 h).1
  | succ n ih =>
    intro Z _ _ G h
    obtain ⟨hu, G', hG', hC, hG'n⟩ := uniformContDiffOn_succ_iff.1 h
    exact uniformContDiffOn_succ_iff.2 ⟨hu, G', hG', hC, ih hG'n⟩

/-- Uniform `C^{n+1}` regularity implies uniform `C^n` regularity. -/
theorem UniformContDiffOn.of_succ {n : ℕ} (h : UniformContDiffOn 𝕜 (n + 1) G s) :
    UniformContDiffOn 𝕜 n G s := by
  cases n with
  | zero => exact (uniformContDiffOn_succ_iff.1 h).1
  | succ n =>
    obtain ⟨hu, G', hG', hC, hG'n⟩ := uniformContDiffOn_succ_iff.1 h
    exact uniformContDiffOn_succ_iff.2
      ⟨hu, G', hG', hC, uniformContDiffOn_of_succ_aux.{u, v, w} hG'n⟩

/-- A function that is Lipschitz on a neighborhood `t` of `s`, with a derivative `G' x` at every
point of `s` that is uniformly continuous on `s`, is uniformly `C^1` on `s`. -/
theorem _root_.LipschitzOnWith.uniformContDiffOn_one {C : NNReal} {t : Set X}
    (hG : LipschitzOnWith C G t) (ht : t ∈ 𝓝ˢ s) {G' : X → X →L[𝕜] Y}
    (hGs : ∀ x ∈ s, HasFDerivAt G (G' x) x) (hG' : UniformContinuousOn G' s) :
    UniformContDiffOn 𝕜 1 G s :=
  uniformContDiffOn_succ_iff.2 ⟨(hG.mono (subset_of_mem_nhdsSet ht)).uniformContinuousOn, G', hGs,
    ⟨C, fun x hx ↦ (hGs x hx).le_of_lipschitzOn (mem_nhdsSet_iff_forall.1 ht x hx) hG⟩,
    uniformContDiffOn_zero_iff.2 hG'⟩

/-- A Lipschitz function with a derivative `G' x` at every point of `s`, where `G'` is uniformly
continuous on `s`, is uniformly `C^1` on `s`. -/
theorem _root_.LipschitzWith.uniformContDiffOn_one {C : NNReal} (hG : LipschitzWith C G)
    {G' : X → X →L[𝕜] Y} (hGs : ∀ x ∈ s, HasFDerivAt G (G' x) x)
    (hG' : UniformContinuousOn G' s) : UniformContDiffOn 𝕜 1 G s :=
  (hG.lipschitzOnWith (s := univ)).uniformContDiffOn_one univ_mem hGs hG'

/-- Uniform `C^n` regularity implies uniform `C^m` regularity for `m ≤ n`. -/
theorem UniformContDiffOn.of_le {m n : ℕ} (hmn : m ≤ n) (h : UniformContDiffOn 𝕜 n G s) :
    UniformContDiffOn 𝕜 m G s := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih h.of_succ

/-- A uniformly `C^n` function is uniformly continuous on `s`. -/
theorem UniformContDiffOn.uniformContinuousOn {n : ℕ} (h : UniformContDiffOn 𝕜 n G s) :
    UniformContinuousOn G s := by
  cases n with
  | zero => exact uniformContDiffOn_zero_iff.1 h
  | succ n => exact (uniformContDiffOn_succ_iff.1 h).1

/-- A uniformly `C^n` function is continuous on `s`. -/
theorem UniformContDiffOn.continuousOn {n : ℕ} (h : UniformContDiffOn 𝕜 n G s) :
    ContinuousOn G s :=
  h.uniformContinuousOn.continuousOn

/-- A uniformly `C^n` function with `1 ≤ n` is differentiable at every point of `s`. -/
theorem UniformContDiffOn.differentiableAt {n : ℕ} (hn : 1 ≤ n) (h : UniformContDiffOn 𝕜 n G s)
    {x : X} (hx : x ∈ s) : DifferentiableAt 𝕜 G x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨-, G', hG', -⟩ := uniformContDiffOn_succ_iff.1 h
  exact (hG' x hx).differentiableAt

/-- Uniform `C^n` regularity on `s` depends only on the values of the function on a neighborhood
of `s`. -/
theorem UniformContDiffOn.congr {n : ℕ} {G₂ : X → Y} (hGG : G =ᶠ[𝓝ˢ s] G₂)
    (h : UniformContDiffOn 𝕜 n G s) : UniformContDiffOn 𝕜 n G₂ s := by
  cases n with
  | zero => exact UniformContinuousOn.congr h hGG.self_of_nhdsSet
  | succ n =>
    obtain ⟨hu, G', hG', hC, hG'n⟩ := uniformContDiffOn_succ_iff.1 h
    exact uniformContDiffOn_succ_iff.2 ⟨hu.congr hGG.self_of_nhdsSet, G', fun x hx ↦
      (hG' x hx).congr_of_eventuallyEq (hGG.filter_mono (nhds_le_nhdsSet hx)).symm, hC, hG'n⟩

private theorem uniformContDiffOn_neg_aux {Z : Type (max u v)} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] {G : X → Z} {n : ℕ} (h : UniformContDiffOn 𝕜 n G s) :
    UniformContDiffOn 𝕜 n (fun x ↦ -G x) s := by
  induction n generalizing Z with
  | zero => exact uniformContinuous_neg.comp_uniformContinuousOn h
  | succ n ih =>
    obtain ⟨hu, G', hG', ⟨C, hC⟩, hG'n⟩ := uniformContDiffOn_succ_iff.1 h
    exact uniformContDiffOn_succ_iff.2 ⟨uniformContinuous_neg.comp_uniformContinuousOn hu,
      fun x ↦ -G' x, fun x hx ↦ (hG' x hx).neg,
      ⟨C, fun x hx ↦ (norm_neg (G' x)).le.trans (hC x hx)⟩, ih hG'n⟩

/-- The negative of a uniformly `C^n` function is uniformly `C^n`. -/
theorem UniformContDiffOn.neg {n : ℕ} (h : UniformContDiffOn 𝕜 n G s) :
    UniformContDiffOn 𝕜 n (fun x ↦ -G x) s := by
  cases n with
  | zero => exact uniformContinuous_neg.comp_uniformContinuousOn h
  | succ n =>
    obtain ⟨hu, G', hG', ⟨C, hC⟩, hG'n⟩ := uniformContDiffOn_succ_iff.1 h
    exact uniformContDiffOn_succ_iff.2 ⟨uniformContinuous_neg.comp_uniformContinuousOn hu,
      fun x ↦ -G' x, fun x hx ↦ (hG' x hx).neg,
      ⟨C, fun x hx ↦ (norm_neg (G' x)).le.trans (hC x hx)⟩,
      uniformContDiffOn_neg_aux.{u, v, w} hG'n⟩

private theorem uniformContDiffOn_continuousLinearMap_comp_aux {Y Z : Type (max u v)}
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {G : X → Y}
    (L : Y →L[𝕜] Z) {n : ℕ} (h : UniformContDiffOn 𝕜 n G s) :
    UniformContDiffOn 𝕜 n (fun x ↦ L (G x)) s := by
  induction n generalizing Y Z with
  | zero => exact L.uniformContinuous.comp_uniformContinuousOn h
  | succ n ih =>
    obtain ⟨hu, G', hG', ⟨C, hC⟩, hG'n⟩ := uniformContDiffOn_succ_iff.1 h
    exact uniformContDiffOn_succ_iff.2 ⟨L.uniformContinuous.comp_uniformContinuousOn hu,
      fun x ↦ L.comp (G' x), fun x hx ↦ L.hasFDerivAt.comp x (hG' x hx),
      ⟨‖L‖ * C, fun x hx ↦ (L.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _))⟩,
      ih (ContinuousLinearMap.compL 𝕜 X Y Z L) hG'n⟩

/-- A continuous linear map applied after a uniformly `C^n` function gives a uniformly `C^n`
function. The two targets lie in the same universe. -/
theorem UniformContDiffOn.continuousLinearMap_comp {Z : Type v} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (L : Y →L[𝕜] Z) {n : ℕ} (h : UniformContDiffOn 𝕜 n G s) :
    UniformContDiffOn 𝕜 n (fun x ↦ L (G x)) s := by
  cases n with
  | zero => exact L.uniformContinuous.comp_uniformContinuousOn h
  | succ n =>
    obtain ⟨hu, G', hG', ⟨C, hC⟩, hG'n⟩ := uniformContDiffOn_succ_iff.1 h
    exact uniformContDiffOn_succ_iff.2 ⟨L.uniformContinuous.comp_uniformContinuousOn hu,
      fun x ↦ L.comp (G' x), fun x hx ↦ L.hasFDerivAt.comp x (hG' x hx),
      ⟨‖L‖ * C, fun x hx ↦ (L.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _))⟩,
      uniformContDiffOn_continuousLinearMap_comp_aux.{u, v, w}
        (ContinuousLinearMap.compL 𝕜 X Y Z L) hG'n⟩

/-- **The derivative characterization of uniform regularity on an open set.** A function is
uniformly `C^{n+1}` on an open set `s` if and only if it is differentiable and uniformly
continuous on `s`, with `fderiv 𝕜 G` bounded and uniformly `C^n` on `s`. -/
theorem uniformContDiffOn_succ_iff_fderiv_of_isOpen (hs : IsOpen s) {n : ℕ} :
    UniformContDiffOn 𝕜 (n + 1) G s ↔ DifferentiableOn 𝕜 G s ∧ UniformContinuousOn G s ∧
      (∃ C, ∀ x ∈ s, ‖fderiv 𝕜 G x‖ ≤ C) ∧ UniformContDiffOn 𝕜 n (fderiv 𝕜 G) s := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, hu, ⟨C, hC⟩, hG'⟩ ↦ ?_⟩
  · obtain ⟨hu, G', hG', ⟨C, hC⟩, hG'n⟩ := uniformContDiffOn_succ_iff.1 h
    have hder : EqOn G' (fderiv 𝕜 G) s := fun x hx ↦ (hG' x hx).fderiv.symm
    exact ⟨fun x hx ↦ (h.differentiableAt le_add_self hx).differentiableWithinAt, hu,
      ⟨C, fun x hx ↦ (hder hx) ▸ hC x hx⟩,
      hG'n.congr (hder.eventuallyEq_of_mem hs.mem_nhdsSet_self)⟩
  · exact uniformContDiffOn_succ_iff.2 ⟨hu, fderiv 𝕜 G, fun x hx ↦
      ((hd x hx).differentiableAt (hs.mem_nhds hx)).hasFDerivAt, ⟨C, hC⟩, hG'⟩

private theorem uniformContDiffOn_contDiffOn_step {n : ℕ}
    {G' : X → X →L[𝕜] Y} (hG' : ∀ x ∈ s, HasFDerivAt G (G' x) x)
    (hG'n : ContDiffOn 𝕜 n G' s) : ContDiffOn 𝕜 (n + 1) G s := by
  refine (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).2 ?_
  intro x hx
  refine ⟨s, ?_, by simp, G', ?_, hG'n⟩
  · simpa only [insert_eq_of_mem hx] using
      (self_mem_nhdsWithin : s ∈ nhdsWithin x s)
  · exact fun y hy ↦ (hG' y hy).hasFDerivWithinAt

private theorem uniformContDiffOn_contDiffOn_aux {Z : Type (max u v)} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] {G : X → Z} {n : ℕ} (h : UniformContDiffOn 𝕜 n G s) :
    ContDiffOn 𝕜 n G s := by
  induction n generalizing Z with
  | zero => exact contDiffOn_zero.2 h.continuousOn
  | succ n ih =>
    obtain ⟨-, G', hG', -, hG'n⟩ := uniformContDiffOn_succ_iff.1 h
    exact uniformContDiffOn_contDiffOn_step hG' (ih hG'n)

/-- A uniformly `C^n` function is `C^n` on an arbitrary set. -/
theorem UniformContDiffOn.contDiffOn {n : ℕ} (h : UniformContDiffOn 𝕜 n G s) :
    ContDiffOn 𝕜 n G s := by
  cases n with
  | zero => exact contDiffOn_zero.2 h.continuousOn
  | succ n =>
    obtain ⟨-, G', hG', -, hG'n⟩ := uniformContDiffOn_succ_iff.1 h
    exact uniformContDiffOn_contDiffOn_step hG' (uniformContDiffOn_contDiffOn_aux.{u, v, w} hG'n)

private theorem uniformContDiffOn_of_contDiffOn_step {t : Set X} (ht : IsOpen t) (hst : s ⊆ t)
    (hs : IsCompact s) {n : ℕ} (hG : ContDiffOn 𝕜 (n + 1) G t)
    (hG'n : UniformContDiffOn 𝕜 n (fderiv 𝕜 G) s) : UniformContDiffOn 𝕜 (n + 1) G s := by
  have hdiff : DifferentiableOn 𝕜 G t := hG.differentiableOn (by simp)
  have hG' : ContDiffOn 𝕜 n (fderiv 𝕜 G) t := hG.fderiv_of_isOpen ht (by simp)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn (hG'.continuousOn.mono hst)
  exact uniformContDiffOn_succ_iff.2
    ⟨hs.uniformContinuousOn_of_continuous (hG.continuousOn.mono hst), fderiv 𝕜 G,
      fun x hx ↦ ((hdiff x (hst hx)).differentiableAt (ht.mem_nhds (hst hx))).hasFDerivAt,
      ⟨C, hC⟩, hG'n⟩

private theorem uniformContDiffOn_of_contDiffOn_aux {Z : Type (max u v)} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] {G : X → Z} {t : Set X} (ht : IsOpen t) (hst : s ⊆ t)
    (hs : IsCompact s) {n : ℕ} (hG : ContDiffOn 𝕜 n G t) : UniformContDiffOn 𝕜 n G s := by
  induction n generalizing Z with
  | zero => exact hs.uniformContinuousOn_of_continuous (hG.continuousOn.mono hst)
  | succ n ih =>
    exact uniformContDiffOn_of_contDiffOn_step ht hst hs hG
      (ih (hG.fderiv_of_isOpen ht (by simp)))

/-- **A smooth function is uniformly smooth on a compact set.** If `G` is `C^n` on a neighborhood
`t` of a compact set `s`, then `G` is uniformly `C^n` on `s`: every derivative is continuous on
the interior of `t`, hence bounded and uniformly continuous on `s`. -/
theorem _root_.ContDiffOn.uniformContDiffOn {t : Set X} (ht : t ∈ 𝓝ˢ s) (hs : IsCompact s) {n : ℕ}
    (hG : ContDiffOn 𝕜 n G t) : UniformContDiffOn 𝕜 n G s := by
  have hst : s ⊆ interior t := subset_interior_iff_mem_nhdsSet.2 ht
  replace hG := hG.mono interior_subset
  cases n with
  | zero => exact hs.uniformContinuousOn_of_continuous (hG.continuousOn.mono hst)
  | succ n =>
    exact uniformContDiffOn_of_contDiffOn_step isOpen_interior hst hs hG
      (uniformContDiffOn_of_contDiffOn_aux.{u, v, w} isOpen_interior hst hs
        (hG.fderiv_of_isOpen isOpen_interior (by simp)))

/-- **A function that is `C^n` at a point is uniformly `C^n` on a small closed ball.** It is `C^n`
on a neighborhood of the point, and a closed ball in a proper space is compact. -/
theorem _root_.ContDiffAt.exists_uniformContDiffOn_closedBall [ProperSpace X] {n : ℕ} {y : X}
    (hG : ContDiffAt 𝕜 n G y) : ∃ r > 0, UniformContDiffOn 𝕜 n G (Metric.closedBall y r) := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hG.eventually (by simp))
  exact ⟨r₀ / 2, half_pos hr₀, ContDiffOn.uniformContDiffOn
    (Metric.isOpen_ball.mem_nhdsSet.2 (Metric.closedBall_subset_ball (half_lt_self hr₀)))
    (isCompact_closedBall _ _) fun z hz ↦ (hball z hz).contDiffWithinAt⟩

end TauCeti
