/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Bounded bilinear maps and bounded scalar actions over a normed ring

Over a seminormed commutative ring `R`, which need not be a field, an `R`-bilinear map `β` with
`‖β x y‖ ≤ C * ‖x‖ * ‖y‖` is jointly continuous (`LinearMap.continuous₂_of_bound`), and so is a
scalar action with `‖r • m‖ ≤ C * ‖r‖ * ‖m‖` (`TauCeti.continuousSMul_of_norm_smul_le`).
For an `R`-algebra `S`, a bound on the action makes the structure map bounded
(`TauCeti.exists_norm_algebraMap_le_of_norm_smul_le`), and conversely a bound on the structure map
makes the action bounded (`TauCeti.exists_norm_smul_le_of_norm_algebraMap_le`).
The evaluation action of bounded operators on a seminormed space is bounded
(`ContinuousLinearMap.isBoundedSMul_apply`) and hence jointly continuous
(`IsBoundedSMul.continuousSMul`), as is every submonoid such as the unitary group.

A fibrewise linear change of coordinates `(x, v) ↦ (x, e x v)`, with `e` continuous at `a`,
tends to `(a, 0)` at `(a, 0)` (`ContinuousAt.tendsto_prodMk_clm_apply`). A family converging to
invertible operators at `-∞` and `+∞` is eventually invertible outside `[a, b]` with `a ≤ b`
(`ContinuousLinearMap.IsInvertible.eventually_le_and_forall_notMem_Ioo_isInvertible`).

Bounded operators act jointly continuously on their domain for the operator norm topology
(`IsBoundedSMul.continuousSMul`), and so does every submonoid of them, such as a
unitary group.
-/

public section

open Filter Topology
open scoped NNReal

variable {R : Type*} [SeminormedCommRing R]

/-- An `R`-bilinear map bounded by `C * ‖x‖ * ‖y‖` is jointly continuous. -/
theorem LinearMap.continuous₂_of_bound {X Y Z : Type*} [SeminormedAddCommGroup X]
    [Module R X] [SeminormedAddCommGroup Y] [Module R Y] [SeminormedAddCommGroup Z] [Module R Z]
    (β : X →ₗ[R] Y →ₗ[R] Z) (C : ℝ) (hβ : ∀ x y, ‖β x y‖ ≤ C * ‖x‖ * ‖y‖) :
    Continuous fun p : X × Y ↦ β p.1 p.2 :=
  IsBoundedBilinearMap.continuous (𝕜 := R)
    { add_left := fun x₁ x₂ y ↦ by simp
      smul_left := fun c x y ↦ by simp
      add_right := fun x y₁ y₂ ↦ by simp
      smul_right := fun c x y ↦ by simp
      bound := ⟨max C 1, by positivity, fun x y ↦
        (hβ x y).trans (by gcongr; exact le_max_left _ _)⟩ }

/-- A scalar action bounded by `C * ‖r‖ * ‖m‖` is continuous. -/
theorem TauCeti.continuousSMul_of_norm_smul_le {M : Type*} [SeminormedAddCommGroup M]
    [Module R M]
    (h : ∃ C : ℝ≥0, ∀ (r : R) (m : M), ‖r • m‖ ≤ C * ‖r‖ * ‖m‖) : ContinuousSMul R M :=
  h.elim fun C hC ↦ ⟨(LinearMap.lsmul R M).continuous₂_of_bound C hC⟩

/-- The action of bounded operators on a seminormed space by evaluation is bounded:
`‖f v‖ ≤ ‖f‖ * ‖v‖`. In particular it is jointly continuous, and so are the actions of the units
and of submonoids such as the unitary group. -/
instance ContinuousLinearMap.isBoundedSMul_apply {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] : IsBoundedSMul (V →L[𝕜] V) V :=
  .of_norm_smul_le ContinuousLinearMap.le_opNorm

/-- If the action of `R` on an `R`-algebra `S` is bounded, `‖r • s‖ ≤ C * ‖r‖ * ‖s‖`, then so is
the structure map: `‖algebraMap R S r‖ ≤ C * ‖1‖ * ‖r‖`. -/
theorem TauCeti.exists_norm_algebraMap_le_of_norm_smul_le {S : Type*} [SeminormedRing S]
    [Algebra R S] (h : ∃ C : ℝ≥0, ∀ (r : R) (s : S), ‖r • s‖ ≤ C * ‖r‖ * ‖s‖) :
    ∃ C : ℝ≥0, ∀ r : R, ‖algebraMap R S r‖ ≤ C * ‖r‖ :=
  h.elim fun C hC ↦ ⟨C * ‖(1 : S)‖₊, fun r ↦ by
    simpa [Algebra.algebraMap_eq_smul_one, mul_right_comm] using hC r 1⟩

/-- If the structure map of an `R`-algebra `S` is bounded, `‖algebraMap R S r‖ ≤ C * ‖r‖`, then
so is the scalar action: `‖r • s‖ ≤ C * ‖r‖ * ‖s‖`. -/
theorem TauCeti.exists_norm_smul_le_of_norm_algebraMap_le {S : Type*} [SeminormedRing S]
    [Algebra R S] (h : ∃ C : ℝ≥0, ∀ r : R, ‖algebraMap R S r‖ ≤ C * ‖r‖) :
    ∃ C : ℝ≥0, ∀ (r : R) (s : S), ‖r • s‖ ≤ C * ‖r‖ * ‖s‖ :=
  h.imp fun C hC r s ↦ by
    rw [Algebra.smul_def]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hC r) (norm_nonneg s))

/-- A fibrewise linear change of coordinates `(x, v) ↦ (x, e x v)`, with `e` continuous at `a`,
tends to `(a, 0)` at `(a, 0)`. -/
theorem ContinuousAt.tendsto_prodMk_clm_apply {𝕜 X E F : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace X] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] {e : X → E →L[𝕜] F} {a : X} (he : ContinuousAt e a) :
    Tendsto (fun z : X × E ↦ (z.1, e z.1 z.2)) (𝓝 (a, 0)) (𝓝 (a, 0)) := by
  have h : ContinuousAt (fun z : X × E ↦ e z.1 z.2) (a, 0) :=
    (he.comp (f := Prod.fst) (x := (a, (0 : E))) continuousAt_fst).clm_apply continuousAt_snd
  simpa using continuousAt_fst.tendsto.prodMk_nhds h.tendsto

namespace ContinuousLinearMap

open Filter Topology

variable {𝕜 α E F : Type*} [NontriviallyNormedField 𝕜] [LinearOrder α]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If a family `A : α → E →L[𝕜] F` on a linear order converges to invertible operators at `-∞`
and `+∞`, then eventually in `atBot ×ˢ atTop` we have `a ≤ b` and `A s` is invertible for every
`s ∉ Set.Ioo a b`. -/
theorem IsInvertible.eventually_le_and_forall_notMem_Ioo_isInvertible {A : α → E →L[𝕜] F}
    {Bbot Btop : E →L[𝕜] F} (hBbot : Bbot.IsInvertible) (hBtop : Btop.IsInvertible)
    (hbot : Tendsto A atBot (𝓝 Bbot)) (htop : Tendsto A atTop (𝓝 Btop)) :
    ∀ᶠ ab in atBot ×ˢ atTop, ab.1 ≤ ab.2 ∧ ∀ s ∉ Set.Ioo ab.1 ab.2, (A s).IsInvertible := by
  by_cases hα : Nonempty α
  · obtain ⟨a₀, ha₀⟩ := eventually_atBot.1 (hbot.eventually hBbot.eventually_nhds)
    obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (htop.eventually hBtop.eventually_nhds)
    filter_upwards [(eventually_le_atBot (min a₀ b₀)).prod_mk (eventually_ge_atTop (max a₀ b₀))]
      with ⟨a, b⟩ ⟨ha, hb⟩
    refine ⟨ha.trans (min_le_max.trans hb), fun s hs ↦ ?_⟩
    rcases not_and_or.1 hs with h | h
    · exact ha₀ s ((not_lt.1 h).trans (ha.trans (min_le_left _ _)))
    · exact hb₀ s (((le_max_right _ _).trans hb).trans (not_lt.1 h))
  · exact Eventually.of_forall fun ab ↦ (hα ⟨ab.1⟩).elim

end ContinuousLinearMap

end
