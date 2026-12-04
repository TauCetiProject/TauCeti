/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Well-posedness of linear problems: the Banach–Nečas–Babuška theorem

A bounded bilinear form `a` on a pair of normed spaces `V × W` is bundled as
`A : V →L[𝕜] StrongDual 𝕜 W`, so that `A v w = a(v, w)`. The linear problem with data
`ℓ ∈ W⋆` asks for `u ∈ V` with `a(u, w) = ℓ(w)` for every `w`, that is `A u = ℓ`. It is
well-posed for every `ℓ` exactly when `A` is bijective.

The *inf-sup condition* with constant `α > 0` is `α ‖v‖ ≤ ‖A v‖` for every `v`: since `‖A v‖` is
the supremum of `|a(v, w)| / ‖w‖` over nonzero `w` when `W` is nontrivial, for
nontrivial `V` and `W` this is `α ≤ inf_{v ≠ 0} sup_{w ≠ 0} |a(v, w)| / (‖v‖ ‖w‖)`.
On a zero test space the functional norm is zero. Constants are kept explicit, so no
infimum or supremum of a ratio appears in the statements.

## Main results

* `ContinuousLinearMap.bijective_iff_infSup`: the **Banach–Nečas–Babuška theorem**. For `V`
  complete and `W` reflexive, `A` is bijective if and only if it satisfies the inf-sup condition
  with some `α > 0` and `a(v, w) = 0` for all `v` forces `w = 0`.
* `ContinuousLinearMap.norm_le_of_infSup`: the a priori bound `‖u‖ ≤ ‖ℓ‖ / α` for a solution of
  `A u = ℓ`.
* `ContinuousLinearMap.infSup_of_coercive`: a coercive real form, `α ‖v‖ ^ 2 ≤ a(v, v)`, satisfies
  both conditions of the theorem with the same constant `α`. The underlying estimate is
  `ContinuousLinearMap.mul_norm_le_norm_of_mul_sq_le` from the dual-space library:
  `α ‖v‖ ^ 2 ≤ f v` gives `α ‖v‖ ≤ ‖f‖`.
* `ContinuousLinearMap.bijective_of_coercive`: the **Lax–Milgram lemma** on a reflexive space, the
  combination of the two previous results. Unlike Mathlib's
  `IsCoercive.continuousLinearEquivOfBilin` it needs no inner product, only reflexivity.
* `ContinuousLinearMap.exists_forall_energy_le_of_coercive`: the Dirichlet principle on a real
  Banach space.
* `ContinuousLinearMap.surjective_inclusionInDoubleDual_of_coercive`: a real Banach space with a
  bounded coercive form is reflexive.

The surjectivity half of the theorem combines two facts: the inf-sup condition on the complete
space `V` makes the range of `A` closed, and the second condition with reflexivity of `W` makes
the transpose of `A` injective, so the range is dense
(`ContinuousLinearMap.injective_precomp_iff_denseRange`). The other half is the open mapping
theorem and Hahn–Banach.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Theorem 25.9 (the Banach–Nečas–Babuška theorem and the a priori bound)
  and Lemma 25.2 (the Lax–Milgram lemma).

The Dirichlet principle and the reflexivity of a space with a coercive form are adapted from
`NASC/Galerkin/VariationalAndMixed.lean` of the project https://github.com/bjbraams/lean-NASC.
-/

public section

open Function NormedSpace

namespace ContinuousLinearMap

section RCLike

variable {𝕜 V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **The Banach–Nečas–Babuška theorem.** Let `V` be a Banach space and `W` a reflexive space.
A bounded bilinear form `A : V →L[𝕜] W⋆` is bijective onto `W⋆` if and only if it satisfies
the inf-sup condition `α ‖v‖ ≤ ‖A v‖` with some `α > 0` and `A v w = 0` for every `v` forces
`w = 0`. Reflexivity of `W` is used only for the reverse implication. -/
theorem bijective_iff_infSup [CompleteSpace V] (A : V →L[𝕜] StrongDual 𝕜 W)
    (hW : Surjective (inclusionInDoubleDual 𝕜 W)) :
    Bijective A ↔ (∃ α > 0, ∀ v, α * ‖v‖ ≤ ‖A v‖) ∧ ∀ w, (∀ v, A v w = 0) → w = 0 := by
  rw [A.bijective_iff_dense_range_and_antilipschitz,
    antilipschitzWith_iff_exists_mul_le_norm, and_comm]
  apply and_congr_right
  intro _
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  constructor
  · intro hdense w hw
    have hinj := (injective_precomp_iff_denseRange A).2 hdense
    have heval : precomp 𝕜 A (inclusionInDoubleDual 𝕜 W w) = 0 := by
      ext v
      simpa using hw v
    have hz := hinj (heval.trans (map_zero _).symm)
    exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun f ↦ by
      simpa using congr($hz f)
  · intro hker
    refine (injective_precomp_iff_denseRange A).1 <|
      (injective_iff_map_eq_zero _).2 fun Φ hΦ ↦ ?_
    obtain ⟨w, rfl⟩ := hW Φ
    rw [hker w fun v ↦ by simpa using congr($hΦ v), map_zero]

end RCLike

section Field

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **A priori bound.** Under the inf-sup condition with constant `α > 0`, a solution of
`A u = ℓ` satisfies `‖u‖ ≤ ‖ℓ‖ / α`. -/
theorem norm_le_of_infSup (A : V →L[𝕜] StrongDual 𝕜 W) {α : ℝ} (hα : 0 < α)
    (hA : ∀ v, α * ‖v‖ ≤ ‖A v‖) {u : V} {ℓ : StrongDual 𝕜 W} (hu : A u = ℓ) :
    ‖u‖ ≤ ‖ℓ‖ / α := by
  rw [le_div_iff₀' hα, ← hu]
  exact hA u

end Field

section Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Coercive forms satisfy the inf-sup conditions.** A real form with
`α ‖v‖ ^ 2 ≤ B v v` and `α > 0` satisfies the inf-sup condition with constant `α`, and
`B v w = 0` for every `v` forces `w = 0`: these are the two conditions of
`ContinuousLinearMap.bijective_iff_infSup`. -/
theorem infSup_of_coercive (B : V →L[ℝ] StrongDual ℝ V) {α : ℝ} (hα : 0 < α)
    (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) :
    (∀ v, α * ‖v‖ ≤ ‖B v‖) ∧ ∀ w, (∀ v, B v w = 0) → w = 0 := by
  refine ⟨fun v ↦ mul_norm_le_norm_of_mul_sq_le (hB v), fun w hw ↦ ?_⟩
  have h := hB w
  rw [hw w] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 <|
    le_antisymm (nonpos_of_mul_nonpos_right h hα) (sq_nonneg _))

/-- **The Lax–Milgram lemma.** On a reflexive real normed space `V`, a bounded coercive form
`α ‖v‖ ^ 2 ≤ B v v` with `α > 0` is a bijection `V → V⋆`: for every `ℓ ∈ V⋆` there is exactly
one `u` with `B u v = ℓ v` for all `v`. Completeness of `V` follows from reflexivity. -/
theorem bijective_of_coercive (B : V →L[ℝ] StrongDual ℝ V)
    (hV : Surjective (inclusionInDoubleDual ℝ V)) {α : ℝ} (hα : 0 < α)
    (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) : Bijective B :=
  have : CompleteSpace V := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hV
  have h := B.infSup_of_coercive hα hB
  (B.bijective_iff_infSup hV).2 ⟨⟨α, hα, h.1⟩, h.2⟩

/-- **The Dirichlet principle.** On a real Banach space, for a bounded form with
`α ‖v‖ ^ 2 ≤ B v v` and `α > 0` and for `f ∈ V⋆`, the energy `B v v / 2 - f v` attains its
minimum: a minimizing sequence is Cauchy by the parallelogram identity for `B`. -/
theorem exists_forall_energy_le_of_coercive [CompleteSpace V] (B : V →L[ℝ] StrongDual ℝ V)
    {α : ℝ} (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v)
    (f : StrongDual ℝ V) : ∃ u, ∀ v, B u u / 2 - f u ≤ B v v / 2 - f v := by
  let φ (x : V) := B x x / 2 - f x
  have hφ : Continuous φ := ((B.continuous.clm_apply continuous_id).div_const _).sub f.continuous
  have hbdd : BddBelow (Set.range φ) := by
    refine ⟨-(‖f‖ ^ 2 / (2 * α)), ?_⟩
    rintro _ ⟨x, rfl⟩
    have hf : f x ≤ ‖f‖ * ‖x‖ := (le_abs_self _).trans (f.le_opNorm x)
    rw [← neg_div, div_le_iff₀ (mul_pos two_pos hα)]
    dsimp only [φ]
    nlinarith only [mul_le_mul_of_nonneg_left (hB x) hα.le,
      mul_le_mul_of_nonneg_left hf hα.le, sq_nonneg (α * ‖x‖ - ‖f‖)]
  let m := sInf (Set.range φ)
  have hle (x : V) : m ≤ φ x := csInf_le hbdd (Set.mem_range_self x)
  -- The parallelogram identity: `φ x + φ y - 2 φ ((x + y) / 2) = B (x - y) (x - y) / 4`.
  have hgap (x y : V) : α / 4 * ‖x - y‖ ^ 2 ≤ φ x + φ y - 2 * m := by
    have hmid : φ x + φ y - 2 * φ ((1 / 2 : ℝ) • (x + y)) = B (x - y) (x - y) / 4 := by
      simp only [φ, map_smul, map_add, map_sub, add_apply, sub_apply, smul_apply, smul_eq_mul]
      ring
    linarith only [hmid, hle ((1 / 2 : ℝ) • (x + y)), hB (x - y)]
  obtain ⟨s, -, hs, hsR⟩ := exists_seq_tendsto_sInf (Set.range_nonempty φ) hbdd
  choose x hx using hsR
  have hxlim : Filter.Tendsto (φ ∘ x) Filter.atTop (nhds m) := hs.congr fun i ↦ (hx i).symm
  have hcau : CauchySeq x := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hxlim.eventually_lt_const (lt_add_of_pos_right m (by positivity : 0 < α * ε ^ 2 / 8)))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm]
    by_contra! hij
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hij 2)
      (by positivity : 0 ≤ α / 4)
    have hi' : φ (x i) < m + α * ε ^ 2 / 8 := hN i hi
    have hj' : φ (x j) < m + α * ε ^ 2 / 8 := hN j hj
    linarith only [hgap (x i) (x j), hpow, hi', hj']
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
  have he := tendsto_nhds_unique ((hφ.tendsto y).comp hy) hxlim
  exact ⟨y, fun x ↦ he.trans_le (hle x)⟩

/-- **Coercive forms force reflexivity.** A real Banach space carrying a bounded form with
`α ‖v‖ ^ 2 ≤ B v v` and `α > 0` is reflexive. The symmetric part `C` of `B` is onto `V⋆`: the
minimizer `u` of `C v v / 2 - f v` solves `C u = f`. A bidual functional `Φ` is then evaluation
at the solution `x` of `C x = Φ ∘ C`. -/
theorem surjective_inclusionInDoubleDual_of_coercive [CompleteSpace V]
    (B : V →L[ℝ] StrongDual ℝ V) {α : ℝ} (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) :
    Surjective (inclusionInDoubleDual ℝ V) := by
  let C := (1 / 2 : ℝ) • (B + B.flip)
  have hC (x y : V) : C x y = (B x y + B y x) / 2 := by
    simp only [C, smul_apply, add_apply, flip_apply, smul_eq_mul]
    ring
  have hCc (v : V) : α * ‖v‖ ^ 2 ≤ C v v := by simpa only [hC, add_self_div_two] using hB v
  have hsur : Surjective C := fun f ↦ by
    obtain ⟨u, hu⟩ := C.exists_forall_energy_le_of_coercive hα hCc f
    refine ⟨u, ContinuousLinearMap.ext fun v ↦ sub_eq_zero.1 ?_⟩
    -- The quadratic `t ↦ t r + t ^ 2 c / 2` is nonnegative, so its linear coefficient vanishes.
    set r := C u v - f v
    set c := C v v
    have hc : 0 ≤ c := (mul_nonneg hα.le (sq_nonneg _)).trans (hCc v)
    have hsym : C v u = C u v := by rw [hC, hC, add_comm]
    have h := hu (u + (-r / (c + 1)) • v)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym] at h
    have : 0 < c + 1 := by linarith only [hc]
    have key : 0 ≤ -(r ^ 2 * (c + 2)) / (2 * (c + 1) ^ 2) := by
      rw [show -(r ^ 2 * (c + 2)) / (2 * (c + 1) ^ 2) =
        -r / (c + 1) * r + (-r / (c + 1)) ^ 2 * (c / 2) by field_simp; ring]
      linarith only [h]
    have : r ^ 2 * (c + 2) ≤ 0 := by
      rcases div_nonneg_iff.1 key with h' | h'
      · linarith only [h'.1]
      · exact absurd h'.2 (not_le.2 (by positivity))
    exact pow_eq_zero_iff two_ne_zero |>.1 <| le_antisymm
      (nonpos_of_mul_nonpos_left this (by linarith only [hc])) (sq_nonneg r)
  intro Φ
  obtain ⟨x, hx⟩ := hsur (Φ.comp C)
  refine ⟨x, ContinuousLinearMap.ext fun l ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hsur l
  rw [dual_def, hC y x, add_comm, ← hC, hx, comp_apply]

end Real

end ContinuousLinearMap
