/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Variational.QuadraticEnergy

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

* `ContinuousLinearMap.existsUnique_starProjection_apply_sub_eq_zero`: the discrete inf-sup
  condition gives unique solvability on a finite-dimensional orthogonal Galerkin space.
* `ContinuousLinearMap.bijective_iff_infSup`: the **Banach–Nečas–Babuška theorem**. For `V`
  complete and `W` reflexive, `A` is bijective if and only if it satisfies the inf-sup condition
  with some `α > 0` and `a(v, w) = 0` for all `v` forces `w = 0`.
* `ContinuousLinearMap.norm_le_of_infSup`: the a priori bound `‖u‖ ≤ ‖ℓ‖ / α` for a solution of
  `A u = ℓ`.
* `ContinuousLinearMap.infSup_of_coercive`: a coercive real form, `α ‖v‖ ^ 2 ≤ a(v, v)`, satisfies
  both conditions of the theorem with the same constant `α`. The underlying estimate is
  `ContinuousLinearMap.mul_norm_le_norm_of_mul_sq_le` from the dual-space library:
  `α ‖v‖ ^ 2 ≤ f v` gives `α ‖v‖ ≤ ‖f‖`.
* `ContinuousLinearMap.bijective_of_coercive`: the **Lax–Milgram lemma** on a real Banach
  space. Unlike Mathlib's `IsCoercive.continuousLinearEquivOfBilin` it needs no inner product.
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

The reflexivity of a space with a coercive form is adapted from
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

/-- **Coercive forms force reflexivity.** A real Banach space carrying a bounded form with
`α ‖v‖ ^ 2 ≤ B v v` and `α > 0` is reflexive. -/
theorem surjective_inclusionInDoubleDual_of_coercive [CompleteSpace V]
    (B : V →L[ℝ] StrongDual ℝ V) {α : ℝ} (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) :
    Surjective (inclusionInDoubleDual ℝ V) := by
  -- The symmetric part is onto by the Dirichlet principle. Every bidual functional `Φ`
  -- is then evaluation at the solution of `C x = Φ ∘ C`.
  let C := (1 / 2 : ℝ) • (B + B.flip)
  have hC (x y : V) : C x y = (B x y + B y x) / 2 := by
    simp only [C, smul_apply, add_apply, flip_apply, smul_eq_mul]
    ring
  have hCs (x y : V) : C x y = C y x := by simp only [hC]; ring
  have hCc (v : V) : α * ‖v‖ ^ 2 ≤ C v v := by simpa only [hC, add_self_div_two] using hB v
  have hsur : Surjective C := fun f ↦ by
    obtain ⟨u, hu, -⟩ := C.existsUnique_isMinOn_quadraticEnergy_univ_of_coercive hα
      (fun v ↦ by simpa only [RCLike.re_to_real] using hCc v) f
    exact ⟨u, (C.isMinOn_quadraticEnergy_iff f
      (fun x y ↦ by simpa only [star_trivial] using hCs x y)
      (fun v ↦ (mul_nonneg hα.le (sq_nonneg _)).trans (hCc v))).1 hu⟩
  intro Φ
  obtain ⟨x, hx⟩ := hsur (Φ.comp C)
  refine ⟨x, ContinuousLinearMap.ext fun l ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hsur l
  simpa only [dual_def, hCs y x, comp_apply] using congr($hx y)

/-- **The Lax–Milgram lemma.** On a real Banach space `V`, a bounded coercive form
`α ‖v‖ ^ 2 ≤ B v v` with `α > 0` is a bijection `V → V⋆`: for every `ℓ ∈ V⋆` there is exactly
one `u` with `B u v = ℓ v` for all `v`. -/
theorem bijective_of_coercive [CompleteSpace V] (B : V →L[ℝ] StrongDual ℝ V)
    {α : ℝ} (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) : Bijective B := by
  have h := B.infSup_of_coercive hα hB
  exact (B.bijective_iff_infSup (B.surjective_inclusionInDoubleDual_of_coercive hα hB)).2
    ⟨⟨α, hα, h.1⟩, h.2⟩

end Real

section InnerProductSpace

open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Unique solvability of an orthogonal Galerkin method.** Let `B` satisfy the discrete
inf-sup condition `γ ‖v‖ ≤ ‖P B v‖` on a finite-dimensional subspace `X`, with `γ > 0` and `P`
the orthogonal projection onto `X`. Then for every `u` there is exactly one `u_h ∈ X` with
`P B (u - u_h) = 0`. -/
theorem existsUnique_starProjection_apply_sub_eq_zero (B : H →L[𝕜] H) (X : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 X] {γ : ℝ} (hγ : 0 < γ)
    (hstab : ∀ v : X, γ * ‖(v : H)‖ ≤ ‖X.starProjection (B v)‖) (u : H) :
    ∃! uh : X, X.starProjection (B (u - uh)) = 0 := by
  -- The Galerkin operator `v ↦ P B v` on `X` is injective, hence surjective.
  obtain ⟨L, hL⟩ : ∃ L : X →ₗ[𝕜] X, ∀ v : X, (L v : H) = X.starProjection (B v) :=
    ⟨X.orthogonalProjectionOnto.toLinearMap ∘ₗ B.toLinearMap ∘ₗ X.subtype,
      fun v ↦ (X.starProjection_apply (B v)).symm⟩
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv ↦ by
    have h := hstab v
    rw [← hL, hv, Submodule.coe_zero, norm_zero] at h
    exact Subtype.ext (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (v : H)])
      (norm_nonneg _)))
  obtain ⟨uh, huh⟩ := (LinearMap.injective_iff_surjective.1 hinj) (X.orthogonalProjectionOnto (B u))
  have key (v : X) : X.starProjection (B (u - v)) = 0 ↔ L v = X.orthogonalProjectionOnto (B u) := by
    simp only [map_sub, ← hL, Submodule.starProjection_apply, sub_eq_zero, Subtype.ext_iff]
    exact eq_comm
  exact ⟨uh, (key uh).2 huh, fun v hv ↦ hinj (((key v).1 hv).trans huh.symm)⟩

end InnerProductSpace

end ContinuousLinearMap
