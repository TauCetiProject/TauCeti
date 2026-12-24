/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Splitting.Family
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.LinearAlgebra.LinearMap.Bordered

/-!
# Block borderings of a family of operators

Let `T x : E →L[𝕜] F` be a family of operators between normed spaces, and border each `T x` by a
fixed vector `c : F` and a fixed functional `ℓ : E →L[𝕜] 𝕜` to the block map
`(e, w) ↦ (T x e + w • c, ℓ e)` from `E × 𝕜` to `F × 𝕜`. The bordered family is continuous
wherever `T` is. When `T x₀` is an operator between Banach spaces with kernel the line through
`v` and range the kernel of a functional `φ`, and `ℓ v = 1` and `φ c = 1`, the block map of `T x₀`
is bijective (`LinearMap.bijective_coprod_smulRight_prod`), hence invertible by the open mapping
theorem, and so the block map of `T x` stays invertible for `x` near `x₀`. For a family of
Fredholm operators this is a kernel chart of the determinant line valid near `x₀`.

An operator `A : E → F` with a right inverse can also be bordered by constraints `ℓ : E → G` alone,
to `x ↦ (A x, ℓ x)`. When some `P : G → E` is nearly a right inverse of `ℓ` with values in the
kernel of `A`, this map has a right inverse whose norm is controlled by those of the right inverse
of `A`, of `ℓ` and of `P`, so uniformly along a family of operators with uniform bounds.

## Main results

* `ContinuousAt.coprod_smulRight_prod`: the bordered family is continuous at `x₀` when `T` is.
* `ContinuousAt.eventually_isInvertible_coprod_smulRight_prod`: near an operator with
  one-dimensional kernel and cokernel, the block bordering is invertible.
* `ContinuousLinearMap.exists_rightInverse_prod_of_norm_comp_le`: a bounded right inverse of an
  operator bordered by constraints, from an approximate one of the constraints in the kernel.
-/

public section

open LinearMap (ker range)

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace X] {T : X → E →L[𝕜] F} {x₀ : X}

/-- **Continuity of a block bordering.** If `T` is continuous at `x₀`, then so is the block
bordering `x ↦ ((e, w) ↦ (T x e + w • c, ℓ e))` by a fixed vector `c` and functional `ℓ`. -/
theorem ContinuousAt.coprod_smulRight_prod (hT : ContinuousAt T x₀) (c : F)
    (ℓ : StrongDual 𝕜 E) :
    ContinuousAt (fun x ↦ ((T x).coprod ((ContinuousLinearMap.id 𝕜 𝕜).smulRight c)).prod
      (ℓ ∘L ContinuousLinearMap.fst 𝕜 E 𝕜)) x₀ :=
  (ContinuousLinearMap.prodL 𝕜).continuous.continuousAt.comp
    ((hT.continuousLinearMapCoprod
      (continuousAt_const (y := (ContinuousLinearMap.id 𝕜 𝕜).smulRight c))).prodMk
      (continuousAt_const (y := ℓ ∘L ContinuousLinearMap.fst 𝕜 E 𝕜)))

/-- **Bordered kernel charts near an operator with one-dimensional kernel and cokernel.** Let
`T x₀` be an operator between Banach spaces with kernel the line through `v` and range the kernel
of `φ`, and let `ℓ v = 1` and `φ c = 1`. For a family `T` continuous at `x₀`, the block bordering
`(e, w) ↦ (T x e + w • c, ℓ e)` is invertible for every `x` near `x₀`. -/
theorem ContinuousAt.eventually_isInvertible_coprod_smulRight_prod [CompleteSpace 𝕜]
    [CompleteSpace E] [CompleteSpace F] (hT : ContinuousAt T x₀) {v : E}
    (hker : ker (T x₀ : E →ₗ[𝕜] F) = 𝕜 ∙ v) {φ : StrongDual 𝕜 F}
    (hrange : range (T x₀ : E →ₗ[𝕜] F) = ker (φ : F →ₗ[𝕜] 𝕜)) {ℓ : StrongDual 𝕜 E}
    (hℓ : ℓ v = 1) {c : F} (hc : φ c = 1) :
    ∀ᶠ x in nhds x₀, (((T x).coprod ((ContinuousLinearMap.id 𝕜 𝕜).smulRight c)).prod
      (ℓ ∘L ContinuousLinearMap.fst 𝕜 E 𝕜)).IsInvertible := by
  obtain ⟨U, hU, hx₀, h⟩ := ContinuousLinearMap.exists_isOpen_isInvertible_prod
    (A := fun x ↦ (T x).coprod ((ContinuousLinearMap.id 𝕜 𝕜).smulRight c))
    (q := ℓ ∘L ContinuousLinearMap.fst 𝕜 E 𝕜) (hT.continuousLinearMapCoprod continuousAt_const)
    (ContinuousLinearMap.isInvertible_iff_bijective.2
      (LinearMap.bijective_coprod_smulRight_prod (φ := (φ : F →ₗ[𝕜] 𝕜)) hker hrange hℓ hc))
  exact Filter.eventually_of_mem (hU.mem_nhds hx₀) h

namespace ContinuousLinearMap

/-- **Right inverses of an operator with constraints.** Let `Q` be a bounded linear right inverse
of `A : E → F`, and let `ℓ : E → G` be constraints. Suppose that `P : G → E` is nearly a right
inverse of `ℓ` with values in the kernel of `A`: `‖A ∘ P‖ ≤ δ` and `‖ℓ ∘ P - id‖ ≤ δ`. If
`‖Q‖ ≤ C`, `‖ℓ‖ ≤ L`, `‖P‖ ≤ m` and `δ (1 + L C) ≤ 1 / 2`, then `x ↦ (A x, ℓ x)` has a bounded
linear right inverse of norm at most `2 (C + m (1 + L C))`. Its restriction to `F × 0` is a right
inverse of `A` with range in the kernel of `ℓ`. -/
theorem exists_rightInverse_prod_of_norm_comp_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [CompleteSpace F] [CompleteSpace G] {A : E →L[𝕜] F} {ℓ : E →L[𝕜] G}
    {Q : F →L[𝕜] E} (hQ : A.comp Q = ContinuousLinearMap.id 𝕜 F) {P : G →L[𝕜] E} {C L m δ : ℝ}
    (hQC : ‖Q‖ ≤ C) (hℓ : ‖ℓ‖ ≤ L) (hP : ‖P‖ ≤ m) (hAP : ‖A.comp P‖ ≤ δ)
    (hℓP : ‖ℓ.comp P - ContinuousLinearMap.id 𝕜 G‖ ≤ δ) (hδ : δ * (1 + L * C) ≤ 1 / 2) :
    ∃ S : F × G →L[𝕜] E, (A.prod ℓ).comp S = ContinuousLinearMap.id 𝕜 (F × G) ∧
      ‖S‖ ≤ 2 * (C + m * (1 + L * C)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hQC
  have hL : 0 ≤ L := (norm_nonneg _).trans hℓ
  have hm : 0 ≤ m := (norm_nonneg _).trans hP
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hAP
  -- `c - ℓ (Q y)` is what remains of the constraint `c` after solving `A x = y` by `Q`.
  have hres (z : F × G) : ‖z.2 - ℓ (Q z.1)‖ ≤ (1 + L * C) * ‖z‖ := by
    have h₁ : ‖ℓ (Q z.1)‖ ≤ L * (C * ‖z‖) :=
      ℓ.le_of_opNorm_le_of_le hℓ (Q.le_of_opNorm_le_of_le hQC (_root_.norm_fst_le z))
    linarith [norm_sub_le z.2 (ℓ (Q z.1)), _root_.norm_snd_le z]
  set S₀ : F × G →L[𝕜] E := Q.comp (fst 𝕜 F G) + P.comp (snd 𝕜 F G - ℓ.comp (Q.comp (fst 𝕜 F G)))
  have hS₀ (z : F × G) : S₀ z = Q z.1 + P (z.2 - ℓ (Q z.1)) := rfl
  obtain ⟨S, hS, hSn⟩ := (A.prod ℓ).exists_rightInverse_of_norm_comp_sub_id_le_half S₀ (by
    refine (opNorm_le_bound _ (by positivity) fun z ↦ ?_).trans hδ
    have e : ((A.prod ℓ).comp S₀ - ContinuousLinearMap.id 𝕜 (F × G)) z =
        (A.comp P (z.2 - ℓ (Q z.1)),
          (ℓ.comp P - ContinuousLinearMap.id 𝕜 G) (z.2 - ℓ (Q z.1))) := by
      have h : A (Q z.1) = z.1 := congrArg (fun T ↦ T z.1) hQ
      refine Prod.ext ?_ ?_
      · simp [hS₀, h]
      · change ℓ (S₀ z) - z.2 = ℓ (P (z.2 - ℓ (Q z.1))) - (z.2 - ℓ (Q z.1))
        rw [hS₀, map_add]
        abel
    rw [e, mul_assoc]
    exact norm_prod_le_iff.2 ⟨(A.comp P).le_of_opNorm_le_of_le hAP (hres z),
      (ℓ.comp P - ContinuousLinearMap.id 𝕜 G).le_of_opNorm_le_of_le hℓP (hres z)⟩)
  refine ⟨S, hS, hSn.trans (mul_le_mul_of_nonneg_left
    (opNorm_le_bound _ (by positivity) fun z ↦ ?_) zero_le_two)⟩
  rw [hS₀, add_mul, mul_assoc m]
  exact (norm_add_le _ _).trans (add_le_add (Q.le_of_opNorm_le_of_le hQC (_root_.norm_fst_le z))
    (P.le_of_opNorm_le_of_le hP (hres z)))

end ContinuousLinearMap
