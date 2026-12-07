/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Projected
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The curvature of the projected connection: the Gauss equation

Let `∇` be a smooth connection on a vector bundle `V` and `P` a smooth field of projections,
`P² = P`, splitting `V` into the image `P V` and the kernel `(1 - P) V`. The projected connection
`∇ᴾ = ∇ + (∇P)(1 - 2P)` (`CovariantDerivative.projected`) is the direct sum of the connections
`P ∘ ∇` and `(1 - P) ∘ ∇` induced on the two summands. This file computes its curvature.

**The Gauss equation.** For `a` in the image of `P`, with `R` the curvature of `∇`,

`Rᴾ(u, v) a = P (R(u, v) a) + [∇_u P, ∇_v P] a`,

and for `a` in the kernel of `P`,

`Rᴾ(u, v) a = (1 - P)(R(u, v) a) + [∇_u P, ∇_v P] a`

(`CovariantDerivative.curvatureTensor_projected_of_apply_eq_self`,
`CovariantDerivative.curvatureTensor_projected_of_apply_eq_zero`). So on every vector,

`Rᴾ(u, v) = P R(u, v) P + (1 - P) R(u, v) (1 - P) + [∇_u P, ∇_v P]`

(`CovariantDerivative.curvatureTensor_projected`). The derivative `∇_u P` exchanges the two
summands, since differentiating `P² = P` gives `(∇_u P) P = (1 - P)(∇_u P)`; the commutator
`[∇_u P, ∇_v P]` therefore preserves them. It is the quadratic term in the second fundamental
forms `P (∇P) (1 - P)` and `(1 - P) (∇P) P` of the two summands, as in the Gauss equation of a
submanifold, and the diagonal blocks `P R P` and `(1 - P) R (1 - P)` are the restrictions of the
ambient curvature. The proof applies the second-order computation
`∇ᴾ_u (∇ᴾ_Y σ) = P (∇_u (∇_Y σ) + (∇_u P)(∇_{Y x} P) σ)` for sections `σ` of the image
(`CovariantDerivative.projected_apply_projected_apply_of_apply_eq_self`) to the definition of the
curvature, and the identity `∇ᴾ = ∇^{1 - P}` (`CovariantDerivative.projected_one_sub`) to the
kernel.

**The curvature bound.** For a field of orthogonal projections, the two diagonal blocks are
orthogonal, so if `|R(u, v) s| ≤ K |u| |v| |s|` and the operator norm of `∇P` at the point is at
most `c₁`, then `|Rᴾ(u, v) s| ≤ (K + 2 c₁²) |u| |v| |s|`
(`CovariantDerivative.norm_curvatureTensor_projected_le`). On a symplectic four-manifold,
Taubes splits the positive spinors of the canonical `Spinᶜ` structure into the canonical line and
its complement. The splitting is not parallel when the almost Kähler metric is not Kähler, and the
two components of a solution of the large-parameter Seiberg–Witten equations satisfy a coupled
Ginzburg–Landau system in the projected connection. The bound reduces the curvature bounds on
`∇ᴾ` in Taubes's gradient estimate
(`TauCeti.SeibergWitten.innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le`)
to bounds on the curvature of the spinor connection and on `∇P`.

## Main results

* `CovariantDerivative.curvatureTensor_projected_of_apply_eq_self`,
  `CovariantDerivative.curvatureTensor_projected_of_apply_eq_zero`: the Gauss equation on the
  image and on the kernel of `P`.
* `CovariantDerivative.curvatureTensor_projected`: the curvature of `∇ᴾ` on every vector.
* `CovariantDerivative.norm_curvatureTensor_projected_le`: the bound
  `|Rᴾ(u, v) s| ≤ (K + 2 c₁²) |u| |v| |s|` for a field of orthogonal projections.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience,
  1969, Chapter VII, §3 (the equations of Gauss and Codazzi for subbundles).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section Gauss

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  {P : Π x : M, V x →L[ℝ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
  (hPP : ∀ y a, P y (P y a) = P y a)
include hP hPP

omit [FiniteDimensional ℝ E] [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- For a field of projections and `a` in the image of `P`, `(∇_u P)(∇_v P) a` lies in the image
of `P` again: `∇_v P` maps the image into the kernel, and `∇_u P` maps the kernel into the
image. -/
private theorem apply_hom_apply_hom_apply_of_apply_eq_self (x : M) (u v : TangentSpace I x)
    {a : V x} (ha : P x a = a) :
    P x (cov.hom cov P x u (cov.hom cov P x v a)) = cov.hom cov P x u (cov.hom cov P x v a) := by
  have hPd := hP.mdifferentiable (by simp) x
  refine cov.apply_hom_apply_eq_self_of_apply_eq_zero hPP hPd u ?_
  have h := cov.hom_apply_apply_eq_sub hPP hPd v a
  rw [ha] at h
  rw [← sub_eq_self, ← h]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The Gauss equation for the curvature operator on smooth fields and a smooth section of the
image of `P`. -/
private theorem curvatureOperator_projected_of_apply_eq_self {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ))
    (hPσ : ∀ y, P y (σ y) = σ y) (x : M) :
    (cov.projected P).curvatureOperator X Y σ x =
      P x (cov.curvatureOperator X Y σ x) +
        (cov.hom cov P x (X x) (cov.hom cov P x (Y x) (σ x)) -
          cov.hom cov P x (Y x) (cov.hom cov P x (X x) (σ x))) := by
  rw [curvatureOperator_apply, curvatureOperator_apply,
    cov.projected_apply_projected_apply_of_apply_eq_self hP hPP hσ hPσ hY,
    cov.projected_apply_projected_apply_of_apply_eq_self hP hPP hσ hPσ hX,
    cov.projected_apply_of_apply_eq_self hPσ (hP.mdifferentiable (by simp) x)
      (hσ.mdifferentiable (by simp) x),
    map_add, map_add, apply_hom_apply_hom_apply_of_apply_eq_self cov hP hPP x _ _ (hPσ x),
    apply_hom_apply_hom_apply_of_apply_eq_self cov hP hPP x _ _ (hPσ x)]
  simp only [map_sub]
  abel

/-- **The Gauss equation on the image of `P`.** For a smooth field of projections `P` and `a` in
the image of `P`, the curvature of the projected connection is
`Rᴾ(u, v) a = P (R(u, v) a) + [∇_u P, ∇_v P] a`. -/
theorem curvatureTensor_projected_of_apply_eq_self (x : M) (u v : TangentSpace I x) {a : V x}
    (ha : P x a = a) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).curvatureTensor x u v a =
      P x (cov.curvatureTensor x u v a) +
        (cov.hom cov P x u (cov.hom cov P x v a) - cov.hom cov P x v (cov.hom cov P x u a)) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I F ∞ a
  -- Replace `τ` by its projection `P τ`, a smooth section of the image with the same value at `x`.
  have hσ : CMDiff ∞ (T% fun y ↦ P y (τ y)) := hP.clm_bundle_apply hτ
  have h := curvatureOperator_projected_of_apply_eq_self cov hP hPP hX hY hσ
    (fun y ↦ hPP y (τ y)) x
  rw [← curvatureTensor_apply _ x hX hY hσ, ← curvatureTensor_apply _ x hX hY hσ] at h
  simpa only [ha] using h

/-- **The Gauss equation on the kernel of `P`.** For a smooth field of projections `P` and `a` in
the kernel of `P`, the curvature of the projected connection is
`Rᴾ(u, v) a = (1 - P)(R(u, v) a) + [∇_u P, ∇_v P] a`. -/
theorem curvatureTensor_projected_of_apply_eq_zero (x : M) (u v : TangentSpace I x) {a : V x}
    (ha : P x a = 0) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).curvatureTensor x u v a =
      cov.curvatureTensor x u v a - P x (cov.curvatureTensor x u v a) +
        (cov.hom cov P x u (cov.hom cov P x v a) - cov.hom cov P x v (cov.hom cov P x u a)) := by
  have h := cov.curvatureTensor_projected_of_apply_eq_self (P := 1 - P)
    (TauCeti.contMDiff_id_endomorphism.sub_section hP) (fun y a ↦ by simp [hPP]) x u v
    (a := a) (by simp [ha])
  simpa only [projected_one_sub, hom_one_sub, neg_apply, map_neg, neg_neg, Pi.sub_apply,
    Pi.one_apply, sub_apply, one_apply_eq_self, neg_sub_neg] using h

/-- **The curvature of the projected connection.** For a smooth field of projections `P`,
`Rᴾ(u, v) = P R(u, v) P + (1 - P) R(u, v) (1 - P) + [∇_u P, ∇_v P]`. -/
theorem curvatureTensor_projected (x : M) (u v : TangentSpace I x) (a : V x) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).curvatureTensor x u v a =
      P x (cov.curvatureTensor x u v (P x a)) +
        (cov.curvatureTensor x u v (a - P x a) - P x (cov.curvatureTensor x u v (a - P x a))) +
        (cov.hom cov P x u (cov.hom cov P x v a) - cov.hom cov P x v (cov.hom cov P x u a)) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have h₁ := cov.curvatureTensor_projected_of_apply_eq_self hP hPP x u v (hPP x a)
  have h₂ := cov.curvatureTensor_projected_of_apply_eq_zero hP hPP x u v
    (a := a - P x a) (by rw [map_sub, hPP, sub_self])
  rw [show a = P x a + (a - P x a) by abel, map_add, h₁, h₂]
  simp only [map_sub, add_sub_cancel]
  abel

end Gauss

section Bound

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  {P : Π x : M, V x →L[ℝ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
  (hPP : ∀ y a, P y (P y a) = P y a)

include hP hPP in
/-- **The curvature bound for the projected connection.** Let `P` be a smooth field of
projections, self-adjoint at `x`. If the curvature of `∇` satisfies
`|R(u, v) s| ≤ K |u| |v| |s|` at `x` and the operator norm of `∇P` at `x` is at most `c₁`, then
the curvature of the projected connection satisfies `|Rᴾ(u, v) s| ≤ (K + 2 c₁²) |u| |v| |s|`
at `x`. -/
theorem norm_curvatureTensor_projected_le {x : M}
    (hPadj : ∀ a b, inner ℝ (P x a) b = inner ℝ a (P x b)) {K c₁ : ℝ}
    (hR : ∀ u v s, ‖cov.curvatureTensor x u v s‖ ≤ K * ‖u‖ * ‖v‖ * ‖s‖)
    (hP₁ : ‖cov.hom cov P x‖ ≤ c₁) (u v : TangentSpace I x) (s : V x) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖(cov.projected P).curvatureTensor x u v s‖ ≤ (K + 2 * c₁ ^ 2) * ‖u‖ * ‖v‖ * ‖s‖ := by
  have := ContMDiffCovariantDerivative.projected cov hP
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rw [cov.curvatureTensor_projected hP hPP]
  set R := cov.curvatureTensor x u v
  set A := cov.hom cov P x
  set t := K * ‖u‖ * ‖v‖
  have ht : 0 ≤ t := by
    by_contra! h
    nlinarith [hR u v s, norm_nonneg (R s), norm_pos_iff.2 hs0]
  -- `P` is a self-adjoint projection, so `P b ⟂ c - P c` and `|b|² = |P b|² + |b - P b|²`.
  have horth (b c : V x) : inner ℝ (P x b) (c - P x c) = 0 := by
    rw [hPadj, map_sub, hPP, sub_self, inner_zero_right]
  have hsq (b : V x) : ‖b‖ ^ 2 = ‖P x b‖ ^ 2 + ‖b - P x b‖ ^ 2 := by
    rw [sq, sq, sq, ← norm_add_sq_eq_norm_sq_add_norm_sq_real (horth b b), add_sub_cancel]
  have hle (b : V x) : ‖P x b‖ ≤ ‖b‖ ∧ ‖b - P x b‖ ≤ ‖b‖ := by
    have := hsq b
    constructor <;> nlinarith [norm_nonneg b, norm_nonneg (P x b), norm_nonneg (b - P x b)]
  -- The diagonal blocks `P R P s` and `(1 - P) R (1 - P) s` are orthogonal, each bounded by
  -- `t = K |u| |v|` times the norm of the corresponding component of `s`, so their sum is bounded
  -- by `t |s|`.
  set y₁ := P x (R (P x s))
  set y₂ := R (s - P x s) - P x (R (s - P x s))
  have h₁ : ‖y₁‖ ≤ t * ‖P x s‖ := (hle _).1.trans (hR u v _)
  have h₂ : ‖y₂‖ ≤ t * ‖s - P x s‖ := (hle _).2.trans (hR u v _)
  have hy : ‖y₁ + y₂‖ ^ 2 ≤ (t * ‖s‖) ^ 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real (horth (R (P x s)) (R (s - P x s))),
      mul_pow, hsq s]
    nlinarith [mul_le_mul h₁ h₁ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _)),
      mul_le_mul h₂ h₂ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))]
  have hy₁₂ : ‖y₁ + y₂‖ ≤ t * ‖s‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).1 hy
  -- The commutator `[∇_u P, ∇_v P] s` is bounded by `2 c₁² |u| |v| |s|`.
  have hAA (w w' : TangentSpace I x) : ‖A w (A w' s)‖ ≤ c₁ ^ 2 * ‖w‖ * ‖w'‖ * ‖s‖ := by
    have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
    calc ‖A w (A w' s)‖ ≤ ‖A‖ * ‖w‖ * ‖A w' s‖ := A.le_opNorm₂ _ _
      _ ≤ c₁ * ‖w‖ * (c₁ * ‖w'‖ * ‖s‖) := by
        gcongr
        exact (A.le_opNorm₂ _ _).trans (by gcongr)
      _ = c₁ ^ 2 * ‖w‖ * ‖w'‖ * ‖s‖ := by ring
  calc ‖y₁ + y₂ + (A u (A v s) - A v (A u s))‖
      ≤ ‖y₁ + y₂‖ + (‖A u (A v s)‖ + ‖A v (A u s)‖) :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ t * ‖s‖ + (c₁ ^ 2 * ‖u‖ * ‖v‖ * ‖s‖ + c₁ ^ 2 * ‖v‖ * ‖u‖ * ‖s‖) := by
        gcongr
        exacts [hAA u v, hAA v u]
    _ = (K + 2 * c₁ ^ 2) * ‖u‖ * ‖v‖ * ‖s‖ := by ring

end Bound

end CovariantDerivative
