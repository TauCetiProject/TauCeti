/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Complex.LeviForm

/-!
# Linear algebra of osculating holomorphic coordinates

Let `G` be the value at a point of a Hermitian metric on a complex vector space `E`, read as a real
bilinear form with `G(i u, i v) = G(u, v)`, and let `A(x, u, v)` be the first derivative of the
metric at that point in the direction `x`. The Hermitian form of `G` is `G(u, v) + i G(i u, v)`,
conjugate linear in the first slot. This file constructs the complex bilinear map `B` with
`G(u, B(x, v)) = ½ (A(x, u, v) + A(i x, i u, v))` and shows that

* `A(x, u, v) = G(B(x, u), v) + G(u, B(x, v))`;
* `B` is symmetric exactly when the cyclic sum of `A(x, i y, z)`, which is the exterior derivative
  of the fundamental form, vanishes;
* if `B` is symmetric, then the change of variables `w ↦ w - ½ B(w, w)` has differential
  `v ↦ v - B(w, v)` at `w`.

By the first identity, the change of variables removes the first derivative of the metric.

These are the steps of the construction of osculating holomorphic coordinates in
`TauCeti.Geometry.Manifold.Complex.KahlerMetric.Osculation`.

## Main results

* `TauCeti.exists_apply_apply_eq_add_div_two`: existence of `B`.
* `TauCeti.apply_apply_left_add_apply_apply_right`: the metric splitting identity.
* `TauCeti.forall_apply_comm_iff_cyclic_sum_eq_zero`: the criterion for symmetry of `B`.
* `ContinuousLinearMap.hasFDerivAt_sub_half_smul_apply_apply`: the differential of the quadratic
  change of variables.

## References

* W. Ballmann, *Lectures on Kähler Manifolds*, Theorem 4.17, pp. 47–48,
  <https://people.maths.ox.ac.uk/joyce/Nairobi2019/BallmannKahlerManifolds.pdf>.
-/

public section

open Complex ContinuousLinearMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : E →L[ℝ] E →L[ℝ] ℝ} {A : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}

/-- Vectors on which a nondegenerate form `G` takes the same values in the second slot are equal. -/
private theorem eq_of_forall_apply_eq (hG : G.toBilinForm.Nondegenerate) {a b : E}
    (h : ∀ u, G u a = G u b) : a = b :=
  sub_eq_zero.1 (hG.2 _ fun u ↦ by simp [h u])

/-- **The complex bilinear part of the first derivative of a Hermitian metric.** Let `G` be a
nondegenerate real bilinear form on `E` and `A` a real trilinear form, with `G` and every `A(x,
·, ·)` invariant under `i`. There is a complex bilinear map `B : E × E → E` with
`G(u, B(x, v)) = ½ (A(x, u, v) + A(i x, i u, v))`. -/
theorem exists_apply_apply_eq_add_div_two [FiniteDimensional ℂ E]
    (hG : G.toBilinForm.Nondegenerate) (hI : ∀ u v, G (I • u) (I • v) = G u v)
    (hA : ∀ x u v, A x (I • u) (I • v) = A x u v) :
    ∃ B : E →L[ℂ] E →L[ℂ] E, ∀ x u v, G u (B x v) = (A x u v + A (I • x) (I • u) v) / 2 := by
  have : FiniteDimensional ℝ E := .complexToReal E
  -- `v ↦ G (·, v)` is an isomorphism from `E` to its dual.
  let D := G.toBilinForm.flip.toDual hG.flip
  let J : E →L[ℝ] E := (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hex (x v : E) : ∃ c, ∀ u, G u c = (A x u v + A (I • x) (I • u) v) / 2 :=
    ⟨D.symm ((2⁻¹ : ℝ) • ((A x).flip v + ((A (I • x)).flip v).comp J)).toLinearMap, fun u ↦
      (LinearMap.BilinForm.apply_toDual_symm_apply (B := G.toBilinForm.flip) _ u).trans
        (by simp [J]; ring)⟩
  choose β hβ using hex
  have hGI : ∀ u v, G u (I • v) = -G (I • u) v :=
    LinearMap.BilinForm.apply_I_smul_right (B := G.toBilinForm) hI
  have hAI (x : E) : ∀ u v, A x u (I • v) = -A x (I • u) v :=
    LinearMap.BilinForm.apply_I_smul_right (B := (A x).toBilinForm) (hA x)
  -- The pairing determines `β x v`, so linearity is checked after pairing with a vector `u`.
  let B₀ : E →ₗ[ℂ] E →ₗ[ℂ] E := LinearMap.mk₂ ℂ β
    (fun x y v ↦ eq_of_forall_apply_eq hG fun u ↦ by simp [hβ]; ring)
    (fun c x v ↦ eq_of_forall_apply_eq hG fun u ↦ by
      rw [← re_add_im c]
      simp only [add_smul, mul_smul, map_add, coe_smul, map_smul, hβ, add_apply, smul_apply,
        hGI, smul_eq_mul, smul_add, smul_comm I (_ : ℝ), smul_smul I I, I_mul_I,
        neg_smul, one_smul, map_neg, neg_apply]
      ring)
    (fun x v w ↦ eq_of_forall_apply_eq hG fun u ↦ by simp [hβ]; ring)
    (fun c x v ↦ eq_of_forall_apply_eq hG fun u ↦ by
      rw [← re_add_im c]
      simp only [add_smul, mul_smul, map_add, coe_smul, map_smul, hβ,
        hGI, hAI, smul_eq_mul, smul_smul I I, I_mul_I,
        neg_smul, one_smul, map_neg, neg_apply]
      ring)
  exact ⟨LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B₀),
    fun x u v ↦ hβ x v u⟩

section Compatible

variable {B : E →L[ℂ] E →L[ℂ] E}

/-- The metric splitting identity: if `A` is symmetric in its last two arguments, then
`G(B(x, u), v) + G(u, B(x, v)) = A(x, u, v)`. -/
theorem apply_apply_left_add_apply_apply_right (hsymm : ∀ u v, G u v = G v u)
    (hAsymm : ∀ x u v, A x u v = A x v u) (hA : ∀ x u v, A x (I • u) (I • v) = A x u v)
    (hB : ∀ x u v, G u (B x v) = (A x u v + A (I • x) (I • u) v) / 2) (x u v : E) :
    G (B x u) v + G u (B x v) = A x u v := by
  have hAI : ∀ u v, A (I • x) u (I • v) = -A (I • x) (I • u) v :=
    LinearMap.BilinForm.apply_I_smul_right (B := (A (I • x)).toBilinForm) (hA (I • x))
  rw [hsymm, hB, hB, hAsymm x v u, hAsymm (I • x) (I • v) u, hAI]
  ring

/-- The complex bilinear map `B` is symmetric exactly when the cyclic sum of `A(x, i y, z)` over
`x, y, z` vanishes. When `A` is the first derivative at a point of a Hermitian metric, the cyclic
sum is the exterior derivative there of its fundamental form `g(i u, v)`. -/
theorem forall_apply_comm_iff_cyclic_sum_eq_zero (hsymm : ∀ u v, G u v = G v u)
    (hG : G.toBilinForm.Nondegenerate) (hI : ∀ u v, G (I • u) (I • v) = G u v)
    (hAsymm : ∀ x u v, A x u v = A x v u) (hA : ∀ x u v, A x (I • u) (I • v) = A x u v)
    (hB : ∀ x u v, G u (B x v) = (A x u v + A (I • x) (I • u) v) / 2) :
    (∀ x v, B x v = B v x) ↔
      ∀ x y z, A x (I • y) z + A y (I • z) x + A z (I • x) y = 0 := by
  have hGI : ∀ u v, G u (I • v) = -G (I • u) v :=
    LinearMap.BilinForm.apply_I_smul_right (B := G.toBilinForm) hI
  have hAI (x : E) : ∀ u v, A x u (I • v) = -A x (I • u) v :=
    LinearMap.BilinForm.apply_I_smul_right (B := (A x).toBilinForm) (hA x)
  constructor
  · intro h x y z
    simp only [← apply_apply_left_add_apply_apply_right hsymm hAsymm hA hB, map_smul]
    rw [h z x, h y x, h z y, hsymm (I • B x y) z, hsymm (I • B y z) x, hsymm (I • B x z) y,
      hGI, hGI, hGI]
    ring
  · intro h x v
    refine eq_of_forall_apply_eq hG fun u ↦ ?_
    rw [hB, hB]
    have h₁ := h x (I • u) v
    have h₂ := h (I • x) (I • u) (I • v)
    simp only [smul_smul I I, I_mul_I, neg_smul, one_smul, map_neg, neg_apply, hAI, neg_neg]
      at h₁ h₂
    rw [hAsymm v x u] at h₁
    rw [hAsymm (I • v) (I • u) x, hAI]
    linarith

variable (B) in
/-- For a symmetric complex bilinear map `B`, the quadratic map `w ↦ w - ½ B(w, w)` has complex
derivative `v ↦ v - B(w, v)` at `w`. -/
theorem _root_.ContinuousLinearMap.hasFDerivAt_sub_half_smul_apply_apply
    (h : ∀ x v, B x v = B v x) (w : E) :
    HasFDerivAt (𝕜 := ℂ) (fun w ↦ w - (2⁻¹ : ℂ) • B w w) (ContinuousLinearMap.id ℂ E - B w) w := by
  have h₁ := (B.hasFDerivAt (x := w)).clm_apply (hasFDerivAt_id w)
  refine ((hasFDerivAt_id w).sub (h₁.const_smul (2⁻¹ : ℂ))).congr_fderiv ?_
  ext v
  have h₂ : (2⁻¹ : ℂ) • (B w v + B w v) = B w v := by
    rw [← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
  simpa [h v w] using h₂

end Compatible

end TauCeti
