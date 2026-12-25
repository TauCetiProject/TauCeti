/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.SesquilinearForm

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
* if `B` is symmetric, then the change of variables `w ↦ w - ½ B(w, w)`, with differential
  `v ↦ v - B(w, v)`, removes the first derivative of the metric.

These are the steps of the construction of osculating holomorphic coordinates in
`TauCeti.Geometry.Manifold.Complex.KahlerMetric.Osculation`.

## Main results

* `TauCeti.exists_apply_apply_eq_half_add`: existence of `B`.
* `TauCeti.exists_basis_hermitian_orthonormal`: a complex basis orthonormal for the Hermitian form.
* `TauCeti.apply_apply_left_add_apply_apply_right`: the metric splitting identity.
* `TauCeti.forall_apply_comm_iff_cyclic_sum_eq_zero`: the criterion for symmetry of `B`.
* `TauCeti.hasFDerivAt_apply_sub_apply_sub`: the quadratic change removes the first derivative.

## References

* W. Ballmann, *Lectures on Kähler Manifolds*, Theorem 4.17, pp. 47–48,
  <https://people.maths.ox.ac.uk/joyce/Nairobi2019/BallmannKahlerManifolds.pdf>.
-/

public section

open Complex ContinuousLinearMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : E →L[ℝ] E →L[ℝ] ℝ} {A : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}

/-- A positive definite form separates points. -/
private theorem eq_of_forall_apply_eq (hpos : ∀ v, v ≠ 0 → 0 < G v v) {a b : E}
    (h : ∀ u, G u a = G u b) : a = b := by
  by_contra hab
  have := hpos (a - b) (sub_ne_zero.2 hab)
  rw [map_sub, h, sub_self] at this
  exact this.false

/-- For a real bilinear form invariant under `i`, multiplication by `i` moves from the second slot
to the first with a sign. -/
private theorem apply_I_smul_right {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hI : ∀ u v, G (I • u) (I • v) = G u v) (u v : E) : G u (I • v) = -G (I • u) v := by
  have h := hI (I • u) v
  rw [smul_smul, I_mul_I, neg_one_smul, map_neg, neg_apply] at h
  rw [← h, neg_neg]

/-- **The complex bilinear part of the first derivative of a Hermitian metric.** Let `G` be a
positive definite real bilinear form on `E` and `A` a real trilinear form, with `G` and every `A(x,
·, ·)` invariant under `i`. There is a complex bilinear map `B : E × E → E` with
`G(u, B(x, v)) = ½ (A(x, u, v) + A(i x, i u, v))`. -/
theorem exists_apply_apply_eq_half_add [FiniteDimensional ℂ E]
    (hpos : ∀ v, v ≠ 0 → 0 < G v v) (hI : ∀ u v, G (I • u) (I • v) = G u v)
    (hA : ∀ x u v, A x (I • u) (I • v) = A x u v) :
    ∃ B : E →L[ℂ] E →L[ℂ] E, ∀ x u v, G u (B x v) = (A x u v + A (I • x) (I • u) v) / 2 := by
  have : FiniteDimensional ℝ E := .complexToReal E
  -- `v ↦ G (·, v)` is injective, hence surjective onto the dual of `E`.
  let T : E →ₗ[ℝ] E →L[ℝ] ℝ := G.flip.toLinearMap
  have hT : Function.Injective T := fun a b h ↦
    eq_of_forall_apply_eq hpos fun u ↦ DFunLike.congr_fun h u
  have hrank : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hT
  let J : E →L[ℝ] E := (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hex (x v : E) : ∃ c, ∀ u, G u c = (A x u v + A (I • x) (I • u) v) / 2 := by
    obtain ⟨c, hc⟩ := hsurj ((2⁻¹ : ℝ) • ((A x).flip v + ((A (I • x)).flip v).comp J))
    exact ⟨c, fun u ↦ (DFunLike.congr_fun hc u).trans (by simp [J]; ring)⟩
  choose β hβ using hex
  have hAI := fun x ↦ apply_I_smul_right (hA x)
  -- The pairing determines `β x v`, so linearity is checked after pairing with a vector `u`.
  let B₀ : E →ₗ[ℂ] E →ₗ[ℂ] E := LinearMap.mk₂ ℂ β
    (fun x y v ↦ eq_of_forall_apply_eq hpos fun u ↦ by simp [hβ]; ring)
    (fun c x v ↦ eq_of_forall_apply_eq hpos fun u ↦ by
      rw [← re_add_im c]
      simp only [add_smul, mul_smul, map_add, coe_smul, map_smul, hβ, add_apply, smul_apply,
        apply_I_smul_right hI, smul_eq_mul, smul_add, smul_comm I (_ : ℝ), smul_smul I I, I_mul_I,
        neg_smul, one_smul, map_neg, neg_apply]
      ring)
    (fun x v w ↦ eq_of_forall_apply_eq hpos fun u ↦ by simp [hβ]; ring)
    (fun c x v ↦ eq_of_forall_apply_eq hpos fun u ↦ by
      rw [← re_add_im c]
      simp only [add_smul, mul_smul, map_add, coe_smul, map_smul, hβ,
        apply_I_smul_right hI, hAI, smul_eq_mul, smul_smul I I, I_mul_I,
        neg_smul, one_smul, map_neg, neg_apply]
      ring)
  exact ⟨LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B₀),
    fun x u v ↦ hβ x v u⟩

/-- A positive definite symmetric real bilinear form `G` invariant under `i` has a complex basis
which is orthonormal for the Hermitian form `G(u, v) + i G(i u, v)`. -/
theorem exists_basis_hermitian_orthonormal [FiniteDimensional ℂ E]
    (hpos : ∀ v, v ≠ 0 → 0 < G v v) (hsymm : ∀ u v, G u v = G v u)
    (hI : ∀ u v, G (I • u) (I • v) = G u v) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E, ∀ i j,
      (⟨G (b i) (b j), G (I • b i) (b j)⟩ : ℂ) = if i = j then 1 else 0 := by
  have hr := apply_I_smul_right hI
  have hc (c : ℂ) (u : E) : c • u = c.re • u + c.im • I • u := by
    simpa [mul_smul] using (congrArg (· • u) (re_add_im c).symm).trans (add_smul _ _ u)
  let h : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (.id ℂ)
    (fun u v ↦ ⟨G u v, G (I • u) v⟩)
    (fun u u' v ↦ by apply Complex.ext <;> simp)
    (fun c u v ↦ by
      apply Complex.ext <;>
        simp [hc c, smul_comm I (_ : ℝ) (_ : E), smul_smul I I, sub_eq_add_neg])
    (fun u v v' ↦ by apply Complex.ext <;> simp)
    (fun c u v ↦ by
      apply Complex.ext <;> simp [hc c, smul_smul I I, hr, sub_eq_add_neg])
  have hh : h.IsSymm := ⟨fun u v ↦ by
    apply Complex.ext
    · simpa [h] using hsymm u v
    · simp [h, hsymm (I • u) v, hr]⟩
  exact hh.exists_basis_orthonormal fun v hv ↦ hpos v hv

section Compatible

variable {B : E →L[ℂ] E →L[ℂ] E}

/-- The metric splitting identity: if `A` is symmetric in its last two arguments, then
`G(B(x, u), v) + G(u, B(x, v)) = A(x, u, v)`. -/
theorem apply_apply_left_add_apply_apply_right (hsymm : ∀ u v, G u v = G v u)
    (hAsymm : ∀ x u v, A x u v = A x v u) (hA : ∀ x u v, A x (I • u) (I • v) = A x u v)
    (hB : ∀ x u v, G u (B x v) = (A x u v + A (I • x) (I • u) v) / 2) (x u v : E) :
    G (B x u) v + G u (B x v) = A x u v := by
  rw [hsymm, hB, hB, hAsymm x v u, hAsymm (I • x) (I • v) u, apply_I_smul_right (hA (I • x))]
  ring

/-- The complex bilinear map `B` is symmetric exactly when the cyclic sum of `A(x, i y, z)` over
`x, y, z` vanishes. When `A` is the first derivative at a point of a Hermitian metric, the cyclic
sum is the exterior derivative there of its fundamental form `g(i u, v)`. -/
theorem forall_apply_comm_iff_cyclic_sum_eq_zero (hsymm : ∀ u v, G u v = G v u)
    (hpos : ∀ v, v ≠ 0 → 0 < G v v) (hI : ∀ u v, G (I • u) (I • v) = G u v)
    (hAsymm : ∀ x u v, A x u v = A x v u) (hA : ∀ x u v, A x (I • u) (I • v) = A x u v)
    (hB : ∀ x u v, G u (B x v) = (A x u v + A (I • x) (I • u) v) / 2) :
    (∀ x v, B x v = B v x) ↔
      ∀ x y z, A x (I • y) z + A y (I • z) x + A z (I • x) y = 0 := by
  have hAI := fun x ↦ apply_I_smul_right (hA x)
  constructor
  · intro h x y z
    simp only [← apply_apply_left_add_apply_apply_right hsymm hAsymm hA hB, map_smul]
    rw [h z x, h y x, h z y, hsymm (I • B x y) z, hsymm (I • B y z) x, hsymm (I • B x z) y,
      apply_I_smul_right hI, apply_I_smul_right hI, apply_I_smul_right hI]
    ring
  · intro h x v
    refine eq_of_forall_apply_eq hpos fun u ↦ ?_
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
theorem hasFDerivAt_sub_half_smul_apply_apply (h : ∀ x v, B x v = B v x) (w : E) :
    HasFDerivAt (𝕜 := ℂ) (fun w ↦ w - (2⁻¹ : ℂ) • B w w) (ContinuousLinearMap.id ℂ E - B w) w := by
  have h₁ := (B.hasFDerivAt (x := w)).clm_apply (hasFDerivAt_id w)
  refine ((hasFDerivAt_id w).sub (h₁.const_smul (2⁻¹ : ℂ))).congr_fderiv ?_
  ext v
  have h₂ : (2⁻¹ : ℂ) • (B w v + B w v) = B w v := by
    rw [← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
  simpa [h v w] using h₂

/-- **The quadratic change of variables removes the first derivative.** Let `g` be a field of
bilinear forms with derivative `A` at `0`, and let `B` satisfy the metric splitting identity
`g₀(B(x, u), v) + g₀(u, B(x, v)) = A(x, u, v)`. Then the pullback of `g` along `w ↦ w - ½ B(w, w)`,
whose differential is `v ↦ v - B(w, v)` for symmetric `B`, has vanishing first derivative at `0`. -/
theorem hasFDerivAt_apply_sub_apply_sub {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : HasFDerivAt g A 0)
    (hB : ∀ x u v, g 0 (B x u) v + g 0 u (B x v) = A x u v) (u v : E) :
    HasFDerivAt (𝕜 := ℝ) (fun w ↦ g (w - (2⁻¹ : ℂ) • B w w) (u - B w u) (v - B w v)) 0 0 := by
  have hB' : HasFDerivAt (𝕜 := ℝ) (fun w ↦ B w) (B.restrictScalars ℝ) 0 :=
    (B.hasFDerivAt (x := 0)).restrictScalars ℝ
  have hv (v : E) : HasFDerivAt (𝕜 := ℝ) (fun w ↦ v - B w v) (-(B.flip v).restrictScalars ℝ) 0 := by
    simpa using ((B.flip v).hasFDerivAt (x := 0)).restrictScalars ℝ |>.const_sub v
  have hq : HasFDerivAt (𝕜 := ℝ) (fun w ↦ w - (2⁻¹ : ℂ) • B w w) (.id ℝ E) 0 := by
    have h₁ := ((B.hasFDerivAt (x := 0)).clm_apply (hasFDerivAt_id (0 : E))).const_smul (2⁻¹ : ℂ)
    refine (((hasFDerivAt_id (0 : E)).sub h₁).restrictScalars ℝ).congr_fderiv ?_
    ext; simp
  have hg' : HasFDerivAt (fun w ↦ g (w - (2⁻¹ : ℂ) • B w w)) (A.comp (.id ℝ E)) 0 :=
    HasFDerivAt.comp (g := g) 0 (by simpa using hg) hq
  refine ((hg'.clm_apply (hv u)).clm_apply (hv v)).congr_fderiv ?_
  ext x
  simp [← hB]

end Compatible

end TauCeti
