/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension.Basic

/-!
# Supporting hyperplanes and secant interpolation

For vertex data in a closed half-space, a convex combination lies in its supporting hyperplane
exactly when every vertex of positive weight does. Consequently, if the inverse image of the
hyperplane under a map is determined by the vertices of its carrier, interpolation with the
secant map preserves that inverse image exactly. This is the boundary invariant needed when
straightening an embedded complex in a half-space chart.
-/

public section

open Set Function AbstractSimplicialComplex

namespace LinearMap

section AddCommMonoid

variable {ι E : Type*} [AddCommMonoid E] [Module ℝ E] {K : AbstractSimplicialComplex ι}

/-- A linear extension of vertex data in a half-space meets its supporting hyperplane exactly
on the faces all of whose vertices lie in the hyperplane. Only vertices of positive weight at
the point in question are involved. -/
theorem apply_linearExtension_eq_iff_of_le (ℓ : E →ₗ[ℝ] ℝ) (p : ι → E) {c : ℝ}
    (x : Realization K) (hp : ∀ v ∈ x.val.support, c ≤ ℓ (p v)) :
    ℓ (K.linearExtension p x) = c ↔ ∀ v ∈ x.val.support, ℓ (p v) = c := by
  classical
  have hsum : ℓ (K.linearExtension p x) = ∑ v ∈ x.val.support, x.val v * ℓ (p v) := by
    simp only [linearExtension_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_smul, smul_eq_mul]
  have hc : ∑ v ∈ x.val.support, x.val v * c = c := by
    rw [← Finset.sum_mul, Realization.sum_eq_one_of_support_subset K x subset_rfl, one_mul]
  rw [hsum]
  constructor
  · intro hx v hv
    have heq := (Finset.sum_eq_sum_iff_of_le fun u hu =>
      mul_le_mul_of_nonneg_left (hp u hu) (Realization.nonneg K x u)).mp (hc.trans hx.symm)
    exact (mul_left_cancel₀ (Realization.pos_of_mem_support K x hv).ne' (heq v hv)).symm
  · intro hx
    simpa only [Finset.sum_congr rfl fun v hv => congrArg (x.val v * ·) (hx v hv)] using hc

end AddCommMonoid

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] {K : AbstractSimplicialComplex ι}

/-- Interpolating with a secant map preserves the inverse image of a supporting hyperplane
when that inverse image is determined by the vertices of the carrier. The interpolation
parameter may vary arbitrarily in the unit interval; no smoothness is needed. -/
theorem apply_lineMap_secantMap_eq_iff_of_le (ℓ : E →ₗ[ℝ] ℝ) (f : Realization K → E) {c : ℝ}
    (x : Realization K) (hx : c ≤ ℓ (f x))
    (hv : ∀ v ∈ x.val.support, c ≤ ℓ (f (vertex K v)))
    (hface : ℓ (f x) = c ↔ ∀ v ∈ x.val.support, ℓ (f (vertex K v)) = c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ℓ (AffineMap.lineMap (f x) (K.secantMap f x) t) = c ↔ ℓ (f x) = c := by
  have hsec : ℓ (K.secantMap f x) = c ↔ ℓ (f x) = c := by
    simpa only [linearExtension_apply, Finsupp.linearCombination_apply, secantMap_apply] using
      (ℓ.apply_linearExtension_eq_iff_of_le (fun v => f (vertex K v)) x hv).trans hface.symm
  have hbound : c ≤ ℓ (K.secantMap f x) :=
    (convex_halfSpace_ge ℓ.isLinear c).secantMap_mem hv
  rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  constructor
  · intro heq
    by_contra hne
    have ha : c < ℓ (f x) := hx.lt_of_ne' hne
    have hb : c < ℓ (K.secantMap f x) := hbound.lt_of_ne' (hsec.not.mpr hne)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.le),
      mul_nonneg ht.1 (sub_nonneg.mpr hb.le)]
  · intro hx
    rw [hx, hsec.mpr hx]
    ring

/-- The hyperplane preservation property for secant interpolation also holds after a change
of realization coordinates affine on every simplex, such as a subdivision map. The hypothesis
on carriers is imposed on the original map, before changing coordinates. -/
theorem apply_lineMap_secantMap_comp_eq_iff_of_le {κ : Type*} {L : AbstractSimplicialComplex κ}
    (ℓ : E →ₗ[ℝ] ℝ) (f : Realization K → E) {c : ℝ} (hf : ∀ x, c ≤ ℓ (f x))
    (hface : ∀ x, ℓ (f x) = c ↔ ∀ v ∈ x.val.support, ℓ (f (vertex K v)) = c)
    (φ : Realization L → Realization K)
    (hφ : ∀ x, (φ x).val = L.linearExtension (fun v => (φ (vertex L v)).val) x)
    (x : Realization L) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ℓ (AffineMap.lineMap (f (φ x)) (L.secantMap (f ∘ φ) x) t) = c ↔ ℓ (f (φ x)) = c := by
  classical
  apply ℓ.apply_lineMap_secantMap_eq_iff_of_le (f ∘ φ) x (hf _) (fun v _ => hf _) _ ht
  rw [Function.comp_apply, hface, hφ, support_linearExtension]
  constructor
  · intro hy v hv
    rw [Function.comp_apply, hface]
    exact fun u hu => hy u (Finset.mem_biUnion.mpr ⟨v, hv, hu⟩)
  · intro hy u hu
    obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp hu
    exact (hface _).mp (hy v hv) u hu

end LinearMap
