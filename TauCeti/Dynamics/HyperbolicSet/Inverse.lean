/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Uniqueness
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Inverses and iterates of hyperbolic sets

Let `Λ` carry a hyperbolic splitting `T_xM = E^s_x ⊕ E^u_x` of a `C¹` diffeomorphism `f`, with
constants `C` and `λ`. The differentials of `f` and of all its iterates carry the stable and
unstable subspaces at `x` onto those at the image point
(`TauCeti.HyperbolicSplitting.map_stable_iterate`, `map_unstable_iterate`).

* If `f⁻¹` also maps `Λ` into itself, the same subspaces with `E^s` and `E^u` exchanged form a
  hyperbolic splitting of `f⁻¹` with the same constants (`TauCeti.HyperbolicSplitting.symm`, from
  `TauCeti.Dynamics.HyperbolicSet.Uniqueness`).
* For `k ≥ 1` and a diffeomorphism `g` with `g = fᵏ`, the same subspaces form a hyperbolic
  splitting of `g` with constant `C` and rate `λᵏ` (`TauCeti.HyperbolicSplitting.iterate`).

Hence a hyperbolic set of `f` is a hyperbolic set of `f⁻¹` and of every positive iterate of `f`,
and the inverse and the positive iterates of an Anosov diffeomorphism are Anosov.

## Main results

* `TauCeti.HyperbolicSplitting.iterate`: the splitting of an iterate.
* `TauCeti.IsHyperbolicSet.symm`, `TauCeti.IsAnosov.symm`: hyperbolicity passes to the inverse.
* `TauCeti.IsHyperbolicSet.iterate`, `TauCeti.IsAnosov.iterate`: hyperbolicity passes to positive
  iterates.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The differentials of the iterates of `f` carry a family of subspaces over `Λ` onto itself
when the differential of `f` does. -/
private theorem map_iterate_of_map (hΛ : MapsTo f Λ Λ)
    (P : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
    (hP : ∀ x : Λ, (P x).map (mfderiv I I f x).toLinearMap = P ⟨f x, hΛ x.property⟩)
    (n : ℕ) (x : Λ) :
    (P x).map (mfderiv I I (⇑f)^[n] x).toLinearMap = P ⟨(⇑f)^[n] x, hΛ.iterate n x.property⟩ := by
  induction n generalizing x with
  | zero =>
    simp only [iterate_zero, mfderiv_id, ContinuousLinearMap.coe_id]
    exact (Submodule.map_id _).trans (tangentSubspace_congr P rfl)
  | succ n ih =>
    have hd : MDifferentiableAt I I (⇑f)^[n] x :=
      ((f.contMDiff.iterate n).mdifferentiable one_ne_zero) x
    have hD : mfderiv I I (⇑f)^[n + 1] x =
        (mfderiv I I f ((⇑f)^[n] x)).comp (mfderiv I I (⇑f)^[n] x) := by
      rw [iterate_succ']
      exact mfderiv_comp (x : M) (f.mdifferentiable one_ne_zero _) hd
    rw [hD, ContinuousLinearMap.toLinearMap_comp]
    refine (Submodule.map_comp _ _ _).trans ?_
    rw [ih x]
    exact (hP ⟨(⇑f)^[n] x, hΛ.iterate n x.property⟩).trans
      (tangentSubspace_congr P (iterate_succ_apply' f n x).symm)

namespace HyperbolicSplitting

/-- The differential of `fⁿ` carries `E^s_x` onto `E^s_(fⁿx)`. -/
theorem map_stable_iterate (S : HyperbolicSplitting I f Λ) (n : ℕ) (x : Λ) :
    (S.stable x).map (mfderiv I I (⇑f)^[n] x).toLinearMap =
      S.stable ⟨(⇑f)^[n] x, S.mapsTo.iterate n x.property⟩ :=
  map_iterate_of_map S.mapsTo S.stable S.map_stable n x

/-- The differential of `fⁿ` carries `E^u_x` onto `E^u_(fⁿx)`. -/
theorem map_unstable_iterate (S : HyperbolicSplitting I f Λ) (n : ℕ) (x : Λ) :
    (S.unstable x).map (mfderiv I I (⇑f)^[n] x).toLinearMap =
      S.unstable ⟨(⇑f)^[n] x, S.mapsTo.iterate n x.property⟩ :=
  map_iterate_of_map S.mapsTo S.unstable S.map_unstable n x

/-- **Iterates of a hyperbolic splitting.** For `k ≥ 1` and a diffeomorphism `g = fᵏ`, a
hyperbolic splitting of `f` over `Λ` is one of `g` with the same subspaces, the same constant `C`
and rate `λᵏ`. -/
@[expose, simps]
def iterate (S : HyperbolicSplitting I f Λ) {g : M ≃ₘ^1⟮I, I⟯ M} {k : ℕ} (hk : k ≠ 0)
    (hg : ⇑g = (⇑f)^[k]) : HyperbolicSplitting I g Λ where
  C := S.C
  rate := S.rate ^ k
  stable := S.stable
  unstable := S.unstable
  mapsTo := by rw [hg]; exact S.mapsTo.iterate k
  C_pos := S.C_pos
  rate_pos := pow_pos S.rate_pos k
  rate_lt_one := pow_lt_one₀ S.rate_pos.le S.rate_lt_one hk
  isCompl := S.isCompl
  map_stable x := by
    rw [show mfderiv I I g x = mfderiv I I (⇑f)^[k] x by rw [hg]]
    exact (S.map_stable_iterate k x).trans (S.stable_congr (by simp [hg]))
  map_unstable x := by
    rw [show mfderiv I I g x = mfderiv I I (⇑f)^[k] x by rw [hg]]
    exact (S.map_unstable_iterate k x).trans (S.unstable_congr (by simp [hg]))
  norm_stable_le x n v hv := by
    rw [hg, ← iterate_mul, ← pow_mul]
    exact S.norm_stable_le x (k * n) v hv
  norm_unstable_le x n v hv := by
    rw [Diffeomorph.coe_symm_eq_iterate hg, ← iterate_mul, ← pow_mul]
    exact S.norm_unstable_le x (k * n) v hv

end HyperbolicSplitting

variable [IsManifold I 1 M]

/-- A hyperbolic set of `f` is a hyperbolic set of `f⁻¹`. `HyperbolicSplitting.symm` gives the
explicit splitting. -/
theorem IsHyperbolicSet.symm (h : IsHyperbolicSet I f Λ) : IsHyperbolicSet I f.symm Λ :=
  have := h.isContinuousRiemannianBundle
  have hΛ : ⇑f.symm '' Λ = Λ :=
    (congrArg (⇑f.symm '' ·) h.image_eq).symm.trans (f.symm_image_image Λ)
  .mk h.isCompact hΛ
    (h.nonempty_hyperbolicSplitting.some.symm (mapsTo_iff_image_subset.2 hΛ.subset))

/-- A hyperbolic set of `f` is a hyperbolic set of every diffeomorphism `g = fᵏ` with `k ≥ 1`.
`HyperbolicSplitting.iterate` gives the explicit splitting. -/
theorem IsHyperbolicSet.iterate (h : IsHyperbolicSet I f Λ) {g : M ≃ₘ^1⟮I, I⟯ M} {k : ℕ}
    (hk : k ≠ 0) (hg : ⇑g = (⇑f)^[k]) : IsHyperbolicSet I g Λ :=
  have := h.isContinuousRiemannianBundle
  .mk h.isCompact (by rw [hg, image_iterate_eq, iterate_fixed h.image_eq])
    (h.nonempty_hyperbolicSplitting.some.iterate hk hg)

/-- The inverse of an Anosov diffeomorphism is Anosov. -/
theorem IsAnosov.symm (h : IsAnosov I f) : IsAnosov I f.symm :=
  have := h.compactSpace
  .mk h.isHyperbolicSet.symm

/-- Every positive iterate of an Anosov diffeomorphism is Anosov. -/
theorem IsAnosov.iterate (h : IsAnosov I f) {g : M ≃ₘ^1⟮I, I⟯ M} {k : ℕ} (hk : k ≠ 0)
    (hg : ⇑g = (⇑f)^[k]) : IsAnosov I g :=
  have := h.compactSpace
  .mk (h.isHyperbolicSet.iterate hk hg)

end TauCeti
