/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Inverses and iterates of hyperbolic sets

Let `Λ` carry a hyperbolic splitting `T_xM = E^s_x ⊕ E^u_x` of a `C¹` diffeomorphism `f`, with
constants `C` and `λ`. The differentials of `f` and of all its iterates carry the stable and
unstable subspaces at `x` onto those at the image point
(`TauCeti.HyperbolicSplitting.map_stable_iterate`, `map_unstable_iterate`).

* If `f⁻¹` also maps `Λ` into itself, the same subspaces with `E^s` and `E^u` exchanged form a
  hyperbolic splitting of `f⁻¹` with the same constants (`TauCeti.HyperbolicSplitting.symm`).
* For `k ≥ 1` and a diffeomorphism `g` with `g = fᵏ`, the same subspaces form a hyperbolic
  splitting of `g` with constant `C` and rate `λᵏ` (`TauCeti.HyperbolicSplitting.iterate`). The
  inverse of `g` is then `(f⁻¹)ᵏ` (`TauCeti.HyperbolicSplitting.coe_symm_eq_iterate`).

Hence a hyperbolic set of `f` is a hyperbolic set of `f⁻¹` and of every positive iterate of `f`,
and the inverse and the positive iterates of an Anosov diffeomorphism are Anosov.

## Main results

* `TauCeti.HyperbolicSplitting.symm`, `TauCeti.HyperbolicSplitting.iterate`: the splittings of
  the inverse and of an iterate.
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
/-- A family of subspaces over `Λ` takes equal values at equal base points. -/
private theorem family_congr (P : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))) {x y : Λ}
    (h : (x : M) = y) : P x = P y := by
  obtain rfl : x = y := Subtype.ext h
  rfl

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
    change (P x).map (mfderiv I I id (x : M)).toLinearMap = P x
    rw [mfderiv_id]
    exact Submodule.map_id _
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
      (family_congr P (iterate_succ_apply' f n x).symm)

namespace HyperbolicSplitting

/-- Subspaces of a hyperbolic splitting at equal base points agree. -/
theorem stable_congr (S : HyperbolicSplitting I f Λ) {x y : Λ} (h : (x : M) = y) :
    S.stable x = S.stable y :=
  family_congr S.stable h

/-- Subspaces of a hyperbolic splitting at equal base points agree. -/
theorem unstable_congr (S : HyperbolicSplitting I f Λ) {x y : Λ} (h : (x : M) = y) :
    S.unstable x = S.unstable y :=
  family_congr S.unstable h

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

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- If the differential of `f` carries a family of subspaces over `Λ` onto itself and `f⁻¹` maps
`Λ` into itself, the differential of `f⁻¹` carries the family onto itself. -/
private theorem map_symm_of_map (hΛ : MapsTo f Λ Λ) (hΛ' : MapsTo f.symm Λ Λ)
    (P : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
    (hP : ∀ x : Λ, (P x).map (mfderiv I I f x).toLinearMap = P ⟨f x, hΛ x.property⟩)
    (x : Λ) :
    (P x).map (mfderiv I I f.symm x).toLinearMap = P ⟨f.symm x, hΛ' x.property⟩ := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, rfl⟩ : ∃ y, f y = x := ⟨f.symm x, f.apply_symm_apply x⟩
  have hy : y ∈ Λ := by simpa using hΛ' hx
  have hPy : P ⟨f.symm (f y), hΛ' hx⟩ = P ⟨y, hy⟩ := family_congr P (f.symm_apply_apply y)
  have hid : (mfderiv I I f.symm (f y)).toLinearMap ∘ₗ (mfderiv I I f y).toLinearMap =
      LinearMap.id :=
    LinearMap.ext fun v ↦ f.mfderiv_symm_apply_mfderiv_apply one_ne_zero y v
  rw [hPy, ← hP ⟨y, hy⟩, ← Submodule.map_comp, hid]
  exact Submodule.map_id _

/-- If `f⁻¹` maps `Λ` into itself, the differential of `f⁻¹` carries `E^u_x` onto
`E^u_(f⁻¹x)`. -/
theorem map_unstable_symm (S : HyperbolicSplitting I f Λ) (h : MapsTo f.symm Λ Λ) (x : Λ) :
    (S.unstable x).map (mfderiv I I f.symm x).toLinearMap = S.unstable ⟨f.symm x, h x.property⟩ :=
  map_symm_of_map S.mapsTo h S.unstable S.map_unstable x

/-- If `f⁻¹` maps `Λ` into itself, the differential of `f⁻¹` carries `E^s_x` onto
`E^s_(f⁻¹x)`. -/
theorem map_stable_symm (S : HyperbolicSplitting I f Λ) (h : MapsTo f.symm Λ Λ) (x : Λ) :
    (S.stable x).map (mfderiv I I f.symm x).toLinearMap = S.stable ⟨f.symm x, h x.property⟩ :=
  map_symm_of_map S.mapsTo h S.stable S.map_stable x

/-- **The inverse of a hyperbolic splitting.** If `f⁻¹` maps `Λ` into itself, a hyperbolic
splitting of `f` over `Λ` is one of `f⁻¹` with `E^s` and `E^u` exchanged and the same constants. -/
@[expose, simps]
def symm (S : HyperbolicSplitting I f Λ) (h : MapsTo f.symm Λ Λ) :
    HyperbolicSplitting I f.symm Λ where
  C := S.C
  rate := S.rate
  stable := S.unstable
  unstable := S.stable
  mapsTo := h
  C_pos := S.C_pos
  rate_pos := S.rate_pos
  rate_lt_one := S.rate_lt_one
  isCompl x := (S.isCompl x).symm
  map_stable := S.map_unstable_symm h
  map_unstable := S.map_stable_symm h
  norm_stable_le := S.norm_unstable_le
  norm_unstable_le := S.norm_stable_le

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- If `g = fᵏ`, then `g⁻¹ = (f⁻¹)ᵏ`. -/
theorem coe_symm_eq_iterate {g : M ≃ₘ^1⟮I, I⟯ M} {k : ℕ} (hg : ⇑g = (⇑f)^[k]) :
    ⇑g.symm = (⇑f.symm)^[k] := by
  funext x
  apply g.injective
  change g (g.symm x) = g _
  rw [g.apply_symm_apply, hg]
  exact ((RightInverse.iterate (fun y ↦ f.apply_symm_apply y) k) x).symm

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
    rw [coe_symm_eq_iterate hg, ← iterate_mul, ← pow_mul]
    exact S.norm_unstable_le x (k * n) v hv

end HyperbolicSplitting

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- If `f(Λ) = Λ`, then `f⁻¹(Λ) = Λ`. -/
private theorem image_symm_eq (h : ⇑f '' Λ = Λ) : ⇑f.symm '' Λ = Λ := by
  conv_lhs => rw [← h]
  rw [image_image]
  simp

variable [IsManifold I 1 M]

/-- A hyperbolic set of `f` is a hyperbolic set of `f⁻¹`, with `E^s` and `E^u` exchanged. -/
theorem IsHyperbolicSet.symm (h : IsHyperbolicSet I f Λ) : IsHyperbolicSet I f.symm Λ :=
  have := h.isContinuousRiemannianBundle
  .mk h.isCompact (image_symm_eq h.image_eq)
    (h.nonempty_hyperbolicSplitting.some.symm
      (mapsTo_iff_image_subset.2 (image_symm_eq h.image_eq).subset))

/-- A hyperbolic set of `f` is a hyperbolic set of every diffeomorphism `g = fᵏ` with `k ≥ 1`,
with the same splitting and rate `λᵏ`. -/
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
