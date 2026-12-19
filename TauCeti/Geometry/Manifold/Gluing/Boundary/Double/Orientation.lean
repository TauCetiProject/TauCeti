/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Boundary.Double
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Gluing.Boundary.Orientation

/-!
# Orientations of the double

Let `M` be a `C^k` manifold modelled on `𝓡∂ (n + 1)`, `1 ≤ k`, with a smooth collar `c`, and let
`D(M)` be its double with the atlas `c.doubleChartedSpace`. The two inclusions `ι₁, ι₂ : M → D(M)`
have invertible derivatives at every point (`SmoothCollar.isInvertible_mfderiv_double_inl`), so an
orientation `O` of `D(M)` restricts to each copy of `M`, by pullback. The restrictions are the
unique orientations of `M` from which `ι₁` and `ι₂` preserve orientation, and they determine `O`,
since the two copies cover `D(M)`.

Conversely, an orientation `o` of `M` orients `D(M)` by `o` on the first copy and `-o` on the
second (`TauCeti.SmoothCollar.orientedDouble`). This is the orientation of a manifold glued along
its boundary (`TauCeti.BoundaryPushout.orientation`), since the identity of `∂M` reverses the
boundary orientations induced by `o` and `-o`. The inclusions preserve orientations at the boundary
points as well: along the collar segment through a boundary point, orientation preservation is
constant.

## Main definitions

* `TauCeti.SmoothCollar.doubleOrientationInl`, `TauCeti.SmoothCollar.doubleOrientationInr`: the
  restrictions of an orientation of `D(M)` to the two copies of `M`.
* `TauCeti.SmoothCollar.orientedDouble`: the oriented double of an oriented manifold.

## Main results

* `TauCeti.SmoothCollar.isOrientationPreservingAt_doubleOrientationInl` and
  `TauCeti.SmoothCollar.eq_doubleOrientationInl_iff` (and the `inr` versions): `ι₁` preserves
  orientation from the restriction, which is the only orientation of `M` with this property.
* `TauCeti.SmoothCollar.doubleOrientationInl_neg`, `TauCeti.SmoothCollar.doubleOrientationInr_neg`:
  restriction commutes with reversing the orientation.
* `TauCeti.SmoothCollar.doubleOrientation_ext`: an orientation of `D(M)` is determined by its two
  restrictions.
* `TauCeti.SmoothCollar.doubleOrientationInl_orientedDouble`,
  `TauCeti.SmoothCollar.doubleOrientationInr_orientedDouble`: the oriented double of `o`
  restricts to `o` and to `-o`.
* `TauCeti.SmoothCollar.eq_orientedDouble_iff`: these restrictions characterize it.
* `TauCeti.SmoothCollar.isOrientationReversingAt_doubleReflection`: the reflection reverses the
  oriented double.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Proposition
  15.15 (pullbacks of orientations) and Theorem 9.29 (gluing along boundaries).
-/

public noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

universe u

namespace SmoothCollar

variable {n : ℕ} {k : ℕ∞ω} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] (c : SmoothCollar n k M)
  [IsManifold (𝓡∂ (n + 1)) k M] (hk : 1 ≤ k)

variable {c} in
/-- The restriction of an orientation `O` of the double `D(M)` to the first copy of `M`: its
pullback along the inclusion `ι₁ : M → D(M)`, whose derivative is invertible at every point. -/
def doubleOrientationInl
    (O : letI := c.doubleChartedSpace
      Manifold.Orientation (𝓡 (n + 1)) (BoundaryDouble n M) (Fin (n + 1))) :
    Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)) :=
  letI := c.doubleChartedSpace
  haveI := c.isManifold_double.of_le hk
  haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  O.pullback (c.contMDiff_double_inl.of_le hk) (c.isInvertible_mfderiv_double_inl hk) (by simp)

variable {c} in
/-- The restriction of an orientation `O` of the double `D(M)` to the second copy of `M`: its
pullback along the inclusion `ι₂ : M → D(M)`. -/
def doubleOrientationInr
    (O : letI := c.doubleChartedSpace
      Manifold.Orientation (𝓡 (n + 1)) (BoundaryDouble n M) (Fin (n + 1))) :
    Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)) :=
  letI := c.doubleChartedSpace
  haveI := c.isManifold_double.of_le hk
  haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  O.pullback (c.contMDiff_double_inr.of_le hk) (c.isInvertible_mfderiv_double_inr hk) (by simp)

variable (O : letI := c.doubleChartedSpace
  Manifold.Orientation (𝓡 (n + 1)) (BoundaryDouble n M) (Fin (n + 1)))

/-- The first inclusion `ι₁ : M → D(M)` preserves orientation from the restriction of `O` to `O`. -/
@[simp]
theorem isOrientationPreservingAt_doubleOrientationInl (x : M) :
    letI := c.doubleChartedSpace
    haveI := c.isManifold_double.of_le hk
    haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
    Manifold.Orientation.IsOrientationPreservingAt (doubleOrientationInl hk O) O
      BoundaryDouble.inl x := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  exact Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ x

/-- The second inclusion `ι₂ : M → D(M)` preserves orientation from the restriction of `O` to
`O`. -/
@[simp]
theorem isOrientationPreservingAt_doubleOrientationInr (x : M) :
    letI := c.doubleChartedSpace
    haveI := c.isManifold_double.of_le hk
    haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
    Manifold.Orientation.IsOrientationPreservingAt (doubleOrientationInr hk O) O
      BoundaryDouble.inr x := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  exact Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ x

/-- The restriction of `O` to the first copy is the only orientation of `M` from which `ι₁`
preserves orientation at every point. -/
theorem eq_doubleOrientationInl_iff {o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1))} :
    letI := c.doubleChartedSpace
    haveI := c.isManifold_double.of_le hk
    haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
    o = doubleOrientationInl hk O ↔
      ∀ x, Manifold.Orientation.IsOrientationPreservingAt o O BoundaryDouble.inl x := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  exact Manifold.Orientation.eq_pullback_iff _ _ _ _

/-- The restriction of `O` to the second copy is the only orientation of `M` from which `ι₂`
preserves orientation at every point. -/
theorem eq_doubleOrientationInr_iff {o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1))} :
    letI := c.doubleChartedSpace
    haveI := c.isManifold_double.of_le hk
    haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
    o = doubleOrientationInr hk O ↔
      ∀ x, Manifold.Orientation.IsOrientationPreservingAt o O BoundaryDouble.inr x := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  exact Manifold.Orientation.eq_pullback_iff _ _ _ _

/-- Restricting the opposite orientation of the double to the first copy gives the opposite
restriction. -/
@[simp]
theorem doubleOrientationInl_neg : doubleOrientationInl hk (-O) = -doubleOrientationInl hk O := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  exact Manifold.Orientation.pullback_neg _ _ _ _

/-- Restricting the opposite orientation of the double to the second copy gives the opposite
restriction. -/
@[simp]
theorem doubleOrientationInr_neg : doubleOrientationInr hk (-O) = -doubleOrientationInr hk O := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  exact Manifold.Orientation.pullback_neg _ _ _ _

/-- **An orientation of the double is determined by its restrictions to the two copies.** -/
theorem doubleOrientation_ext {O O' : letI := c.doubleChartedSpace
      Manifold.Orientation (𝓡 (n + 1)) (BoundaryDouble n M) (Fin (n + 1))}
    (hl : doubleOrientationInl hk O = doubleOrientationInl hk O')
    (hr : doubleOrientationInr hk O = doubleOrientationInr hk O') : O = O' := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  ext y
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ :=
    (BoundaryDouble.range_inl_union_range_inr (n := n) (M := M)).symm ▸ mem_univ y
  · exact Manifold.Orientation.orientationAt_eq_of_pullback_eq _ _ _ _ hl x
  · exact Manifold.Orientation.orientationAt_eq_of_pullback_eq _ _ _ _ hr x

/-! ### The oriented double -/

omit [IsManifold (𝓡∂ (n + 1)) k M] in
include c in
/-- A map out of `M` that is `C¹` with invertible derivative everywhere preserves orientations at
every point once it does at the interior points: a boundary point `x` is joined to interior points
by the collar segment through `x`, along which orientation preservation is constant. -/
private theorem isOrientationPreservingAt_of_interior [IsManifold (𝓡∂ (n + 1)) 1 M]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X]
    [IsManifold (𝓡 (n + 1)) 1 X] {f : M → X} (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) 1 f)
    (hd : ∀ x, (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f x).IsInvertible)
    {o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1))}
    {O : Manifold.Orientation (𝓡 (n + 1)) X (Fin (n + 1))}
    (h : ∀ x ∈ (𝓡∂ (n + 1)).interior M, Manifold.Orientation.IsOrientationPreservingAt o O f x)
    (x : M) : Manifold.Orientation.IsOrientationPreservingAt o O f x := by
  by_cases hx : x ∈ (𝓡∂ (n + 1)).interior M
  · exact h x hx
  have hb : x ∈ (𝓡∂ (n + 1)).boundary M := by
    rwa [← ModelWithCorners.compl_interior, mem_compl_iff]
  let half : normalIioOpens 1 := (homeomorphNormalIioOpens 1).symm ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : c (⟨x, hb⟩, half) ∈ (𝓡∂ (n + 1)).interior M := by
    rw [c.apply_mem_interior_iff, coe_homeomorphNormalIioOpens_symm,
      normalRay_coe_apply_of_nonneg (by norm_num)]
    norm_num
  have hs := (isPreconnected_range (f := fun t : normalIioOpens 1 ↦ c (⟨x, hb⟩, t))
    (c.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))
    ).isOrientationPreservingAt_iff (fun y _ ↦ hf.contMDiffAt) (fun y _ ↦ hd y) o O
    ⟨half, rfl⟩ ⟨normalIioOpensZero one_pos, rfl⟩
  have h0 := hs.1 (h _ hhalf)
  simp only [c.apply_zero] at h0
  exact h0

private theorem isOrientationReversingAt_refl
    (o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1))) :
    haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
    letI := isManifold_boundary (n := n) (k := 1) M
    ∀ x, Manifold.Orientation.IsOrientationReversingAt (boundaryOrientation o)
      (boundaryOrientation (-o)) (Diffeomorph.refl (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) k) x := by
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  have := isManifold_boundary (n := n) (k := 1) M
  intro x
  rw [boundaryOrientation_neg, Manifold.Orientation.isOrientationReversingAt_neg_right]
  exact Manifold.Orientation.isOrientationPreservingAt_id _ x

/-- **The oriented double.** An orientation `o` of `M` orients the double `D(M)` by `o` on the
first copy of `M` and by `-o` on the second (`TauCeti.BoundaryPushout.orientation`): the identity
of `∂M` reverses the boundary orientations induced by `o` and `-o`. -/
def orientedDouble (o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1))) :
    letI := c.doubleChartedSpace
    Manifold.Orientation (𝓡 (n + 1)) (BoundaryDouble n M) (Fin (n + 1)) :=
  haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  BoundaryPushout.orientation c c (Diffeomorph.refl (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) k) hk o (-o)
    (isOrientationReversingAt_refl hk o)

variable (o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)))

/-- The first inclusion `ι₁ : M → D(M)` preserves orientations from `o` to the oriented double. -/
theorem isOrientationPreservingAt_orientedDouble_inl (x : M) :
    letI := c.doubleChartedSpace
    haveI := c.isManifold_double.of_le hk
    haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
    Manifold.Orientation.IsOrientationPreservingAt o (c.orientedDouble hk o)
      BoundaryDouble.inl x := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  exact c.isOrientationPreservingAt_of_interior (c.contMDiff_double_inl.of_le hk)
    (c.isInvertible_mfderiv_double_inl hk) (fun y hy ↦ by
      rw [BoundaryDouble.inl_eq_pushout_inl]
      exact BoundaryPushout.isOrientationPreservingAt_orientation_inl c c
        (Diffeomorph.refl (𝓡 n) _ k) hk (isOrientationReversingAt_refl hk o) hy) x

/-- The second inclusion `ι₂ : M → D(M)` preserves orientations from `-o` to the oriented
double. -/
theorem isOrientationPreservingAt_orientedDouble_inr (x : M) :
    letI := c.doubleChartedSpace
    haveI := c.isManifold_double.of_le hk
    haveI : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
    Manifold.Orientation.IsOrientationPreservingAt (-o) (c.orientedDouble hk o)
      BoundaryDouble.inr x := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  exact c.isOrientationPreservingAt_of_interior (c.contMDiff_double_inr.of_le hk)
    (c.isInvertible_mfderiv_double_inr hk) (fun y hy ↦ by
      rw [BoundaryDouble.inr_eq_pushout_inr]
      exact BoundaryPushout.isOrientationPreservingAt_orientation_inr c c
        (Diffeomorph.refl (𝓡 n) _ k) hk (isOrientationReversingAt_refl hk o) hy) x

/-- The oriented double restricts to `o` on the first copy of `M`. -/
@[simp]
theorem doubleOrientationInl_orientedDouble :
    doubleOrientationInl hk (c.orientedDouble hk o) = o :=
  ((c.eq_doubleOrientationInl_iff hk _).2
    (c.isOrientationPreservingAt_orientedDouble_inl hk o)).symm

/-- The oriented double restricts to `-o` on the second copy of `M`. -/
@[simp]
theorem doubleOrientationInr_orientedDouble :
    doubleOrientationInr hk (c.orientedDouble hk o) = -o :=
  ((c.eq_doubleOrientationInr_iff hk _).2
    (c.isOrientationPreservingAt_orientedDouble_inr hk o)).symm

/-- **The oriented double is characterized by its restrictions**: an orientation of `D(M)` is the
oriented double of `o` exactly when it restricts to `o` on the first copy and to `-o` on the
second. -/
theorem eq_orientedDouble_iff {O : letI := c.doubleChartedSpace
      Manifold.Orientation (𝓡 (n + 1)) (BoundaryDouble n M) (Fin (n + 1))} :
    O = c.orientedDouble hk o ↔ doubleOrientationInl hk O = o ∧ doubleOrientationInr hk O = -o := by
  refine ⟨?_, fun ⟨hl, hr⟩ ↦ c.doubleOrientation_ext hk ?_ ?_⟩
  · rintro rfl
    exact ⟨c.doubleOrientationInl_orientedDouble hk o, c.doubleOrientationInr_orientedDouble hk o⟩
  · rw [hl, doubleOrientationInl_orientedDouble]
  · rw [hr, doubleOrientationInr_orientedDouble]

/-- **The reflection reverses the oriented double**: it exchanges the two copies of `M`, which
carry `o` and `-o`. -/
theorem isOrientationReversingAt_doubleReflection (y : BoundaryDouble n M) :
    letI := c.doubleChartedSpace
    haveI := c.isManifold_double.of_le hk
    Manifold.Orientation.IsOrientationReversingAt (c.orientedDouble hk o) (c.orientedDouble hk o)
      c.doubleReflection y := by
  let := c.doubleChartedSpace
  have := c.isManifold_double.of_le hk
  have : IsManifold (𝓡∂ (n + 1)) 1 M := .of_le hk
  have hρ : MDifferentiable (𝓡 (n + 1)) (𝓡 (n + 1)) c.doubleReflection :=
    (c.doubleReflection.contMDiff.of_le hk).mdifferentiable one_ne_zero
  rw [← Manifold.Orientation.isOrientationPreservingAt_neg_right]
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ :=
    (BoundaryDouble.range_inl_union_range_inr (n := n) (M := M)).symm ▸ mem_univ y
  · refine (Manifold.Orientation.IsOrientationPreservingAt.of_comp_right ?_
      (c.isOrientationPreservingAt_orientedDouble_inl hk o x) (hρ _))
    have hcomp : (c.doubleReflection ∘ BoundaryDouble.inl : M → BoundaryDouble n M) =
        BoundaryDouble.inr := funext c.doubleReflection_inl
    rw [hcomp, Manifold.Orientation.isOrientationPreservingAt_neg_right,
      ← Manifold.Orientation.isOrientationPreservingAt_neg_left]
    exact c.isOrientationPreservingAt_orientedDouble_inr hk o x
  · refine (Manifold.Orientation.IsOrientationPreservingAt.of_comp_right ?_
      (c.isOrientationPreservingAt_orientedDouble_inr hk o x) (hρ _))
    have hcomp : (c.doubleReflection ∘ BoundaryDouble.inr : M → BoundaryDouble n M) =
        BoundaryDouble.inl := funext c.doubleReflection_inr
    rw [hcomp, Manifold.Orientation.isOrientationPreservingAt_neg_right,
      Manifold.Orientation.isOrientationReversingAt_neg_left]
    exact c.isOrientationPreservingAt_orientedDouble_inl hk o x

end SmoothCollar

end TauCeti
