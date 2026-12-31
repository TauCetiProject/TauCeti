/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.TimeSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorField.Constant

/-!
# The suspension of a time-dependent vector field

A time-dependent vector field `X` on a manifold `M` is a family `X t` of vector fields on `M`,
indexed by the time `t : ℝ`. Its *suspension* is the autonomous vector field `(t, x) ↦ (1, X t x)`
on `ℝ × M`, that is `∂_t + X`. This file defines it and proves that it is as regular as `X`, within
any set. Its flow is the subject of `TauCeti.Geometry.Manifold.Flow.TimeDependent`.

## Main definitions

* `TauCeti.timeDependentSuspensionField X`: the autonomous field `(t, x) ↦ (1, X t x)` on
  `ℝ × M`.

## Main results

* `TauCeti.contMDiffWithinAt_const_prod_field_along`: regularity of a field `(c, X)` along a map
  into `ℝ × M`, from which the other regularity statements follow.
* `TauCeti.contMDiffWithinAt_timeDependentSuspensionField`,
  `TauCeti.contMDiffOn_timeDependentSuspensionField` and
  `TauCeti.contMDiff_timeDependentSuspensionField`: regularity of the suspension.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Theorem 9.48
  (the fundamental theorem on time-dependent flows).
-/

public section

noncomputable section

open TauCeti.Manifold
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The **suspension** of a time-dependent vector field `X` on `M`: the autonomous vector field
`(t, x) ↦ (1, X t x)` on `ℝ × M`, whose first component advances the clock at unit speed. -/
def timeDependentSuspensionField (X : ℝ → (x : M) → TangentSpace I x) :
    (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p :=
  fun p ↦ (1, X p.1 p.2)

/-- The clock component of the suspension is `1`. -/
@[simp]
theorem timeDependentSuspensionField_fst (X : ℝ → (x : M) → TangentSpace I x) (p : ℝ × M) :
    (timeDependentSuspensionField X p).1 = 1 :=
  (rfl)

/-- The spatial component of the suspension at `(t, x)` is `X t x`. -/
@[simp]
theorem timeDependentSuspensionField_snd (X : ℝ → (x : M) → TangentSpace I x) (p : ℝ × M) :
    (timeDependentSuspensionField X p).2 = X p.1 p.2 :=
  (rfl)

/-- The suspension at `(t, x)` is the pair `(1, X t x)`. -/
theorem timeDependentSuspensionField_def (X : ℝ → (x : M) → TangentSpace I x) (p : ℝ × M) :
    timeDependentSuspensionField X p = (1, X p.1 p.2) :=
  (rfl)

/-- The suspension at `(t, x)` has time component `1` and space component `X t x`. -/
@[simp]
theorem tangentSpaceTimeProdEquiv_timeDependentSuspensionField
    (X : ℝ → (x : M) → TangentSpace I x) (p : ℝ × M) :
    tangentSpaceTimeProdEquiv p (timeDependentSuspensionField X p) = (1, X p.1 p.2) := by
  rw [tangentSpaceTimeProdEquiv_apply, tangentSpaceProdEquiv_apply,
    NormedSpace.fromTangentSpace_apply, timeDependentSuspensionField_fst,
    timeDependentSuspensionField_snd]

/-- The suspensions of two fields have the same clock component. -/
@[simp]
theorem timeDependentSuspensionField_sub_timeDependentSuspensionField_fst
    (X₁ X₂ : ℝ → (x : M) → TangentSpace I x) (p : ℝ × M) :
    (timeDependentSuspensionField X₁ p - timeDependentSuspensionField X₂ p).1 =
      (0 : TangentSpace 𝓘(ℝ, ℝ) p.1) := by
  -- Subtraction in the tangent space of `ℝ × M` is by definition componentwise.
  refine (Prod.fst_sub _ _).trans ?_
  rw [timeDependentSuspensionField_fst, timeDependentSuspensionField_fst]
  exact sub_self _

/-- The space component of the difference of two suspensions is the difference of the fields. -/
@[simp]
theorem timeDependentSuspensionField_sub_timeDependentSuspensionField_snd
    (X₁ X₂ : ℝ → (x : M) → TangentSpace I x) (p : ℝ × M) :
    (timeDependentSuspensionField X₁ p - timeDependentSuspensionField X₂ p).2 =
      X₁ p.1 p.2 - X₂ p.1 p.2 := by
  -- Subtraction in the tangent space of `ℝ × M` is by definition componentwise.
  refine (Prod.snd_sub _ _).trans ?_
  rw [timeDependentSuspensionField_snd, timeDependentSuspensionField_snd]
  rfl

section Related

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  {X : ℝ → (x : M) → TangentSpace I x} {Y : ℝ → (y : M') → TangentSpace I' y} {f : M → M'}

/-- If `f` relates the two fields at `p`, then fixing the clock relates their suspensions at `p`. -/
theorem _root_.MDifferentiableAt.mfderiv_prodMap_timeDependentSuspensionField
    {p : ℝ × M} (hf : MDifferentiableAt I I' f p.2)
    (hXY : mfderiv I I' f p.2 (X p.1 p.2) = Y p.1 (f p.2)) :
    mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I') (Prod.map id f) p
      (timeDependentSuspensionField X p) =
        timeDependentSuspensionField Y (Prod.map id f p) := by
  rw [mfderiv_prodMap mdifferentiableAt_id hf, mfderiv_id,
    timeDependentSuspensionField_def, timeDependentSuspensionField_def]
  exact Prod.ext rfl hXY

end Related

section Along

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold I 1 M]
  {n : ℕ∞ω}

/-- Let `g : N → ℝ × M` be a map whose time component is `C^n` within `s` at `z₀`, and let `X` be a
vector field on `M` along the space component of `g`, also `C^n` within `s` at `z₀`. Then, for a
real number `c`, the vector field `(c, X)` along `g` is `C^n` within `s` at `z₀`. -/
theorem contMDiffWithinAt_const_prod_field_along {g : N → ℝ × M}
    {X : (z : N) → TangentSpace I (g z).2} {s : Set N} {z₀ : N} (c : ℝ)
    (hg : ContMDiffWithinAt J 𝓘(ℝ, ℝ) n (fun z ↦ (g z).1) s z₀)
    (hX : ContMDiffWithinAt J I.tangent n
      (fun z ↦ (⟨(g z).2, X z⟩ : TangentBundle I M)) s z₀) :
    ContMDiffWithinAt J (𝓘(ℝ, ℝ).prod I).tangent n
      (fun z ↦ (⟨g z, (c, X z)⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) s z₀ :=
  (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I)
    (M' := M)).contMDiffAt.comp_contMDiffWithinAt z₀
      (((contMDiff_tangentBundle_mk_const c).contMDiffAt.comp_contMDiffWithinAt z₀ hg).prodMk hX)

/-- For a family `X` of time-dependent vector fields on `M`, indexed by the points `a` of a
manifold `N` and jointly `C^n` in the parameter, the time and the point, and a real number `c`,
the fields `(c, X a)` form a jointly `C^n` family of vector fields on `ℝ × M` indexed by `N`. -/
theorem contMDiff_const_prod_field_param {X : N → ℝ → (x : M) → TangentSpace I x} (c : ℝ)
    (hX : ContMDiff (J.prod (𝓘(ℝ, ℝ).prod I)) I.tangent n
      (fun z : N × ℝ × M ↦ (⟨z.2.2, X z.1 z.2.1 z.2.2⟩ : TangentBundle I M))) :
    ContMDiff (J.prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod I).tangent n
      (fun z : N × ℝ × M ↦
        (⟨z.2, (c, X z.1 z.2.1 z.2.2)⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
  fun z ↦ contMDiffWithinAt_const_prod_field_along (g := Prod.snd) c
    (contMDiff_fst.comp contMDiff_snd z) (hX z)

end Along

/-- For a jointly `C^n` time-dependent vector field `X` and a real number `c`, the field `(c, X)`
on `ℝ × M` is a `C^n` vector field. For `c = 1` it is the suspension of `X`, for `c = 0` it is the
vertical field of `X`, and for `X = 0` and `c = 1` it is the unit field `∂_t` of the time
coordinate. -/
theorem contMDiff_const_prod_field [IsManifold I 1 M] {n : ℕ∞ω}
    {X : ℝ → (x : M) → TangentSpace I x} (c : ℝ)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent n
      (fun p : ℝ × M ↦ (⟨p, (c, X p.1 p.2)⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
  fun p ↦ contMDiffWithinAt_const_prod_field_along (g := id) c (contMDiff_fst p) (hX p)

/-- The unit field `∂_t = (1, 0)` of the time coordinate is a smooth vector field on `ℝ × M`. -/
theorem contMDiff_unitTimeField [IsManifold I 1 M] {n : ℕ∞ω} :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent n
      (fun p : ℝ × M ↦ (⟨p, ((1 : ℝ), (0 : E))⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
  contMDiff_const_prod_field (X := fun _ _ ↦ 0) 1
    ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd)

/-- Within any set `s` of `ℝ × M`, the suspension of a time-dependent vector field is `C^n` at a
point where the field is. -/
theorem contMDiffWithinAt_timeDependentSuspensionField [IsManifold I 1 M] {n : ℕ∞ω}
    {X : ℝ → (x : M) → TangentSpace I x} {s : Set (ℝ × M)} {p₀ : ℝ × M}
    (hX : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) s p₀) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent n
      (fun p : ℝ × M ↦ (⟨p, timeDependentSuspensionField X p⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) s p₀ :=
  contMDiffWithinAt_const_prod_field_along (g := id) 1 contMDiffWithinAt_fst hX

/-- The suspension of a time-dependent vector field is `C^n` on any set of `ℝ × M` on which the
field is. -/
theorem contMDiffOn_timeDependentSuspensionField [IsManifold I 1 M] {n : ℕ∞ω}
    {X : ℝ → (x : M) → TangentSpace I x} {s : Set (ℝ × M)}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) s) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent n
      (fun p : ℝ × M ↦ (⟨p, timeDependentSuspensionField X p⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) s :=
  fun p hp ↦ contMDiffWithinAt_timeDependentSuspensionField (hX p hp)

/-- The suspension of a jointly `C^n` time-dependent vector field is a `C^n` vector field on
`ℝ × M`. -/
theorem contMDiff_timeDependentSuspensionField [IsManifold I 1 M] {n : ℕ∞ω}
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent n
      (fun p : ℝ × M ↦ (⟨p, timeDependentSuspensionField X p⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
  fun p ↦ contMDiffWithinAt_timeDependentSuspensionField (hX p)

end TauCeti
