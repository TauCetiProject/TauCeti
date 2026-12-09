/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis

/-!
# Naturality of the Nijenhuis tensor

Let `h : M ≃ₘ N` be a smooth diffeomorphism, possibly between manifolds with different models,
and `J` a smooth almost complex structure on `N`, with pullback
`h^* J = (dh)⁻¹ ∘ J ∘ dh` (`TauCeti.SmoothAlmostComplexStructure.pullback`). The Nijenhuis tensor
is built from Lie brackets, and pullback along a diffeomorphism commutes with Lie brackets
(`VectorField.mpullback_mlieBracket`) and intertwines `h^* J` with `J`. Hence the Nijenhuis tensor
is natural:

`dh_x (N_{h^* J}(v, w)) = N_J(dh_x v, dh_x w)`

(`TauCeti.SmoothAlmostComplexStructure.mfderiv_nijenhuis_pullback`). In particular `h^* J` is
integrable exactly when `J` is
(`TauCeti.SmoothAlmostComplexStructure.nijenhuis_pullback_eq_zero_iff`), so that Kähler pairs pull
back along diffeomorphisms.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.mfderiv_nijenhuis_pullback`: the Nijenhuis tensor of a
  pulled-back structure.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_pullback_eq_zero_iff`: integrability is
  invariant under diffeomorphisms.
* `TauCeti.SmoothAlmostComplexStructure.pullback_apply_mpullback`: `h^* J` applied to the pullback
  of a vector field `Z` is the pullback of `J Z`.
-/

public noncomputable section

open FiberBundle VectorField
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]

namespace SmoothAlmostComplexStructure

variable (h : M ≃ₘ⟮I, I'⟯ N) (J : SmoothAlmostComplexStructure I' N)

/-- `h^* J` applied to the pullback of a vector field `Z` is the pullback of `J Z`. -/
theorem pullback_apply_mpullback (Z : Π y : N, TangentSpace I' y) (x : M) :
    pullback h J x (VectorField.mpullback I I' h Z x) =
      VectorField.mpullback I I' h (fun y ↦ J y (Z y)) x := by
  have hx := h.isInvertible_mfderiv (x := x) (by simp)
  rw [pullback_apply, VectorField.mpullback_apply, VectorField.mpullback_apply,
    ← hx.inverse_apply_eq.1 rfl]

/-- **Naturality of the Nijenhuis tensor.** For a diffeomorphism `h`,
`dh_x (N_{h^* J}(v, w)) = N_J(dh_x v, dh_x w)`. -/
theorem mfderiv_nijenhuis_pullback (x : M) (v w : TangentSpace I x) :
    mfderiv I I' h x ((pullback h J).nijenhuis x v w) =
      J.nijenhuis (h x) (mfderiv I I' h x v) (mfderiv I I' h x w) := by
  have hx := h.isInvertible_mfderiv (x := x) (by simp)
  have key (y : TangentSpace I' (h x)) : mfderiv I I' h x ((mfderiv I I' h x).inverse y) = y :=
    (hx.inverse_apply_eq.1 rfl).symm
  have hhx : ContMDiffAt I I' ∞ h x := h.contMDiff x
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  -- Extend `dh_x v` and `dh_x w` to vector fields on `N` and pull them back to `M`.
  have hV := mdifferentiableAt_extend I' E' (mfderiv I I' h x v)
  have hW := mdifferentiableAt_extend I' E' (mfderiv I I' h x w)
  have hJV := J.mdifferentiableAt_apply hV
  have hJW := J.mdifferentiableAt_apply hW
  have hpull {Z : Π y : N, TangentSpace I' y} (hZ : MDiffAt (T% Z) (h x)) :
      MDiffAt (T% (VectorField.mpullback I I' h Z)) x :=
    hZ.mpullback_vectorField hhx hx (by simp)
  have hXv : VectorField.mpullback I I' h (FiberBundle.extend E' (mfderiv I I' h x v)) x = v := by
    rw [VectorField.mpullback_apply, FiberBundle.extend_apply_self, hx.inverse_apply_eq]
  have hYw : VectorField.mpullback I I' h (FiberBundle.extend E' (mfderiv I I' h x w)) x = w := by
    rw [VectorField.mpullback_apply, FiberBundle.extend_apply_self, hx.inverse_apply_eq]
  have hN := J.nijenhuis_apply hV hW
  rw [FiberBundle.extend_apply_self, FiberBundle.extend_apply_self] at hN
  conv_lhs => rw [← hXv, ← hYw, nijenhuis_apply _ (hpull hV) (hpull hW)]
  rw [hN, funext (pullback_apply_mpullback h J (FiberBundle.extend E' (mfderiv I I' h x v))),
    funext (pullback_apply_mpullback h J (FiberBundle.extend E' (mfderiv I I' h x w))),
    ← mpullback_mlieBracket hJV hJW hhx (by simp), ← mpullback_mlieBracket hV hW hhx (by simp),
    ← mpullback_mlieBracket hJV hW hhx (by simp), ← mpullback_mlieBracket hV hJW hhx (by simp),
    pullback_apply_mpullback, pullback_apply_mpullback]
  simp only [VectorField.mpullback_apply, map_sub, key]

/-- If `J` is integrable, so is `h^* J`. -/
private lemma nijenhuis_pullback_eq_zero (hJ : J.nijenhuis = 0) : (pullback h J).nijenhuis = 0 := by
  ext x v w
  obtain ⟨e, he⟩ := h.isInvertible_mfderiv (x := x) (by simp)
  apply e.injective
  rw [← ContinuousLinearEquiv.coe_coe, he, mfderiv_nijenhuis_pullback, hJ]
  simp

/-- **Integrability is invariant under diffeomorphisms**: `h^* J` has vanishing Nijenhuis tensor
exactly when `J` does. -/
theorem nijenhuis_pullback_eq_zero_iff : (pullback h J).nijenhuis = 0 ↔ J.nijenhuis = 0 :=
  ⟨fun hJ ↦ by simpa using nijenhuis_pullback_eq_zero h.symm _ hJ,
    nijenhuis_pullback_eq_zero h J⟩

end SmoothAlmostComplexStructure

end TauCeti
