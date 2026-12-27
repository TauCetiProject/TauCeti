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

The Lie brackets at a point only depend on the vector fields near it, so the same identity holds at
`x` for any map `f`, `C²` at `x`, whose differentials near `x` are invertible and carry a
structure `J₀` to `J` (`TauCeti.SmoothAlmostComplexStructure.mfderiv_nijenhuis_of_eventually`).

## Main results

* `TauCeti.SmoothAlmostComplexStructure.mfderiv_nijenhuis_pullback`: the Nijenhuis tensor of a
  pulled-back structure.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_pullback_eq_zero_iff`: integrability is
  invariant under diffeomorphisms.
* `TauCeti.SmoothAlmostComplexStructure.mfderiv_nijenhuis_of_eventually`: the Nijenhuis tensors
  of two structures intertwined near a point by a local diffeomorphism.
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
    hx.self_apply_inverse]

/-- **Naturality of the Nijenhuis tensor.** For a diffeomorphism `h`,
`dh_x (N_{h^* J}(v, w)) = N_J(dh_x v, dh_x w)`. -/
theorem mfderiv_nijenhuis_pullback (x : M) (v w : TangentSpace I x) :
    mfderiv I I' h x ((pullback h J).nijenhuis x v w) =
      J.nijenhuis (h x) (mfderiv I I' h x v) (mfderiv I I' h x w) := by
  have hx := h.isInvertible_mfderiv (x := x) (by simp)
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
    rw [VectorField.mpullback_apply, FiberBundle.extend_apply_self, hx.inverse_apply_self]
  have hYw : VectorField.mpullback I I' h (FiberBundle.extend E' (mfderiv I I' h x w)) x = w := by
    rw [VectorField.mpullback_apply, FiberBundle.extend_apply_self, hx.inverse_apply_self]
  have hN := J.nijenhuis_apply hV hW
  rw [FiberBundle.extend_apply_self, FiberBundle.extend_apply_self] at hN
  conv_lhs => rw [← hXv, ← hYw, nijenhuis_apply _ (hpull hV) (hpull hW)]
  rw [hN, funext (pullback_apply_mpullback h J (FiberBundle.extend E' (mfderiv I I' h x v))),
    funext (pullback_apply_mpullback h J (FiberBundle.extend E' (mfderiv I I' h x w))),
    ← mpullback_mlieBracket hJV hJW hhx (by simp), ← mpullback_mlieBracket hV hW hhx (by simp),
    ← mpullback_mlieBracket hJV hW hhx (by simp), ← mpullback_mlieBracket hV hJW hhx (by simp),
    pullback_apply_mpullback, pullback_apply_mpullback]
  simp only [VectorField.mpullback_apply, map_sub, hx.self_apply_inverse]

/-- If `J` is integrable, so is `h^* J`. -/
private lemma nijenhuis_pullback_eq_zero (hJ : J.nijenhuis = 0) : (pullback h J).nijenhuis = 0 := by
  ext x v w
  obtain ⟨e, he⟩ := h.isInvertible_mfderiv (x := x) (by simp)
  apply e.injective
  rw [← ContinuousLinearEquiv.coe_coe, he, mfderiv_nijenhuis_pullback, hJ]
  simp

/-- **Integrability is invariant under diffeomorphisms**: `h^* J` has vanishing Nijenhuis tensor
exactly when `J` does. -/
@[simp]
theorem nijenhuis_pullback_eq_zero_iff : (pullback h J).nijenhuis = 0 ↔ J.nijenhuis = 0 :=
  ⟨fun hJ ↦ by simpa using nijenhuis_pullback_eq_zero h.symm _ hJ,
    nijenhuis_pullback_eq_zero h J⟩

section Local

variable {J} {J₀ : SmoothAlmostComplexStructure I M} {f : M → N} {x : M}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Near a point where a map has invertible differentials intertwining `J₀` with `J`, `J₀` applied
to the pullback of a vector field `Z` is the pullback of `J Z`. -/
private lemma apply_mpullback_eventuallyEq
    (hf : ∀ᶠ p in nhds x, (mfderiv I I' f p).IsInvertible ∧
      ∀ v, mfderiv I I' f p (J₀ p v) = J (f p) (mfderiv I I' f p v))
    (Z : Π y : N, TangentSpace I' y) :
    (fun p ↦ J₀ p (VectorField.mpullback I I' f Z p)) =ᶠ[nhds x]
      VectorField.mpullback I I' f (fun y ↦ J y (Z y)) := by
  filter_upwards [hf] with p ⟨hp, hJp⟩
  apply hp.injective
  rw [VectorField.mpullback_apply, VectorField.mpullback_apply, hJp, hp.self_apply_inverse,
    hp.self_apply_inverse]

/-- **Local naturality of the Nijenhuis tensor.** Let `f` be `C²` at `x`, and let its
differentials at all points near `x` be invertible and carry `J₀` to `J`. Then
`df_x (N_{J₀}(v, w)) = N_J(df_x v, df_x w)`. -/
theorem mfderiv_nijenhuis_of_eventually (hfx : ContMDiffAt I I' 2 f x)
    (hf : ∀ᶠ p in nhds x, (mfderiv I I' f p).IsInvertible ∧
      ∀ v, mfderiv I I' f p (J₀ p v) = J (f p) (mfderiv I I' f p v))
    (v w : TangentSpace I x) :
    mfderiv I I' f x (J₀.nijenhuis x v w) =
      J.nijenhuis (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) := by
  have hx := hf.self_of_nhds.1
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  -- Extend `df_x v` and `df_x w` to vector fields on `N` and pull them back to `M`.
  have hV := mdifferentiableAt_extend I' E' (mfderiv I I' f x v)
  have hW := mdifferentiableAt_extend I' E' (mfderiv I I' f x w)
  have hJV := J.mdifferentiableAt_apply hV
  have hJW := J.mdifferentiableAt_apply hW
  have hpull {Z : Π y : N, TangentSpace I' y} (hZ : MDiffAt (T% Z) (f x)) :
      MDiffAt (T% (VectorField.mpullback I I' f Z)) x :=
    hZ.mpullback_vectorField hfx hx (by simp)
  have hXv : VectorField.mpullback I I' f (FiberBundle.extend E' (mfderiv I I' f x v)) x = v := by
    rw [VectorField.mpullback_apply, FiberBundle.extend_apply_self, hx.inverse_apply_self]
  have hYw : VectorField.mpullback I I' f (FiberBundle.extend E' (mfderiv I I' f x w)) x = w := by
    rw [VectorField.mpullback_apply, FiberBundle.extend_apply_self, hx.inverse_apply_self]
  have hJX := apply_mpullback_eventuallyEq hf (FiberBundle.extend E' (mfderiv I I' f x v))
  have hJY := apply_mpullback_eventuallyEq hf (FiberBundle.extend E' (mfderiv I I' f x w))
  have hJZ (Z : Π y : N, TangentSpace I' y) : J₀ x (VectorField.mpullback I I' f Z x) =
      VectorField.mpullback I I' f (fun y ↦ J y (Z y)) x :=
    (apply_mpullback_eventuallyEq hf Z).self_of_nhds
  have hN := J.nijenhuis_apply hV hW
  rw [FiberBundle.extend_apply_self, FiberBundle.extend_apply_self] at hN
  conv_lhs => rw [← hXv, ← hYw, nijenhuis_apply _ (hpull hV) (hpull hW)]
  -- Near `x`, `J₀` applied to the pulled-back fields is the pullback of `J` applied to them.
  rw [hJX.mlieBracket_vectorField_eq hJY, hJX.mlieBracket_vectorField_eq
      (.refl _ (VectorField.mpullback I I' f (FiberBundle.extend E' (mfderiv I I' f x w)))),
    Filter.EventuallyEq.mlieBracket_vectorField_eq
      (.refl _ (VectorField.mpullback I I' f (FiberBundle.extend E' (mfderiv I I' f x v)))) hJY,
    hN,
    ← mpullback_mlieBracket hJV hJW hfx (by simp), ← mpullback_mlieBracket hV hW hfx (by simp),
    ← mpullback_mlieBracket hJV hW hfx (by simp), ← mpullback_mlieBracket hV hJW hfx (by simp),
    hJZ, hJZ]
  simp only [VectorField.mpullback_apply, map_sub, hx.self_apply_inverse]

end Local

end SmoothAlmostComplexStructure

end TauCeti
