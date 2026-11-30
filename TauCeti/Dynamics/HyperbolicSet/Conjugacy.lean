/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Basic
import Mathlib.Algebra.Module.Submodule.Map
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound

/-!
# Conjugacy of hyperbolic sets

A `C¹` diffeomorphism `h` conjugating two `C¹` diffeomorphisms carries hyperbolic splittings and
compact hyperbolic sets of one to those of the other.

## Main definitions

* `TauCeti.HyperbolicSplitting.map`: the image of a hyperbolic splitting of `f` over `Λ` under a
  conjugacy `h` from `f` to `g`, a hyperbolic splitting of `g` over `h '' Λ`. Its stable and
  unstable subspaces are the images under `Dh` (`TauCeti.HyperbolicSplitting.stable_map`,
  `TauCeti.HyperbolicSplitting.unstable_map`), equivalently the preimages under `D(h⁻¹)` at an
  arbitrary point of `h '' Λ` (`TauCeti.HyperbolicSplitting.stable_map_eq_comap`,
  `TauCeti.HyperbolicSplitting.unstable_map_eq_comap`), its rate is unchanged, and its constant is
  scaled by bounds for `‖Dh‖` on `Λ` and `‖D(h⁻¹)‖` on `h '' Λ`.

## Main results

* `TauCeti.IsHyperbolicSet.image_of_semiconj`: the image of a hyperbolic set under a conjugacy is
  a hyperbolic set of the conjugate map.
-/

public section

open Bundle ContinuousLinearMap Filter Function Set
open scoped Manifold Topology

namespace TauCeti

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N]
  {h : M ≃ₘ^1⟮I, J⟯ N} {Λ : Set M}

/-- Pushing a tangent subspace through the conjugacy commutes with mapping it by the dynamics. -/
private theorem map_mfderiv_map_mfderiv_of_semiconj {f : M → M} {g : N → N}
    (hc : Semiconj h f g) (x : M) (V : Submodule ℝ (TangentSpace I x)) :
    (V.map (mfderiv I J h x).toLinearMap).map (mfderiv J J g (h x)).toLinearMap =
      (V.map (mfderiv I I f x).toLinearMap).map (mfderiv I J h (f x)).toLinearMap := by
  -- The two sides are subspaces of the tangent spaces at `g (h x)` and `h (f x)`, equal points by
  -- `hc x`; both tangent spaces are `F`, and the equation is stated in that common fibre.
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  ext v
  exact h.mfderiv_apply_mfderiv_of_comp_eventuallyEq (by simp) (.of_forall hc) v

/-- A conjugacy sends a tangent subspace family on a set to its derivative image over the image
set. -/
private noncomputable def pushSubspace
    (h : M ≃ₘ^1⟮I, J⟯ N) (V : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
    (y : h '' Λ) : Submodule ℝ (TangentSpace J (y : N)) :=
  let x := (h.toEquiv.image Λ).symm y
  -- The image lies in the tangent space at `h x`, which is the point `y`. Every tangent space
  -- `TangentSpace J z` is `F`, so it is used as a subspace at `y` directly; a cast along
  -- `h x = y` would not reduce at `y = h x` and would only obstruct `pushSubspace_apply_image`.
  (V x).map (mfderiv I J h x).toLinearMap

private theorem pushSubspace_apply_image
    (V : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))) {x : M} (hx : x ∈ Λ) :
    pushSubspace h V ⟨h x, mem_image_of_mem h hx⟩ =
      (V ⟨x, hx⟩).map (mfderiv I J h x).toLinearMap := by
  -- Every tangent space `TangentSpace J z` is `F`, so a subspace of the tangent space at
  -- `h z` is regarded as one at `h x`; this is intended, and `W ⟨x, hx⟩` is the right-hand side.
  let W (z : Λ) : Submodule ℝ (TangentSpace J (h x)) :=
    (V z).map (mfderiv I J h z).toLinearMap
  exact congrArg W ((h.toEquiv.image Λ).symm_apply_apply ⟨x, hx⟩)

/-- At an arbitrary point `y` of the image set, the pushed subspace is the preimage of the subspace
at `h⁻¹ y` under `D(h⁻¹)_y`. -/
private theorem pushSubspace_eq_comap
    (V : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))) (y : h '' Λ) :
    pushSubspace h V y =
      (V ⟨h.symm y, mem_image_equiv.mp y.property⟩).comap (mfderiv J I h.symm y).toLinearMap := by
  obtain ⟨_, x, hx, rfl⟩ := y
  -- `V` is evaluated at `h.symm (h x)`, which is the point `x`; every `TangentSpace I z` is `E`,
  -- so the subspaces at the two base points are compared along `congrArg`, as intended.
  let W (z : Λ) : Submodule ℝ (TangentSpace J (h x)) :=
    (V z).comap (mfderiv J I h.symm (h x)).toLinearMap
  have hsx : (⟨x, hx⟩ : Λ) = ⟨h.symm (h x), by simpa using hx⟩ :=
    Subtype.ext (h.symm_apply_apply x).symm
  refine Eq.trans ?_ (congrArg W hsx)
  rw [pushSubspace_apply_image V hx]
  ext v
  refine ⟨?_, fun hv ↦ ⟨_, hv, h.mfderiv_apply_mfderiv_symm_apply (by simp) x v⟩⟩
  rintro ⟨w, hw, rfl⟩
  exact Submodule.mem_comap.mpr ((h.mfderiv_symm_apply_mfderiv_apply (by simp) x w).symm ▸ hw)

/-- Invariance of a subspace family transfers to its image under the conjugating derivative. -/
private theorem map_pushSubspace {f : M → M} {g : N → N}
    (hc : Semiconj h f g) (hf : MapsTo f Λ Λ) (hg : MapsTo g (h '' Λ) (h '' Λ))
    (V : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
    (hV : ∀ x : Λ, (V x).map (mfderiv I I f x).toLinearMap = V ⟨f x, hf x.property⟩)
    (y : h '' Λ) :
    (pushSubspace h V y).map (mfderiv J J g y).toLinearMap =
      pushSubspace h V ⟨g y, hg y.property⟩ := by
  obtain ⟨_, x, hx, rfl⟩ := y
  have hy : (⟨g (h x), hg (mem_image_of_mem h hx)⟩ : h '' Λ) =
      ⟨h (f x), mem_image_of_mem h (hf hx)⟩ := Subtype.ext (hc x).symm
  rw [hy, pushSubspace_apply_image V hx, pushSubspace_apply_image V (hf hx)]
  -- As in `map_mfderiv_map_mfderiv_of_semiconj`, the fibres at `g (h x)` and `h (f x)` are
  -- both `F`.
  exact (map_mfderiv_map_mfderiv_of_semiconj hc x (V ⟨x, hx⟩)).trans
    (congrArg (fun W ↦ W.map (mfderiv I J h (f x)).toLinearMap) (hV ⟨x, hx⟩))

section Norm

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]

/-- An estimate for one step through a conjugacy, using bounds for both conjugacy derivatives. -/
private theorem norm_mfderiv_apply_le_of_semiconj {f : M → M} {g : N → N}
    (hc : Semiconj h f g) {x : M} {v : TangentSpace I x} {A B C : ℝ}
    (hforward : ‖mfderiv I J h (f x)‖ ≤ A)
    (hbackward : ‖mfderiv J I h.symm (h x)‖ ≤ B)
    (hv : ‖mfderiv I I f x v‖ ≤ C * ‖v‖) :
    ‖mfderiv J J g (h x) (mfderiv I J h x v)‖ ≤ A * C * B * ‖mfderiv I J h x v‖ := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hA : 0 ≤ A := (opNorm_nonneg _).trans hforward
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hv) (norm_pos_iff.mpr hv0)
  have hx : h (f x) = g (h x) := hc x
  have heq := h.mfderiv_apply_mfderiv_of_comp_eventuallyEq (by simp) (.of_forall hc) v
  -- The tangent spaces at `h (f x)` and `g (h x)` are both `F`, so after rewriting the base
  -- point the norm of `heq`'s two sides is taken in the same fibre; this is intended.
  have hnorm :
      ‖mfderiv J J g (h x) (mfderiv I J h x v)‖ = ‖mfderiv I J h (f x) (mfderiv I I f x v)‖ := by
    rw [← hx]
    exact congrArg (fun w : TangentSpace J (h (f x)) ↦ ‖w‖) heq
  have hinverse : ‖v‖ ≤ B * ‖mfderiv I J h x v‖ := by
    have hlen :=
      congrArg (fun w : TangentSpace I (h.symm (h x)) ↦ ‖w‖)
        (h.mfderiv_symm_apply_mfderiv_apply (by simp) x v)
    -- Every `TangentSpace I y` is `E`, so the fixed vector `v` is measured in the fibre over a
    -- varying base point `y`; transporting along `h.symm (h x) = x` gives the norm at `x`.
    have hbase := congrArg (fun y : M ↦ @norm (TangentSpace I y) inferInstance v)
      (h.symm_apply_apply x)
    exact (hlen.trans hbase).symm.le.trans (le_of_opNorm_le _ hbackward _)
  rw [hnorm]
  calc
    _ ≤ A * ‖mfderiv I I f x v‖ := le_of_opNorm_le _ hforward _
    _ ≤ A * (C * (B * ‖mfderiv I J h x v‖)) :=
      mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hinverse hC)) hA
    _ = _ := by ring

/-- A derivative estimate on a subspace family transfers to its image under the conjugating
derivative, scaled by bounds for both conjugacy derivatives. -/
private theorem norm_mfderiv_le_of_mem_pushSubspace {a : M → M} {b : N → N}
    (hab : Semiconj h a b) (ha : MapsTo a Λ Λ) {A B c : ℝ}
    (hAB : ∀ x ∈ Λ, ‖mfderiv I J h x‖ ≤ A) (hBA : ∀ y ∈ h '' Λ, ‖mfderiv J I h.symm y‖ ≤ B)
    (V : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
    (hV : ∀ x : Λ, ∀ v ∈ V x, ‖mfderiv I I a x v‖ ≤ c * ‖v‖)
    (y : h '' Λ) (v : TangentSpace J (y : N)) (hv : v ∈ pushSubspace h V y) :
    ‖mfderiv J J b y v‖ ≤ A * c * B * ‖v‖ := by
  obtain ⟨_, x, hx, rfl⟩ := y
  rw [pushSubspace_apply_image V hx] at hv
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
  exact norm_mfderiv_apply_le_of_semiconj hab (hAB (a x) (ha hx))
    (hBA (h x) (mem_image_of_mem h hx)) (hV ⟨x, hx⟩ w hw)

namespace HyperbolicSplitting

variable {f : M ≃ₘ^1⟮I, I⟯ M} {g : N ≃ₘ^1⟮J, J⟯ N} {A B : ℝ}

/-- The image of a hyperbolic splitting of `f` over `Λ` under a `C¹` diffeomorphism `h`
conjugating `f` to `g`, a hyperbolic splitting of `g` over `h '' Λ`. Its subspaces are the images
under `Dh`, the rate is unchanged, and the constant `C` becomes `A * C * B` for bounds `A` and `B`
on `‖Dh‖` over `Λ` and on `‖D(h⁻¹)‖` over `h '' Λ`. -/
noncomputable def map (S : HyperbolicSplitting I f Λ) (h : M ≃ₘ^1⟮I, J⟯ N) (hc : Semiconj h f g)
    (himage : ⇑f '' Λ = Λ) (hA : 0 < A) (hB : 0 < B)
    (hAB : ∀ x ∈ Λ, ‖mfderiv I J h x‖ ≤ A) (hBA : ∀ y ∈ h '' Λ, ‖mfderiv J I h.symm y‖ ≤ B) :
    HyperbolicSplitting J g (h '' Λ) where
  C := A * S.C * B
  rate := S.rate
  stable := pushSubspace h S.stable
  unstable := pushSubspace h S.unstable
  mapsTo := hc.mapsTo_image S.mapsTo
  C_pos := mul_pos (mul_pos hA S.C_pos) hB
  rate_pos := S.rate_pos
  rate_lt_one := S.rate_lt_one
  isCompl y := by
    obtain ⟨_, x, hx, rfl⟩ := y
    rw [pushSubspace_apply_image _ hx, pushSubspace_apply_image _ hx,
      ← h.mfderivToContinuousLinearEquiv_toLinearMap (by simp)]
    exact Submodule.isCompl_map _ (S.isCompl ⟨x, hx⟩)
  map_stable := map_pushSubspace hc S.mapsTo _ _ S.map_stable
  map_unstable := map_pushSubspace hc S.mapsTo _ _ S.map_unstable
  norm_stable_le y n v hv :=
    (norm_mfderiv_le_of_mem_pushSubspace (hc.iterate_right n) (S.mapsTo.iterate n) hAB hBA
      S.stable (fun x ↦ S.norm_stable_le x n) y v hv).trans_eq (by ring)
  norm_unstable_le y n v hv := by
    have hfsymm : MapsTo f.symm Λ Λ := by
      rintro x hx
      obtain ⟨a, ha, rfl⟩ := himage.symm ▸ hx
      rwa [f.symm_apply_apply]
    have hcsymm : Semiconj h f.symm g.symm :=
      hc.inverses_right f.apply_symm_apply g.symm_apply_apply
    exact (norm_mfderiv_le_of_mem_pushSubspace (hcsymm.iterate_right n) (hfsymm.iterate n) hAB
      hBA S.unstable (fun x ↦ S.norm_unstable_le x n) y v hv).trans_eq (by ring)

section Map

variable (S : HyperbolicSplitting I f Λ) (hc : Semiconj h f g)
    (himage : ⇑f '' Λ = Λ) (hA : 0 < A) (hB : 0 < B)
    (hAB : ∀ x ∈ Λ, ‖mfderiv I J h x‖ ≤ A) (hBA : ∀ y ∈ h '' Λ, ‖mfderiv J I h.symm y‖ ≤ B)

@[simp]
theorem C_map : (S.map h hc himage hA hB hAB hBA).C = A * S.C * B := by
  unfold map; rfl

@[simp]
theorem rate_map : (S.map h hc himage hA hB hAB hBA).rate = S.rate := by
  unfold map; rfl

/-- The stable subspace of `S.map h hc himage hA hB hAB hBA` at `h x` is the image of the stable
subspace of `S` at `x` under `Dh_x`. -/
@[simp]
theorem stable_map {x : M} (hx : x ∈ Λ) :
    (S.map h hc himage hA hB hAB hBA).stable ⟨h x, mem_image_of_mem h hx⟩ =
      (S.stable ⟨x, hx⟩).map (mfderiv I J h x).toLinearMap := by
  unfold map; exact pushSubspace_apply_image _ hx

/-- The unstable subspace of `S.map h hc himage hA hB hAB hBA` at `h x` is the image of the
unstable subspace of `S` at `x` under `Dh_x`. -/
@[simp]
theorem unstable_map {x : M} (hx : x ∈ Λ) :
    (S.map h hc himage hA hB hAB hBA).unstable ⟨h x, mem_image_of_mem h hx⟩ =
      (S.unstable ⟨x, hx⟩).map (mfderiv I J h x).toLinearMap := by
  unfold map; exact pushSubspace_apply_image _ hx

/-- The stable subspace of `S.map h hc himage hA hB hAB hBA` at an arbitrary point `y` of `h '' Λ`
is the preimage of the stable subspace of `S` at `h⁻¹ y` under `D(h⁻¹)_y`. -/
theorem stable_map_eq_comap (y : h '' Λ) :
    (S.map h hc himage hA hB hAB hBA).stable y =
      (S.stable ⟨h.symm y, mem_image_equiv.mp y.property⟩).comap
        (mfderiv J I h.symm y).toLinearMap := by
  unfold map; exact pushSubspace_eq_comap _ y

/-- The unstable subspace of `S.map h hc himage hA hB hAB hBA` at an arbitrary point `y` of
`h '' Λ` is the preimage of the unstable subspace of `S` at `h⁻¹ y` under `D(h⁻¹)_y`. -/
theorem unstable_map_eq_comap (y : h '' Λ) :
    (S.map h hc himage hA hB hAB hBA).unstable y =
      (S.unstable ⟨h.symm y, mem_image_equiv.mp y.property⟩).comap
        (mfderiv J I h.symm y).toLinearMap := by
  unfold map; exact pushSubspace_eq_comap _ y

end Map

end HyperbolicSplitting

end Norm

variable [IsManifold I 1 M] [IsManifold J 1 N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]

/-- Conjugate `C¹` diffeomorphisms have conjugate hyperbolic sets, for any continuous Riemannian
metric on the target. See `TauCeti.HyperbolicSplitting.map` for the image of a splitting, with its
subspaces and constants. -/
theorem IsHyperbolicSet.image_of_semiconj
    [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]
    {f : M ≃ₘ^1⟮I, I⟯ M} {g : N ≃ₘ^1⟮J, J⟯ N}
    (hΛ : IsHyperbolicSet I f Λ) (hc : Semiconj h f g) :
    IsHyperbolicSet J g (h '' Λ) := by
  let _ := hΛ.isContinuousRiemannianBundle
  obtain ⟨S⟩ := hΛ.nonempty_hyperbolicSplitting
  have hK := hΛ.isCompact.image h.continuous
  have hginv : g '' (h '' Λ) = h '' Λ :=
    (hc.set_image Λ).symm.trans (congrArg (Set.image h) hΛ.image_eq)
  obtain ⟨A, hA, hAB⟩ := hΛ.isCompact.exists_pos_bound_norm_mfderiv
    (fun x _ ↦ h.contMDiffAt (x := x))
  obtain ⟨B, hB, hBA⟩ := hK.exists_pos_bound_norm_mfderiv
    (fun y _ ↦ h.symm.contMDiffAt (x := y))
  exact .mk hK hginv (S.map h hc hΛ.image_eq hA hB hAB hBA)

end TauCeti
