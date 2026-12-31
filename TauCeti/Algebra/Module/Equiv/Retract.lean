/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Automorphisms of a retract

Let `i : M → N` and `r : N → M` be linear maps with `r ∘ i = 1`, so that `N` is the direct sum of
the image of `i` and the kernel of `r`. An automorphism `g` of `M` extends to the automorphism
`i ∘ g ∘ r + (1 - i ∘ r)` of `N`, which is `g` on the image of `i` and the identity on the kernel of
`r`. This identifies the automorphism group of `M` with a subgroup of that of `N`, defined by linear
equations: `f` is an extension exactly when `f ∘ (1 - i ∘ r) = 1 - i ∘ r = (1 - i ∘ r) ∘ f`.

A finitely generated projective module is a retract of a finite free one, and this identification
presents its automorphisms as matrices satisfying linear equations.

## Main definitions

* `LinearEquiv.autOfRetract`: the extension of automorphisms, as a group homomorphism.
* `LinearEquiv.autEquivOfRetract`: the isomorphism onto its range.

## Main results

* `LinearEquiv.mem_range_autOfRetract_iff`: the linear equations of the range.
-/

public section

namespace LinearEquiv

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {i : M →ₗ[R] N} {r : N →ₗ[R] M} (h : r ∘ₗ i = .id)

/-- **Extension of automorphisms from a retract**: for `r ∘ i = 1`, the automorphism `g` of `M` is
sent to the automorphism `i ∘ g ∘ r + (1 - i ∘ r)` of `N`. -/
def autOfRetract : (M ≃ₗ[R] M) →* (N ≃ₗ[R] N) where
  toFun g :=
    { toLinearMap := i ∘ₗ g.toLinearMap ∘ₗ r + (.id - i ∘ₗ r)
      invFun x := i (g.symm (r x)) + (x - i (r x))
      left_inv x := by
        have h' (m : M) : r (i m) = m := LinearMap.congr_fun h m
        simp [h']
      right_inv x := by
        have h' (m : M) : r (i m) = m := LinearMap.congr_fun h m
        simp [h'] }
  map_one' := by ext; simp
  map_mul' f g := by
    have h' (m : M) : r (i m) = m := LinearMap.congr_fun h m
    ext; simp [h']

/-- The extension of `g` is `i ∘ g ∘ r + (1 - i ∘ r)`. -/
theorem autOfRetract_apply (g : M ≃ₗ[R] M) (x : N) :
    autOfRetract h g x = i (g (r x)) + (x - i (r x)) :=
  (rfl)

/-- The extension of `g` induces `g` on `M` through the retraction. -/
@[simp]
theorem apply_autOfRetract_apply (g : M ≃ₗ[R] M) (x : N) :
    r (autOfRetract h g x) = g (r x) := by
  have h' (m : M) : r (i m) = m := LinearMap.congr_fun h m
  simp [autOfRetract_apply, h']

/-- The extension of `g` is `g` on the image of `M`. -/
@[simp]
theorem autOfRetract_apply_apply (g : M ≃ₗ[R] M) (m : M) :
    autOfRetract h g (i m) = i (g m) := by
  have h' (m : M) : r (i m) = m := LinearMap.congr_fun h m
  simp [autOfRetract_apply, h']

/-- Extension of automorphisms from a retract is injective. -/
theorem autOfRetract_injective : Function.Injective (autOfRetract h) := fun f g hfg ↦ by
  have h' (m : M) : r (i m) = m := LinearMap.congr_fun h m
  ext m
  rw [← h' (f m), ← h' (g m), ← autOfRetract_apply_apply h, ← autOfRetract_apply_apply h, hfg]

/-- **The linear equations of the automorphisms extended from a retract**: `f` is the extension of
an automorphism of `M` exactly when it fixes the kernel of `r` pointwise and does not change the
component of a vector in this kernel. -/
theorem mem_range_autOfRetract_iff {f : N ≃ₗ[R] N} :
    f ∈ (autOfRetract h).range ↔
      ∀ x, f (x - i (r x)) = x - i (r x) ∧ f x - i (r (f x)) = x - i (r x) := by
  have h' (m : M) : r (i m) = m := LinearMap.congr_fun h m
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨g, rfl⟩ x
    refine ⟨by simp [autOfRetract_apply, h'], ?_⟩
    rw [apply_autOfRetract_apply, autOfRetract_apply, add_sub_cancel_left]
  -- `f` and its inverse preserve the image of `i`
  have h1 (m : M) : i (r (f (i m))) = f (i m) := by
    have := (hf (i m)).2
    rw [h', sub_self, sub_eq_zero] at this
    exact this.symm
  have h2 (m : M) : i (r (f.symm (i m))) = f.symm (i m) := by
    have := (hf (f.symm (i m))).2
    rw [apply_symm_apply, h', sub_self] at this
    exact (sub_eq_zero.mp this.symm).symm
  refine ⟨.ofLinearMap (r ∘ₗ f.toLinearMap ∘ₗ i) (r ∘ₗ f.symm.toLinearMap ∘ₗ i) ?_ ?_, ?_⟩
  · ext m
    simp [h2, h']
  · ext m
    simp [h1, h']
  · ext x
    have hx := (hf x).1
    rw [map_sub, sub_eq_iff_eq_add] at hx
    rw [autOfRetract_apply]
    simp [h1, hx, add_comm]

/-- **The automorphisms of a retract `M` of `N` are the automorphisms of `N` extended from it.** -/
noncomputable def autEquivOfRetract : (M ≃ₗ[R] M) ≃* (autOfRetract h).range :=
  MonoidHom.ofInjective (autOfRetract_injective h)

/-- The underlying automorphism of `autEquivOfRetract h g` is the extension of `g`. -/
@[simp]
theorem coe_autEquivOfRetract (g : M ≃ₗ[R] M) :
    (autEquivOfRetract h g : N ≃ₗ[R] N) = autOfRetract h g :=
  (rfl)

/-- The inverse of `autEquivOfRetract` restricts an extended automorphism to `M`: it is `r ∘ f ∘ i`.
-/
@[simp]
theorem autEquivOfRetract_symm_apply (f : (autOfRetract h).range) (m : M) :
    (autEquivOfRetract h).symm f m = r ((f : N ≃ₗ[R] N) (i m)) := by
  obtain ⟨g, rfl⟩ := (autEquivOfRetract h).surjective f
  have h' (m : M) : r (i m) = m := LinearMap.congr_fun h m
  rw [MulEquiv.symm_apply_apply, coe_autEquivOfRetract, apply_autOfRetract_apply, h']

end LinearEquiv
