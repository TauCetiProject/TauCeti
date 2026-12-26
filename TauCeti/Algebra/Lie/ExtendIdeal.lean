/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Extending a homomorphism from a Lie ideal

Let `I` be an ideal of a Lie algebra `L`, and let `j : M → L` be a linear map with commuting image
such that `L = j M + I`. A homomorphism `ψ : I → L'` of Lie algebras and a linear map `τ : M → L'`
with commuting image define a homomorphism `L → L'` as soon as they agree on the overlap of `j M`
and `I`, and `ψ` intertwines the bracket with `j m` and the bracket with `τ m`.

The case of interest is a reductive Lie algebra with `I` its derived ideal and `M` a Cartan
subalgebra.

## Main definitions

* `LieHom.extendIdeal`: the extension to `L`.

## Main results

* `LieHom.ext_of_range_sup_ideal_eq_top`: a homomorphism is determined on `j M` and `I`.
-/

public section

namespace LieHom

variable {R L L' M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
  [AddCommGroup M] [Module R M] {I : LieIdeal R L} (ψ : I →ₗ⁅R⁆ L') {j : M →ₗ[R] L}
  {τ : M →ₗ[R] L'}

private theorem coprod_surjective (h : LinearMap.range j ⊔ I.toSubmodule = ⊤) :
    Function.Surjective (j.coprod I.toSubmodule.subtype) := by
  rw [← LinearMap.range_eq_top, LinearMap.range_coprod, Submodule.range_subtype, h]

private theorem exists_add_eq (h : LinearMap.range j ⊔ I.toSubmodule = ⊤) (a : L) :
    ∃ (m : M) (x : I), j m + x = a :=
  have ⟨⟨m, x⟩, hmx⟩ := coprod_surjective h a
  ⟨m, x, hmx⟩

private theorem ker_coprod_le (hag : ∀ (m : M) (x : I), j m = x → τ m = ψ x) :
    LinearMap.ker (j.coprod I.toSubmodule.subtype) ≤
      LinearMap.ker (τ.coprod (ψ : I →ₗ[R] L')) := by
  rintro ⟨m, x⟩ h
  replace h : j m + (x : L) = 0 := h
  have h' := hag m (-x) (by simpa using eq_neg_of_add_eq_zero_left h)
  simp [h']

/-- The linear map `j m + x ↦ τ m + ψ x`. -/
private noncomputable def extendLinear (h : LinearMap.range j ⊔ I.toSubmodule = ⊤)
    (hag : ∀ (m : M) (x : I), j m = x → τ m = ψ x) : L →ₗ[R] L' :=
  (j.coprod I.toSubmodule.subtype).liftOfSurjective (coprod_surjective h)
    ⟨τ.coprod (ψ : I →ₗ[R] L'), ker_coprod_le ψ hag⟩

private theorem extendLinear_add (h : LinearMap.range j ⊔ I.toSubmodule = ⊤)
    (hag : ∀ (m : M) (x : I), j m = x → τ m = ψ x) (m : M) (x : I) :
    extendLinear ψ h hag (j m + x) = τ m + ψ x :=
  LinearMap.equivOfSurjective_apply (coprod_surjective h) (ker_coprod_le ψ hag) (m := (m, x))

/-- **Extension of a homomorphism from an ideal.** Let `L = j M + I`, where the images of `j` and of
`τ` are commutative. If `τ m = ψ x` whenever `j m = x` in `L`, and `ψ ⁅j m, x⁆ = ⁅τ m, ψ x⁆` for all
`m` and all `x ∈ I`, this is the homomorphism `L → L'` equal to `ψ` on the ideal `I` and with value
`τ m` at `j m`. -/
noncomputable def extendIdeal (h : LinearMap.range j ⊔ I.toSubmodule = ⊤)
    (hj : ∀ m m', ⁅j m, j m'⁆ = 0) (hτ : ∀ m m', ⁅τ m, τ m'⁆ = 0)
    (hag : ∀ (m : M) (x : I), j m = x → τ m = ψ x)
    (hbr : ∀ (m : M) (x : I), ψ ⁅j m, x⁆ = ⁅τ m, ψ x⁆) : L →ₗ⁅R⁆ L' :=
  { extendLinear ψ h hag with
    map_lie' := by
      intro a b
      obtain ⟨m, x, rfl⟩ := exists_add_eq h a
      obtain ⟨n, y, rfl⟩ := exists_add_eq h b
      have key : ⁅j m + (x : L), j n + (y : L)⁆ =
          j 0 + ((⁅j m, y⁆ - ⁅j n, x⁆ + ⁅x, y⁆ : I) : L) := by
        have hs : ⁅(x : L), j n⁆ = -⁅j n, (x : L)⁆ := (lie_skew _ _).symm
        rw [add_lie, lie_add, lie_add, hj, hs, map_zero]
        simp only [LieSubmodule.coe_add, LieSubmodule.coe_sub, LieSubmodule.coe_bracket,
          LieIdeal.coe_bracket_of_module]
        abel
      have hs' : ⁅ψ x, τ n⁆ = -⁅τ n, ψ x⁆ := (lie_skew _ _).symm
      change extendLinear ψ h hag ⁅j m + (x : L), j n + (y : L)⁆ =
        ⁅extendLinear ψ h hag (j m + x), extendLinear ψ h hag (j n + y)⁆
      rw [key, extendLinear_add, extendLinear_add, extendLinear_add, map_zero, map_add, map_sub,
        hbr, hbr, map_lie, add_lie, lie_add, lie_add, hτ, hs']
      abel }

variable (h : LinearMap.range j ⊔ I.toSubmodule = ⊤)
    (hj : ∀ m m', ⁅j m, j m'⁆ = 0) (hτ : ∀ m m', ⁅τ m, τ m'⁆ = 0)
    (hag : ∀ (m : M) (x : I), j m = x → τ m = ψ x)
    (hbr : ∀ (m : M) (x : I), ψ ⁅j m, x⁆ = ⁅τ m, ψ x⁆)

private theorem extendIdeal_add (m : M) (x : I) :
    extendIdeal ψ h hj hτ hag hbr (j m + x) = τ m + ψ x := extendLinear_add ψ h hag m x

@[simp]
theorem extendIdeal_apply_ideal (x : I) : extendIdeal ψ h hj hτ hag hbr x = ψ x := by
  simpa using extendIdeal_add ψ h hj hτ hag hbr 0 x

@[simp]
theorem extendIdeal_apply (m : M) : extendIdeal ψ h hj hτ hag hbr (j m) = τ m := by
  simpa using extendIdeal_add ψ h hj hτ hag hbr m 0

/-- If `L = j M + I`, homomorphisms out of `L` that agree on `I` and on the image of `j` are
equal. -/
theorem ext_of_range_sup_ideal_eq_top {f g : L →ₗ⁅R⁆ L'}
    (h : LinearMap.range j ⊔ I.toSubmodule = ⊤) (hm : ∀ m, f (j m) = g (j m))
    (hI : ∀ x : I, f x = g x) : f = g := by
  ext a
  obtain ⟨m, x, rfl⟩ := exists_add_eq h a
  rw [map_add, map_add, hm, hI]

end LieHom
