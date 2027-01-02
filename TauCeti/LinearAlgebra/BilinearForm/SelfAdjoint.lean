/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Symmetric
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Self-adjoint endomorphisms of a symmetric bilinear form

Let `B` be a symmetric bilinear form on a module `M`. An endomorphism `A` of `M` is self-adjoint
for `B` exactly when the bilinear form `(x, y) ↦ B(A x, y)` is symmetric. When `B` is a
nondegenerate form on a finite-dimensional vector space, every bilinear form arises in this way
from a unique endomorphism, so the self-adjoint endomorphisms correspond to the symmetric
bilinear forms: on a space of dimension `n` they make up a space of dimension `n (n + 1) / 2`.
Likewise, for an alternating form `B`, an endomorphism `A` is self-adjoint when the form
`(x, y) ↦ B(A x, y)` is alternating; over a commutative semiring in which `2` is left regular
the converse holds too.

The file also records the self-adjoint endomorphisms built from vectors. For any bilinear form
`B`, the endomorphism `x ↦ B(x, u) w` has the adjoint `x ↦ B(w, x) u`. So for symmetric `B` the
endomorphism `x ↦ B(u, x) w + B(w, x) u` is self-adjoint. An equivalence `e` preserving `B`
conjugates `x ↦ B(u, x) w` to `x ↦ B(e u, x) e w`.

## Main declarations

* `LinearMap.BilinForm.IsSymm.isSymm_compLeft_iff`: `A` is self-adjoint exactly when
  `(x, y) ↦ B(A x, y)` is symmetric.
* `LinearMap.BilinForm.IsAlt.isSelfAdjoint_of_isAlt_compLeft`: for an alternating form `B`, `A`
  is self-adjoint when `(x, y) ↦ B(A x, y)` is alternating.
* `LinearMap.BilinForm.IsAlt.isAlt_compLeft_iff`: over a commutative semiring in which `2` is
  left regular, `A` is self-adjoint for an alternating form `B` exactly when `(x, y) ↦ B(A x, y)` is
  alternating.
* `LinearMap.BilinForm.finrank_selfAdjointSubmodule`: for a nondegenerate symmetric form on a
  space of dimension `n`, the self-adjoint endomorphisms make up a space of dimension
  `n (n + 1) / 2`.
* `LinearMap.BilinForm.isAdjointPair_smulRight_flip`: the adjoint of `x ↦ B(x, u) w`.
* `LinearMap.BilinForm.IsSymm.isSelfAdjoint_smulRight_add_smulRight`: for symmetric `B`, the
  endomorphism `x ↦ B(u, x) w + B(w, x) u` is self-adjoint.
* `LinearMap.IsOrthogonal.conj_smulRight`: the conjugate of `x ↦ B(u, x) w` by an equivalence
  preserving the form.
-/

public section

open Module

namespace LinearMap

namespace BilinForm

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {B : LinearMap.BilinForm R M} {A : Module.End R M}

/-- For a symmetric bilinear form `B`, an endomorphism `A` is self-adjoint exactly when the
bilinear form `(x, y) ↦ B(A x, y)` is symmetric. -/
theorem IsSymm.isSymm_compLeft_iff (hB : B.IsSymm) :
    (B.compLeft A).IsSymm ↔ B.IsSelfAdjoint A := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  · simpa only [compLeft_apply, hB.eq (A y) x] using h.eq x y
  · simpa only [compLeft_apply, hB.eq (A y) x] using h x y

/-- For an alternating bilinear form `B`, an endomorphism `A` is self-adjoint when the bilinear
form `(x, y) ↦ B(A x, y)` is alternating. -/
theorem IsAlt.isSelfAdjoint_of_isAlt_compLeft (hB : B.IsAlt) (h : (B.compLeft A).IsAlt) :
    B.IsSelfAdjoint A := fun x y ↦ by
  -- Both alternating forms are skew-symmetric, so `B(A x, y)` and `B(x, A y)` are both additive
  -- inverses of `B(A y, x)`.
  have h₁ : B (A x) y + B (A y) x = 0 := by simpa using congr($(h.add_flip_eq_zero) x y)
  have h₂ : B (A y) x + B x (A y) = 0 := by simpa using congr($(hB.add_flip_eq_zero) (A y) x)
  exact left_neg_eq_right_neg h₁ h₂

/-- For an alternating bilinear form `B` over a commutative semiring in which `2` is left regular
(for instance a ring without zero divisors in which `2 ≠ 0`), an endomorphism `A` is self-adjoint
exactly when the bilinear form `(x, y) ↦ B(A x, y)` is alternating. -/
theorem IsAlt.isAlt_compLeft_iff (hB : B.IsAlt) (h2 : IsLeftRegular (2 : R)) :
    (B.compLeft A).IsAlt ↔ B.IsSelfAdjoint A := by
  refine ⟨hB.isSelfAdjoint_of_isAlt_compLeft, fun hA x ↦ ?_⟩
  -- By skew-symmetry of `B` and self-adjointness, `2 * B(A x, x) = 0`.
  have h : B (A x) x + B x (A x) = 0 := by simpa using congr($(hB.add_flip_eq_zero) (A x) x)
  rw [← hA x x, ← two_mul] at h
  rw [compLeft_apply]
  exact h2.mul_left_eq_zero_iff.mp h

variable (B) in
/-- For a bilinear form `B`, the endomorphism `x ↦ B(x, u) w` has the adjoint
`x ↦ B(w, x) u`. -/
theorem isAdjointPair_smulRight_flip (u w : M) :
    IsAdjointPair B B ((B.flip u).smulRight w) ((B w).smulRight u) := fun x y ↦ by
  simp only [smulRight_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, flip_apply]
  ring

/-- For a symmetric bilinear form `B`, the endomorphism `x ↦ B(u, x) w` has the adjoint
`x ↦ B(w, x) u`. -/
theorem IsSymm.isAdjointPair_smulRight (hB : B.IsSymm) (u w : M) :
    IsAdjointPair B B ((B u).smulRight w) ((B w).smulRight u) := by
  have h : B.flip u = B u := LinearMap.ext fun x ↦ hB.eq x u
  rw [← h]
  exact isAdjointPair_smulRight_flip B u w

/-- For a symmetric bilinear form `B`, the endomorphism `x ↦ B(u, x) w + B(w, x) u` is
self-adjoint. -/
theorem IsSymm.isSelfAdjoint_smulRight_add_smulRight (hB : B.IsSymm) (u w : M) :
    B.IsSelfAdjoint ((B u).smulRight w + (B w).smulRight u) := by
  have h := (hB.isAdjointPair_smulRight u w).add (hB.isAdjointPair_smulRight w u)
  rwa [add_comm ((B w).smulRight u : M → M)] at h

end CommSemiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M} {A : End R M}

/-- Composing a symmetric form on the left with a skew-adjoint endomorphism gives an alternating
form when two is left regular. -/
theorem IsSymm.isAlt_compLeft_of_skewAdjoint (hB : B.IsSymm) (h2 : IsLeftRegular (2 : R))
    (hA : B.IsSkewAdjoint A) : LinearMap.IsAlt (B.compLeft A) := by
  intro x
  rw [compLeft_apply]
  have hx : B (A x) x = -B (A x) x := by
    simpa only [Pi.neg_apply, map_neg, hB.eq x (A x)] using hA x x
  exact h2.mul_left_eq_zero_iff.mp (by rw [two_mul, add_eq_zero_iff_eq_neg.mpr hx])

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

/-- The endomorphisms self-adjoint for a nondegenerate symmetric bilinear form on a vector space
of dimension `n` make up a space of dimension `n (n + 1) / 2`: the map `A ↦ B(A ·, ·)` carries
them bijectively onto the symmetric bilinear forms. -/
theorem finrank_selfAdjointSubmodule (hB : B.IsSymm) (hB' : B.Nondegenerate) :
    finrank K B.selfAdjointSubmodule = finrank K V * (finrank K V + 1) / 2 := by
  -- The linear map `A ↦ B(A ·, ·)` from the endomorphisms to the bilinear forms is injective.
  let f : Module.End K V →ₗ[K] LinearMap.BilinForm K V := LinearMap.compRight K B
  have hf (A : Module.End K V) : f A = B.compLeft A := LinearMap.ext₂ fun x y ↦ by simp [f]
  have hinj : Function.Injective f := fun A A' h ↦
    B.compLeft_injective hB' (by rw [← hf, ← hf, h])
  -- It carries the self-adjoint endomorphisms onto the symmetric bilinear forms.
  have hmap : B.selfAdjointSubmodule.map f = symmSubmodule K V := by
    refine le_antisymm ?_ fun β hβ ↦ ?_
    · rintro _ ⟨A, hA, rfl⟩
      rw [mem_symmSubmodule, hf]
      exact hB.isSymm_compLeft_iff.mpr hA
    · have h : B.compLeft (symmCompOfNondegenerate β B hB') = β := LinearMap.ext₂ fun x y ↦ by
        rw [compLeft_apply, comp_symmCompOfNondegenerate_apply]
      refine ⟨symmCompOfNondegenerate β B hB', hB.isSymm_compLeft_iff.mp ?_, (hf _).trans h⟩
      rw [h]
      exact mem_symmSubmodule.mp hβ
  rw [← finrank_symmSubmodule, ← hmap, (Submodule.equivMapOfInjective f hinj _).finrank_eq]

end Field

end BilinForm

namespace IsOrthogonal

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M} {e : M ≃ₗ[R] M}

/-- The conjugate of the endomorphism `x ↦ B(u, x) w` by an equivalence `e` preserving the
bilinear form `B` is `x ↦ B(e u, x) e w`. -/
theorem conj_smulRight (he : B.IsOrthogonal e) (u w : M) :
    e.conj ((B u).smulRight w) = (B (e u)).smulRight (e w) :=
  LinearMap.ext fun x ↦ by
    have h := he u (e.symm x)
    rw [e.apply_symm_apply] at h
    simp [LinearEquiv.conj_apply_apply, h]

end IsOrthogonal

end LinearMap
