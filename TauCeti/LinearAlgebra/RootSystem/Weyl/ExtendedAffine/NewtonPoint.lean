/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.AffineSpace.NewtonPoint
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative

/-!
# Dominant Newton points in the coweight space

Let `P` be a finite, reduced and crystallographic root pairing over a linearly ordered field, with
coweight space `N` and extended affine Weyl group `W_ext = P∨ ⋊ W`, and let `σ` be an endomorphism
of `W_ext`, for instance the conjugation by an automorphism of `P`. If the twisted norm
`f · σ f ⋯ σ^(n-1) f` is the translation by `x`, for some `n ≠ 0` with `σⁿ f = f`, the Newton point
of `f` is the vector `x / n` of `N` (`MonoidHom.newtonVector`). The **dominant Newton point** is the
element of its Weyl orbit in the dominant chamber of a base. Such `n` exists for every `f` periodic
under `σ`, as the Weyl group is finite. Twisted conjugation by a periodic element moves the Newton
point in its Weyl orbit and fixes the dominant Newton point. If `P` is a root system and `σ` is the
conjugation by an automorphism, every element is periodic, and the dominant Newton point is an
invariant of the `σ`-conjugacy class.

For a root datum over `ℤ`, where `W_ext` is the Iwahori–Weyl group `N ⋊ W`, the vector
`RootPairing.Base.dominantNewtonPoint` of `ℚ ⊗ N` is defined in the same way. The two are not
compared here. Over a field the Newton point lies in the same space as the fundamental alcove, which
defines the length and the Bruhat order on `W_ext`.

## Main definitions

* `RootPairing.Base.dominantNewtonVector`: the dominant Newton point.

## Main results

* `RootPairing.exists_isNormTranslation`: some twisted norm of a periodic element is a translation.
* `RootPairing.Base.dominantNewtonVector_eq`: it is `x⁺ / n`, where `x⁺` is the dominant element of
  the Weyl orbit of `x`.
* `RootPairing.Base.dominantNewtonVector_mul_mul_inv`: **it is invariant under `σ`-conjugation
  by periodic elements.**

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §§2–3.
-/

public section

open Function Set TauCeti

/-! ### Existence of the Newton point -/

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

/-- **Some twisted norm is a translation.** If the Weyl group is finite and the element `w` of the
extended affine Weyl group is periodic under `σ`, there is `n ≠ 0` with `σⁿ w = w` for which
`w · σ w ⋯ σ^(n-1) w` is a translation. -/
theorem exists_isNormTranslation [Finite P.weylGroup]
    {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup} {w : P.extendedAffineWeylGroup}
    (hw : w ∈ periodicPts σ) :
    ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x := by
  have hle : MonoidHom.mrange (AffineEquiv.linearHom.comp P.extendedAffineWeylGroup.subtype) ≤
      (Subgroup.closure (range P.coreflection)).toSubmonoid := by
    rintro _ ⟨g, rfl⟩
    simpa using (P.mem_extendedAffineWeylGroup_iff.mp g.property).1
  have := P.finite_closure_range_coreflection
  have := Finite.Set.subset _ hle
  exact MonoidHom.exists_isNormTranslation hw

end RootPairing

/-! ### The dominant Newton point -/

namespace RootPairing.Base

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] {b : P.Base}
  {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}

variable (b σ) in
/-- **The dominant Newton point** of an element `f` of the extended affine Weyl group, for an
endomorphism `σ`: the dominant element of the Weyl orbit of the vector `x / n`, where the twisted
norm `f · σ f ⋯ σ^(n-1) f` is the translation by `x`, for some `n ≠ 0` with `σⁿ f = f`. If there is
no such `n`, it is `0`; there always is one if `f` is periodic under `σ`. It is a vector of the
coweight space. -/
noncomputable def dominantNewtonVector (f : P.extendedAffineWeylGroup) : N :=
  P.flip.dominantRepresentative b.flip (P.extendedAffineWeylGroup.subtype.newtonVector σ f)

/-- The dominant Newton point is the dominant representative of the Newton point. -/
theorem dominantNewtonVector_def (f : P.extendedAffineWeylGroup) :
    b.dominantNewtonVector σ f = P.flip.dominantRepresentative b.flip
      (P.extendedAffineWeylGroup.subtype.newtonVector σ f) :=
  (rfl)

/-- The dominant Newton point is dominant. -/
theorem dominantNewtonVector_mem_dominantChamber (f : P.extendedAffineWeylGroup) :
    b.dominantNewtonVector σ f ∈ dominantChamber P.flip b.flip :=
  P.flip.dominantRepresentative_mem_dominantChamber b.flip _

/-- **The dominant Newton point is `x⁺ / n`** when `n ≠ 0`, `σⁿ f = f` and the `n`-th twisted norm
of `f` is the translation by `x`, where `x⁺` is the dominant element of the Weyl orbit of `x`. -/
theorem dominantNewtonVector_eq {f : P.extendedAffineWeylGroup} {n : ℕ} {x : N}
    (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ f n x) :
    b.dominantNewtonVector σ f = (n : R)⁻¹ • P.flip.dominantRepresentative b.flip x := by
  rw [dominantNewtonVector_def, h.newtonVector_eq,
    P.flip.dominantRepresentative_smul_of_nonneg b.flip (by positivity)]

/-- An element fixed by `σ` which is the translation by `x` has as dominant Newton point the
dominant element of the Weyl orbit of `x`. -/
theorem dominantNewtonVector_of_eq_constVAdd {f : P.extendedAffineWeylGroup} {x : N}
    (hf : σ f = f) (hx : f.val = AffineEquiv.constVAdd R N x) :
    b.dominantNewtonVector σ f = P.flip.dominantRepresentative b.flip x := by
  rw [dominantNewtonVector_def, MonoidHom.newtonVector_of_eq_constVAdd hf hx]

/-- An element without admissible exponent has dominant Newton point `0`. -/
theorem dominantNewtonVector_of_not_exists {f : P.extendedAffineWeylGroup}
    (h : ¬ ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ f n x) :
    b.dominantNewtonVector σ f = 0 := by
  rw [dominantNewtonVector_def, MonoidHom.newtonVector_of_not_exists h, dominantRepresentative_zero]

variable (b σ) in
/-- The dominant Newton point of `1` is `0`. -/
@[simp]
theorem dominantNewtonVector_one : b.dominantNewtonVector σ 1 = 0 := by
  simp [dominantNewtonVector_def]

/-- **The dominant Newton point is invariant under `σ`-conjugation** `f ↦ g f σ(g)⁻¹` by elements
`g` periodic under `σ`. For a root system and the conjugation `σ` by an automorphism every `g` is
periodic (`RootPairing.mem_periodicPts_conjExtendedAffineWeylGroup`). -/
theorem dominantNewtonVector_mul_mul_inv (f : P.extendedAffineWeylGroup)
    {g : P.extendedAffineWeylGroup} (hg : g ∈ periodicPts σ) :
    b.dominantNewtonVector σ (g * f * (σ g)⁻¹) = b.dominantNewtonVector σ f := by
  obtain ⟨w, hw⟩ := P.exists_flip_weylGroup_smul_eq_of_mem_closure_range_coreflection
    (P.mem_extendedAffineWeylGroup_iff.mp g.property).1
  have h := P.extendedAffineWeylGroup.subtype.newtonVector_mul_mul_inv f hg
  rw [Subgroup.subtype_apply, ← hw] at h
  rw [dominantNewtonVector_def, h, dominantRepresentative_weylGroup_smul, dominantNewtonVector_def]

/-- The elements `σ f` and `f` have the same dominant Newton point, for `f` periodic under `σ`. -/
theorem dominantNewtonVector_map {f : P.extendedAffineWeylGroup} (hf : f ∈ periodicPts σ) :
    b.dominantNewtonVector σ (σ f) = b.dominantNewtonVector σ f := by
  rw [← dominantNewtonVector_mul_mul_inv (σ f) hf, mul_inv_cancel_right]

end RootPairing.Base
