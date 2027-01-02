/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Length
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Inversions.Flip
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.AlcoveShift
import TauCeti.LinearAlgebra.RootSystem.Weyl.MinimalCosetRep

/-!
# The dominant normal form in the Iwahori–Weyl group

Let `b` be a base of a finite root datum `P` with cocharacter lattice `N` and Weyl group `W`, and
let `N ⋊ W` be its Iwahori–Weyl group. Every `f ∈ N ⋊ W` is uniquely of the form

`f = x t_λ y`

with `x, y ∈ W` and `λ ∈ N` dominant such that no inversion of `y⁻¹` is orthogonal to `λ`
(`RootPairing.Base.existsUnique_dominantNormalForm`). For the length function
`RootPairing.Base.iwahoriWeylLength` the last condition says that `t_λ y` has minimal length in the
coset `W t_λ y` (`RootPairing.Base.existsUnique_dominantNormalForm_isMinimalInFiniteCoset`), and
then `ℓ(f) + ℓ(y) = ℓ(x) + ℓ(t_λ)`
(`RootPairing.Base.iwahoriWeylLength_add_ncard_inversions_normalFormRight`). The normal form is
defined by the condition on inversions, so that it does not need the instances on the irreducible
components of `P` that the length needs.

The cocharacter `λ` classifies the double coset `W f W`
(`RootPairing.Base.normalFormCocharacter_eq_normalFormCocharacter_iff`). For `P` the root datum of
a split reductive group over a local field these double cosets index the double cosets of a
hyperspecial subgroup, and the classification is the Cartan decomposition.

The proof is a computation of inversions. Write `f = w t_x` with `w ∈ W` and `x ∈ N`. There is
exactly one `v ∈ W` whose inversions are the positive roots that are negative on `x`, it carries `x`
to a dominant cocharacter, and the normal form is `f = (w v⁻¹) t_{v x} v`. Among the elements
`u t_x` of the coset `W f`, a positive root `α` contributes `|α(x)|` or `|α(x) + 1|` to the length
according to the sign of `u α`, so the length is minimal exactly for `u = v`, by
`RootPairing.Base.isMinimalInFiniteCoset_weylGroupToExtendedAffine_mul_cocharacterTranslation_iff`.

## Main definitions

* `RootPairing.Base.normalFormLeft`, `RootPairing.Base.normalFormCocharacter` and
  `RootPairing.Base.normalFormRight`: the components `x`, `λ` and `y` of the normal form.
* `RootPairing.Base.IsMinimalInFiniteCoset`: `f` has minimal length in `W f`.

## Main results

* `RootPairing.Base.existsUnique_dominantNormalForm` and
  `RootPairing.Base.existsUnique_dominantNormalForm_isMinimalInFiniteCoset`: **existence and
  uniqueness of the normal form**, in terms of inversions and in terms of minimal length.
* `RootPairing.Base.normalFormLeft_eq`, `RootPairing.Base.normalFormCocharacter_eq` and
  `RootPairing.Base.normalFormRight_eq`: the components computed from any factorization `x t_λ y`
  with `λ` dominant and not orthogonal to an inversion of `y⁻¹`. The versions in the namespace
  `RootPairing.Base.IsMinimalInFiniteCoset` assume instead that `t_λ y` has minimal length in
  `W t_λ y`.
* `RootPairing.Base.isMinimalInFiniteCoset_weylGroupToExtendedAffine_mul_cocharacterTranslation_iff`
  and
  `RootPairing.Base.isMinimalInFiniteCoset_cocharacterTranslation_mul_weylGroupToExtendedAffine_iff`
  give the minimality of `w t_x` and of `t_λ y` in terms of inversions. In particular the minimality
  of `t_λ y` implies that `λ` is dominant.
* `RootPairing.Base.IsMinimalInFiniteCoset.of_mul_ofIdx`: if `t_λ y s` is minimal for a simple
  reflection `s` that lengthens `y`, then `t_λ y` is minimal.
* `RootPairing.Base.iwahoriWeylLength_add_ncard_inversions_normalFormRight`: the length formula
  `ℓ(f) + ℓ(y) = ℓ(x) + ℓ(t_λ)`.
* `iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_of_mem_dominantChamber`
  gives `ℓ(x t_λ) = ℓ(x) + ℓ(t_λ)` for dominant `λ`.
* `RootPairing.Base.IsMinimalInFiniteCoset.iwahoriWeylLength_weylGroupToExtendedAffine_mul`:
  `ℓ(x f) = ℓ(x) + ℓ(f)` for `f` of minimal length in `W f`.
* `RootPairing.Base.IsMinimalInFiniteCoset.iwahoriWeylLength_mul_eq_add_of_mem_dominantChamber`: a
  condition for the lengths to add up in `x t_(m + r) y = (x t_m z) (z⁻¹ t_r y)`.
* `RootPairing.Base.normalFormCocharacter_eq_dominantRepresentative`: the cocharacter of the normal
  form is the dominant representative of the translation part.
* `RootPairing.Base.normalFormCocharacter_eq_normalFormCocharacter_iff`: **the dominant
  cocharacters classify the double cosets** `W \ (N ⋊ W) / W`.

## Conventions

The fundamental alcove lies in the dominant chamber and `t_λ` is the translation by `λ`. Some
authors take the base alcove in the antidominant chamber; the two conventions are exchanged by
conjugation with `-1`.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §2.2.
* X. He, S. Nie and Q. Yu, *Affine Deligne–Lusztig varieties with finite Coxeter parts*, Algebra
  Number Theory 18 (2024), §2E.

The predicate `IsMinimalInFiniteCoset` and the shape of the existence and uniqueness statement
follow an earlier formalization in Tau Ceti pull request #19693 by `tauceti-ai-for-science`; the
proofs here are different.
-/

public section

open Module Set TauCeti

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Finite ι] (b : P.Base)

/-! ### The normal form -/

omit [Finite ι] in
variable {b} in
/-- A factorization `w t_z = x t_λ y` with `λ` dominant and not orthogonal to an inversion of `y⁻¹`
is determined by `y`, and the inversions of `y` are the positive roots that are negative on `z`. -/
private theorem factors_eq_of_mul_eq {x y w : P.weylGroup} {lam z : N}
    (hlam : lam ∈ dominantChamber P.flip b.flip) (hy : ∀ i ∈ inversions P b y⁻¹, P.root' i lam ≠ 0)
    (h : P.weylGroupToExtendedAffine x *
        (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y) =
      P.weylGroupToExtendedAffine w * P.cocharacterTranslation (.ofAdd z)) :
    x * y = w ∧ (y : P.Aut).coweightEquiv.symm z = lam ∧
      inversions P b y = {i | b.IsPos i ∧ P.root' i z < 0} := by
  obtain ⟨z, rfl⟩ := (y : P.Aut).coweightEquiv.symm.surjective lam
  rw [← weylGroupToExtendedAffine_mul_cocharacterTranslation, ← mul_assoc, ← map_mul,
    weylGroupToExtendedAffine_mul_cocharacterTranslation_inj] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl, inversions_eq_setOf_isPos_and_root'_neg_iff.mpr
    ⟨hlam, forall_mem_inversions_inv_root'_coweightEquiv_symm_ne_zero_iff.mp hy⟩⟩

/-- **The dominant normal form.** Every element of the Iwahori–Weyl group is uniquely of the form
`x t_λ y` with `x` and `y` in the finite Weyl group and `λ` dominant such that no inversion of `y⁻¹`
is orthogonal to `λ`. The last condition says that `t_λ y` has minimal length in `W t_λ y`
(`RootPairing.Base.existsUnique_dominantNormalForm_isMinimalInFiniteCoset`). -/
theorem existsUnique_dominantNormalForm (f : P.extendedAffineWeylGroup) :
    ∃! z : P.weylGroup × N × P.weylGroup, z.2.1 ∈ dominantChamber P.flip b.flip ∧
      (∀ i ∈ inversions P b z.2.2⁻¹, P.root' i z.2.1 ≠ 0) ∧
      P.weylGroupToExtendedAffine z.1 * (P.cocharacterTranslation (.ofAdd z.2.1) *
        P.weylGroupToExtendedAffine z.2.2) = f := by
  obtain ⟨w, x, rfl⟩ := exists_weylGroupToExtendedAffine_mul_cocharacterTranslation_eq f
  obtain ⟨y, hy, huniq⟩ := existsUnique_inversions_eq_setOf_isPos_and_root'_neg P b x
  obtain ⟨hdom, hne⟩ := inversions_eq_setOf_isPos_and_root'_neg_iff.mp hy
  refine ⟨(w * y⁻¹, (y : P.Aut).coweightEquiv.symm x, y),
    ⟨hdom, forall_mem_inversions_inv_root'_coweightEquiv_symm_ne_zero_iff.mpr hne, ?_⟩, ?_⟩
  · rw [← weylGroupToExtendedAffine_mul_cocharacterTranslation, ← mul_assoc, ← map_mul,
      inv_mul_cancel_right]
  · rintro ⟨x', lam, y'⟩ ⟨hdom', hne', h⟩
    obtain ⟨rfl, hlam, hinv⟩ := factors_eq_of_mul_eq hdom' hne' h
    obtain rfl := huniq y' hinv
    rw [mul_inv_cancel_right, hlam]

/-- The **left factor** `x` of the normal form `f = x t_λ y`. -/
noncomputable def normalFormLeft (f : P.extendedAffineWeylGroup) : P.weylGroup :=
  (b.existsUnique_dominantNormalForm f).choose.1

/-- The **dominant cocharacter** `λ` of the normal form `f = x t_λ y`. -/
noncomputable def normalFormCocharacter (f : P.extendedAffineWeylGroup) : N :=
  (b.existsUnique_dominantNormalForm f).choose.2.1

/-- The **right factor** `y` of the normal form `f = x t_λ y`. -/
noncomputable def normalFormRight (f : P.extendedAffineWeylGroup) : P.weylGroup :=
  (b.existsUnique_dominantNormalForm f).choose.2.2

/-- The cocharacter of the normal form is dominant. -/
theorem normalFormCocharacter_mem_dominantChamber (f : P.extendedAffineWeylGroup) :
    b.normalFormCocharacter f ∈ dominantChamber P.flip b.flip :=
  (b.existsUnique_dominantNormalForm f).choose_spec.1.1

/-- No inversion of `y⁻¹`, for `y` the right factor of the normal form, is orthogonal to the
cocharacter of the normal form. -/
theorem root'_normalFormCocharacter_ne_zero (f : P.extendedAffineWeylGroup) {i : ι}
    (hi : i ∈ inversions P b (b.normalFormRight f)⁻¹) :
    P.root' i (b.normalFormCocharacter f) ≠ 0 :=
  (b.existsUnique_dominantNormalForm f).choose_spec.1.2.1 i hi

/-- The product of the factors of the normal form of `f` is `f`. -/
@[simp]
theorem normalFormLeft_mul_cocharacterTranslation_mul_normalFormRight
    (f : P.extendedAffineWeylGroup) :
    P.weylGroupToExtendedAffine (b.normalFormLeft f) *
      (P.cocharacterTranslation (.ofAdd (b.normalFormCocharacter f)) *
        P.weylGroupToExtendedAffine (b.normalFormRight f)) = f :=
  (b.existsUnique_dominantNormalForm f).choose_spec.1.2.2

section

variable {b} {lam : N} {y : P.weylGroup} (hlam : lam ∈ dominantChamber P.flip b.flip)
  (hy : ∀ i ∈ inversions P b y⁻¹, P.root' i lam ≠ 0) (x : P.weylGroup)

include hlam hy

/-- The components of the normal form are determined by the factorization `x t_λ y`. -/
private theorem normalForm_eq :
    (b.normalFormLeft (P.weylGroupToExtendedAffine x *
        (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)),
      b.normalFormCocharacter (P.weylGroupToExtendedAffine x *
        (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)),
      b.normalFormRight (P.weylGroupToExtendedAffine x *
        (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y))) = (x, lam, y) :=
  (b.existsUnique_dominantNormalForm _).unique
    ⟨b.normalFormCocharacter_mem_dominantChamber _,
      fun _ ↦ b.root'_normalFormCocharacter_ne_zero _,
      b.normalFormLeft_mul_cocharacterTranslation_mul_normalFormRight _⟩ ⟨hlam, hy, rfl⟩

/-- **The left factor from a factorization**: if `λ` is dominant and no inversion of `y⁻¹` is
orthogonal to `λ`, then the left factor of `x t_λ y` is `x`. -/
theorem normalFormLeft_eq :
    b.normalFormLeft (P.weylGroupToExtendedAffine x *
      (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)) = x :=
  congr($(normalForm_eq hlam hy x).1)

/-- **The cocharacter from a factorization**: if `λ` is dominant and no inversion of `y⁻¹` is
orthogonal to `λ`, then the cocharacter of the normal form of `x t_λ y` is `λ`. -/
theorem normalFormCocharacter_eq :
    b.normalFormCocharacter (P.weylGroupToExtendedAffine x *
      (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)) = lam :=
  congr($(normalForm_eq hlam hy x).2.1)

/-- **The right factor from a factorization**: if `λ` is dominant and no inversion of `y⁻¹` is
orthogonal to `λ`, then the right factor of `x t_λ y` is `y`. -/
theorem normalFormRight_eq :
    b.normalFormRight (P.weylGroupToExtendedAffine x *
      (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)) = y :=
  congr($(normalForm_eq hlam hy x).2.2)

end

/-- The product of the left and the right factor of the normal form of `w t_z` is `w`. This is not a
`simp` lemma, because `simp` pulls `w` out of the left factor. -/
theorem normalFormLeft_mul_normalFormRight (w : P.weylGroup) (z : N) :
    b.normalFormLeft (P.weylGroupToExtendedAffine w * P.cocharacterTranslation (.ofAdd z)) *
      b.normalFormRight (P.weylGroupToExtendedAffine w * P.cocharacterTranslation (.ofAdd z)) = w :=
  (factors_eq_of_mul_eq (b.normalFormCocharacter_mem_dominantChamber _)
    (fun _ ↦ b.root'_normalFormCocharacter_ne_zero _)
    (b.normalFormLeft_mul_cocharacterTranslation_mul_normalFormRight _)).1

/-- The left and the right factor of the normal form of a translation are inverse to each other. -/
@[simp]
theorem normalFormLeft_mul_normalFormRight_cocharacterTranslation (z : N) :
    b.normalFormLeft (P.cocharacterTranslation (.ofAdd z)) *
      b.normalFormRight (P.cocharacterTranslation (.ofAdd z)) = 1 := by
  simpa only [map_one, one_mul] using b.normalFormLeft_mul_normalFormRight 1 z

/-- The right and the left factor of the normal form of a translation are inverse to each other. -/
@[simp]
theorem normalFormRight_mul_normalFormLeft_cocharacterTranslation (z : N) :
    b.normalFormRight (P.cocharacterTranslation (.ofAdd z)) *
      b.normalFormLeft (P.cocharacterTranslation (.ofAdd z)) = 1 :=
  mul_eq_one_comm.mp (b.normalFormLeft_mul_normalFormRight_cocharacterTranslation z)

/-- **The inversions of the right factor** of the normal form of `w t_z` are the positive roots that
are negative on `z`. -/
theorem inversions_normalFormRight (w : P.weylGroup) (z : N) :
    inversions P b (b.normalFormRight
        (P.weylGroupToExtendedAffine w * P.cocharacterTranslation (.ofAdd z))) =
      {i | b.IsPos i ∧ P.root' i z < 0} :=
  (factors_eq_of_mul_eq (b.normalFormCocharacter_mem_dominantChamber _)
    (fun _ ↦ b.root'_normalFormCocharacter_ne_zero _)
    (b.normalFormLeft_mul_cocharacterTranslation_mul_normalFormRight _)).2.2

/-- Left multiplication by `w ∈ W` multiplies the left factor by `w` and fixes the other components
of the normal form. -/
private theorem normalForm_weylGroupToExtendedAffine_mul (w : P.weylGroup)
    (f : P.extendedAffineWeylGroup) :
    (b.normalFormLeft (P.weylGroupToExtendedAffine w * f),
      b.normalFormCocharacter (P.weylGroupToExtendedAffine w * f),
      b.normalFormRight (P.weylGroupToExtendedAffine w * f)) =
    (w * b.normalFormLeft f, b.normalFormCocharacter f, b.normalFormRight f) := by
  have h := normalForm_eq (b.normalFormCocharacter_mem_dominantChamber f)
    (fun _ ↦ b.root'_normalFormCocharacter_ne_zero f) (w * b.normalFormLeft f)
  rwa [map_mul, mul_assoc, normalFormLeft_mul_cocharacterTranslation_mul_normalFormRight] at h

/-- Left multiplication by `w ∈ W` multiplies the left factor of the normal form by `w`. -/
@[simp]
theorem normalFormLeft_weylGroupToExtendedAffine_mul (w : P.weylGroup)
    (f : P.extendedAffineWeylGroup) :
    b.normalFormLeft (P.weylGroupToExtendedAffine w * f) = w * b.normalFormLeft f :=
  congr($(b.normalForm_weylGroupToExtendedAffine_mul w f).1)

/-- Left multiplication by `W` fixes the cocharacter of the normal form. -/
@[simp]
theorem normalFormCocharacter_weylGroupToExtendedAffine_mul (w : P.weylGroup)
    (f : P.extendedAffineWeylGroup) :
    b.normalFormCocharacter (P.weylGroupToExtendedAffine w * f) = b.normalFormCocharacter f :=
  congr($(b.normalForm_weylGroupToExtendedAffine_mul w f).2.1)

/-- Left multiplication by `W` fixes the right factor of the normal form. -/
@[simp]
theorem normalFormRight_weylGroupToExtendedAffine_mul (w : P.weylGroup)
    (f : P.extendedAffineWeylGroup) :
    b.normalFormRight (P.weylGroupToExtendedAffine w * f) = b.normalFormRight f :=
  congr($(b.normalForm_weylGroupToExtendedAffine_mul w f).2.2)

/-! ### Dominant translations -/

section Dominant

variable {b} {lam : N} (hlam : lam ∈ dominantChamber P.flip b.flip)

include hlam

/-- For dominant `λ` the left factor of `t_λ` is trivial. -/
@[simp]
theorem normalFormLeft_cocharacterTranslation :
    b.normalFormLeft (P.cocharacterTranslation (.ofAdd lam)) = 1 := by
  simpa using normalFormLeft_eq hlam (y := 1) (by simp) 1

/-- For dominant `λ` the cocharacter of the normal form of `t_λ` is `λ`. -/
@[simp]
theorem normalFormCocharacter_cocharacterTranslation :
    b.normalFormCocharacter (P.cocharacterTranslation (.ofAdd lam)) = lam := by
  simpa using normalFormCocharacter_eq hlam (y := 1) (by simp) 1

/-- For dominant `λ` the right factor of `t_λ` is trivial. -/
@[simp]
theorem normalFormRight_cocharacterTranslation :
    b.normalFormRight (P.cocharacterTranslation (.ofAdd lam)) = 1 := by
  simpa using normalFormRight_eq hlam (y := 1) (by simp) 1

end Dominant

/-- The left factor of `w ∈ W` is `w`. -/
@[simp]
theorem normalFormLeft_weylGroupToExtendedAffine (w : P.weylGroup) :
    b.normalFormLeft (P.weylGroupToExtendedAffine w) = w := by
  simpa using normalFormLeft_eq (b := b) (zero_mem_dominantChamber _ _) (y := 1) (by simp) w

/-- The cocharacter of `w ∈ W` is `0`. -/
@[simp]
theorem normalFormCocharacter_weylGroupToExtendedAffine (w : P.weylGroup) :
    b.normalFormCocharacter (P.weylGroupToExtendedAffine w) = 0 := by
  simpa using normalFormCocharacter_eq (b := b) (zero_mem_dominantChamber _ _) (y := 1) (by simp) w

/-- The right factor of `w ∈ W` is trivial. -/
@[simp]
theorem normalFormRight_weylGroupToExtendedAffine (w : P.weylGroup) :
    b.normalFormRight (P.weylGroupToExtendedAffine w) = 1 := by
  simpa using normalFormRight_eq (b := b) (zero_mem_dominantChamber _ _) (y := 1) (by simp) w

/-! ### Double cosets -/

/-- **The cocharacter of the normal form is the dominant element of the orbit** of the translation
part `f 0`. The dominant representative for `P.flip` is defined under `[P.flip.IsReduced]`, which
follows from the base `b.flip` by `RootPairing.Base.isReduced` but is not found by instance
search. -/
theorem normalFormCocharacter_eq_dominantRepresentative [P.flip.IsReduced]
    (f : P.extendedAffineWeylGroup) :
    b.normalFormCocharacter f = P.flip.dominantRepresentative b.flip (f.val 0) := by
  -- The left factor carries the cocharacter of the normal form to `f 0`.
  have h : P.weylGroupFlipEquiv (b.normalFormLeft f) • b.normalFormCocharacter f = f.val 0 := by
    simpa [-normalFormLeft_mul_cocharacterTranslation_mul_normalFormRight] using
      congr(($(b.normalFormLeft_mul_cocharacterTranslation_mul_normalFormRight f)).val 0)
  rw [← h, dominantRepresentative_weylGroup_smul, eq_comm, dominantRepresentative_eq_self_iff]
  exact b.normalFormCocharacter_mem_dominantChamber f

/-- Right multiplication by `W` fixes the cocharacter of the normal form. -/
@[simp]
theorem normalFormCocharacter_mul_weylGroupToExtendedAffine (f : P.extendedAffineWeylGroup)
    (w : P.weylGroup) :
    b.normalFormCocharacter (f * P.weylGroupToExtendedAffine w) = b.normalFormCocharacter f := by
  have := b.flip.isReduced
  simp [normalFormCocharacter_eq_dominantRepresentative]

/-- **The dominant cocharacters classify the double cosets of the finite Weyl group**: two elements
have the same dominant cocharacter exactly when they lie in the same double coset. -/
theorem normalFormCocharacter_eq_normalFormCocharacter_iff {f g : P.extendedAffineWeylGroup} :
    b.normalFormCocharacter f = b.normalFormCocharacter g ↔ ∃ v w : P.weylGroup,
      P.weylGroupToExtendedAffine v * f * P.weylGroupToExtendedAffine w = g := by
  have := b.flip.isReduced
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [eq_comm, normalFormCocharacter_eq_dominantRepresentative,
      normalFormCocharacter_eq_dominantRepresentative, dominantRepresentative_eq_iff] at h
    obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp h
    obtain ⟨v, rfl⟩ := P.weylGroupFlipEquiv.surjective u
    -- `v f` and `g` have the same value at `0`, so they differ by an element of `W`.
    obtain ⟨w, hw⟩ := mem_range_weylGroupToExtendedAffine_iff
      (f := (P.weylGroupToExtendedAffine v * f)⁻¹ * g) |>.mpr (by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, AffineEquiv.coe_mul, Function.comp_apply,
          AffineEquiv.inv_def, AffineEquiv.symm_apply_eq]
        simpa using hu.symm)
    exact ⟨v, w, by rw [hw, mul_inv_cancel_left]⟩
  · rintro ⟨v, w, rfl⟩
    simp

/-! ### Elements of minimal length in `W f`

From here on the length on the Iwahori–Weyl group is used. It is a sum over the irreducible
components, and it needs the instances on them. -/

variable [Free ℤ N] [Module.Finite ℤ N] [P.IsReduced] [DecidableEq ι]
  [Fintype P.rationalRootSystem.Component] [DecidableEq P.rationalRootSystem.Component]

/-- `f` has **minimal length in the coset `W f`** of the finite Weyl group. -/
def IsMinimalInFiniteCoset (f : P.extendedAffineWeylGroup) : Prop :=
  ∀ w : P.weylGroup,
    b.iwahoriWeylLength f ≤ b.iwahoriWeylLength (P.weylGroupToExtendedAffine w * f)

/-- The defining inequalities of `IsMinimalInFiniteCoset`. -/
theorem isMinimalInFiniteCoset_iff {f : P.extendedAffineWeylGroup} :
    b.IsMinimalInFiniteCoset f ↔ ∀ w : P.weylGroup,
      b.iwahoriWeylLength f ≤ b.iwahoriWeylLength (P.weylGroupToExtendedAffine w * f) :=
  Iff.rfl

/-- **Minimality in terms of inversions**: `w t_x` has minimal length in `W t_x` exactly when the
inversions of `w` are the positive roots that are negative on `x`. -/
theorem isMinimalInFiniteCoset_weylGroupToExtendedAffine_mul_cocharacterTranslation_iff
    {w : P.weylGroup} {x : N} :
    b.IsMinimalInFiniteCoset
        (P.weylGroupToExtendedAffine w * P.cocharacterTranslation (.ofAdd x)) ↔
      inversions P b w = {i | b.IsPos i ∧ P.root' i x < 0} := by
  obtain ⟨v, hv, -⟩ := existsUnique_inversions_eq_setOf_isPos_and_root'_neg P b x
  -- `ℓ(u t_x) + ℓ(v) = ℓ(u v⁻¹) + ℓ(t_x)`, so the length of `u t_x` is minimal only for `u = v`.
  have hlen (u : P.weylGroup) :=
    b.iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_add_ncard_inversions
      hv u
  have hmin := hlen v
  rw [mul_inv_cancel, inversions_one, ncard_empty] at hmin
  refine ⟨fun h ↦ ?_, fun h u ↦ ?_⟩
  · have hle := h (v * w⁻¹)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel_right] at hle
    have hw := hlen w
    have : w * v⁻¹ = 1 := by
      by_contra hne
      have := ncard_inversions_pos_of_ne_one (b := b) hne
      omega
    rwa [mul_inv_eq_one.mp this]
  · obtain rfl : w = v :=
      (existsUnique_inversions_eq_setOf_isPos_and_root'_neg P b x).unique h hv
    have := hlen (u * w)
    rw [← mul_assoc, ← map_mul]
    omega

/-- **Minimality of `t_λ y`**: it has minimal length in `W t_λ y` exactly when `λ` is dominant and
no inversion of `y⁻¹` is orthogonal to `λ`. The second condition says that `y` has minimal length in
its coset `W_λ y` of the stabilizer of `λ`; the analogue for weights and the cosets `w W_λ` is
`TauCeti.isMinimalCosetRep_iff_forall_mem_inversions_inv_coroot'_smul_ne_zero`. -/
theorem isMinimalInFiniteCoset_cocharacterTranslation_mul_weylGroupToExtendedAffine_iff
    {lam : N} {y : P.weylGroup} :
    b.IsMinimalInFiniteCoset
        (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y) ↔
      lam ∈ dominantChamber P.flip b.flip ∧ ∀ i ∈ inversions P b y⁻¹, P.root' i lam ≠ 0 := by
  obtain ⟨x, rfl⟩ := (y : P.Aut).coweightEquiv.symm.surjective lam
  rw [← weylGroupToExtendedAffine_mul_cocharacterTranslation,
    isMinimalInFiniteCoset_weylGroupToExtendedAffine_mul_cocharacterTranslation_iff,
    inversions_eq_setOf_isPos_and_root'_neg_iff,
    forall_mem_inversions_inv_root'_coweightEquiv_symm_ne_zero_iff]

variable {b} in
/-- **Shortening the right factor**: if `t_λ y s` has minimal length in `W t_λ y s` for a simple
reflection `s` with `ℓ(y s) > ℓ(y)`, then `t_λ y` has minimal length in `W t_λ y`. The condition on
the lengths says that the simple root of `s` is not an inversion of `y`. -/
theorem IsMinimalInFiniteCoset.of_mul_ofIdx {lam : N} {y : P.weylGroup} {i : ι}
    (hi : i ∈ b.support) (hiy : i ∉ inversions P b y)
    (h : b.IsMinimalInFiniteCoset (P.cocharacterTranslation (.ofAdd lam) *
      P.weylGroupToExtendedAffine (y * weylGroup.ofIdx P i))) :
    b.IsMinimalInFiniteCoset
      (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y) := by
  let cs := weylCoxeterSystem P b
  rw [isMinimalInFiniteCoset_cocharacterTranslation_mul_weylGroupToExtendedAffine_iff] at h ⊢
  obtain ⟨hlam, h⟩ := h
  refine ⟨hlam, ?_⟩
  rw [← isMinimalCosetRep_iff_forall_mem_inversions_root'_ne_zero hlam] at h ⊢
  -- The simple reflection is a left descent of `(y s)⁻¹ = s y⁻¹`.
  have hsy : cs.simple ⟨i, hi⟩ * (y * weylGroup.ofIdx P i)⁻¹ = y⁻¹ := by
    rw [weylCoxeterSystem_simple, mul_inv_rev, mul_inv_cancel_left]
  have hs : cs.IsLeftDescent (y * weylGroup.ofIdx P i)⁻¹ ⟨i, hi⟩ := by
    rw [CoxeterSystem.IsLeftDescent, hsy, length_weylCoxeterSystem_eq, length_weylCoxeterSystem_eq,
      ncard_inversions_inv, ncard_inversions_inv, ncard_inversions_mul_ofIdx_of_notMem P y b hi hiy]
    exact Nat.lt_succ_self _
  exact hsy ▸ h.simple_mul_of_isLeftDescent cs hs

/-- The translation by a dominant cocharacter has minimal length in its coset. -/
theorem isMinimalInFiniteCoset_cocharacterTranslation {lam : N}
    (hlam : lam ∈ dominantChamber P.flip b.flip) :
    b.IsMinimalInFiniteCoset (P.cocharacterTranslation (.ofAdd lam)) := by
  simpa using
    (b.isMinimalInFiniteCoset_cocharacterTranslation_mul_weylGroupToExtendedAffine_iff (y := 1)).mpr
      ⟨hlam, by simp⟩

/-- **The dominant normal form in terms of minimal length.** Every element of the Iwahori–Weyl group
is uniquely of the form `x t_λ y` with `x` and `y` in the finite Weyl group and `λ` dominant such
that `t_λ y` has minimal length in `W t_λ y`. -/
theorem existsUnique_dominantNormalForm_isMinimalInFiniteCoset (f : P.extendedAffineWeylGroup) :
    ∃! z : P.weylGroup × N × P.weylGroup, z.2.1 ∈ dominantChamber P.flip b.flip ∧
      b.IsMinimalInFiniteCoset (P.cocharacterTranslation (.ofAdd z.2.1) *
        P.weylGroupToExtendedAffine z.2.2) ∧
      P.weylGroupToExtendedAffine z.1 * (P.cocharacterTranslation (.ofAdd z.2.1) *
        P.weylGroupToExtendedAffine z.2.2) = f := by
  simpa only [isMinimalInFiniteCoset_cocharacterTranslation_mul_weylGroupToExtendedAffine_iff,
    and_assoc, and_self_left] using b.existsUnique_dominantNormalForm f

/-- The factor `t_λ y` of the normal form has minimal length in its coset. -/
theorem isMinimalInFiniteCoset_cocharacterTranslation_mul_normalFormRight
    (f : P.extendedAffineWeylGroup) :
    b.IsMinimalInFiniteCoset (P.cocharacterTranslation (.ofAdd (b.normalFormCocharacter f)) *
      P.weylGroupToExtendedAffine (b.normalFormRight f)) :=
  b.isMinimalInFiniteCoset_cocharacterTranslation_mul_weylGroupToExtendedAffine_iff.mpr
    ⟨b.normalFormCocharacter_mem_dominantChamber f,
      fun _ ↦ b.root'_normalFormCocharacter_ne_zero f⟩

section

variable {b} {lam : N} {y : P.weylGroup}
  (h : b.IsMinimalInFiniteCoset
    (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)) (x : P.weylGroup)

include h

/-- **The left factor from a factorization**: if `t_λ y` has minimal length in `W t_λ y`, then the
left factor of `x t_λ y` is `x`. -/
theorem IsMinimalInFiniteCoset.normalFormLeft_eq :
    b.normalFormLeft (P.weylGroupToExtendedAffine x *
      (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)) = x :=
  have h := b.isMinimalInFiniteCoset_cocharacterTranslation_mul_weylGroupToExtendedAffine_iff.mp h
  Base.normalFormLeft_eq h.1 h.2 x

/-- **The cocharacter from a factorization**: if `t_λ y` has minimal length in `W t_λ y`, then the
cocharacter of the normal form of `x t_λ y` is `λ`. -/
theorem IsMinimalInFiniteCoset.normalFormCocharacter_eq :
    b.normalFormCocharacter (P.weylGroupToExtendedAffine x *
      (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)) = lam :=
  have h := b.isMinimalInFiniteCoset_cocharacterTranslation_mul_weylGroupToExtendedAffine_iff.mp h
  Base.normalFormCocharacter_eq h.1 h.2 x

/-- **The right factor from a factorization**: if `t_λ y` has minimal length in `W t_λ y`, then the
right factor of `x t_λ y` is `y`. -/
theorem IsMinimalInFiniteCoset.normalFormRight_eq :
    b.normalFormRight (P.weylGroupToExtendedAffine x *
      (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)) = y :=
  have h := b.isMinimalInFiniteCoset_cocharacterTranslation_mul_weylGroupToExtendedAffine_iff.mp h
  Base.normalFormRight_eq h.1 h.2 x

end

/-- The left factor of the normal form is trivial exactly for the elements of minimal length in
their coset. -/
@[simp]
theorem normalFormLeft_eq_one_iff {f : P.extendedAffineWeylGroup} :
    b.normalFormLeft f = 1 ↔ b.IsMinimalInFiniteCoset f := by
  have hmul := b.normalFormLeft_mul_cocharacterTranslation_mul_normalFormRight f
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, map_one, one_mul] at hmul
    exact hmul ▸ b.isMinimalInFiniteCoset_cocharacterTranslation_mul_normalFormRight f
  · obtain ⟨w, x, rfl⟩ := exists_weylGroupToExtendedAffine_mul_cocharacterTranslation_eq f
    rw [weylGroupToExtendedAffine_mul_cocharacterTranslation] at h ⊢
    simpa using h.normalFormLeft_eq 1

/-! ### Lengths -/

variable {b} in
/-- **The length formula for a normal form**: if `t_λ y` has minimal length in its coset, then
`ℓ(x t_λ y) + ℓ(y) = ℓ(x) + ℓ(t_λ)`. -/
theorem IsMinimalInFiniteCoset.iwahoriWeylLength_mul_add_ncard_inversions
    {lam : N} {y : P.weylGroup}
    (h : b.IsMinimalInFiniteCoset
      (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)) (x : P.weylGroup) :
    b.iwahoriWeylLength (P.weylGroupToExtendedAffine x *
        (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)) +
      (inversions P b y).ncard =
    (inversions P b x).ncard + b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd lam)) := by
  obtain ⟨x₀, rfl⟩ := (y : P.Aut).coweightEquiv.symm.surjective lam
  rw [← weylGroupToExtendedAffine_mul_cocharacterTranslation] at h ⊢
  have hlen :=
    b.iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_add_ncard_inversions
      (b.isMinimalInFiniteCoset_weylGroupToExtendedAffine_mul_cocharacterTranslation_iff.mp h)
      (x * y)
  rwa [map_mul, mul_assoc, mul_inv_cancel_right,
    ← iwahoriWeylLength_cocharacterTranslation_coweightEquiv_symm b y x₀] at hlen

/-- **The length formula for the normal form** `f = x t_λ y`: `ℓ(f) + ℓ(y) = ℓ(x) + ℓ(t_λ)`. -/
theorem iwahoriWeylLength_add_ncard_inversions_normalFormRight (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength f + (inversions P b (b.normalFormRight f)).ncard =
      (inversions P b (b.normalFormLeft f)).ncard +
        b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd (b.normalFormCocharacter f))) := by
  simpa using
    (b.isMinimalInFiniteCoset_cocharacterTranslation_mul_normalFormRight
      f).iwahoriWeylLength_mul_add_ncard_inversions (b.normalFormLeft f)

/-- **Lengths add up for a dominant translation**: `ℓ(x t_λ) = ℓ(x) + ℓ(t_λ)`. -/
theorem
    iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_of_mem_dominantChamber
    {lam : N} (hlam : lam ∈ dominantChamber P.flip b.flip) (x : P.weylGroup) :
    b.iwahoriWeylLength (P.weylGroupToExtendedAffine x * P.cocharacterTranslation (.ofAdd lam)) =
      (inversions P b x).ncard +
        b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd lam)) := by
  have h := b.isMinimalInFiniteCoset_cocharacterTranslation hlam
  rw [← mul_one (P.cocharacterTranslation _), ← map_one P.weylGroupToExtendedAffine] at h
  simpa only [map_one, mul_one, inversions_one, ncard_empty, add_zero] using
    h.iwahoriWeylLength_mul_add_ncard_inversions x

variable {b} in
/-- **Lengths add up in `x f`** for an element `x` of the finite Weyl group, if `f` has minimal
length in its coset: `ℓ(x f) = ℓ(x) + ℓ(f)`. -/
theorem IsMinimalInFiniteCoset.iwahoriWeylLength_weylGroupToExtendedAffine_mul
    {f : P.extendedAffineWeylGroup} (h : b.IsMinimalInFiniteCoset f) (x : P.weylGroup) :
    b.iwahoriWeylLength (P.weylGroupToExtendedAffine x * f) =
      (inversions P b x).ncard + b.iwahoriWeylLength f := by
  obtain ⟨y, z, rfl⟩ := exists_weylGroupToExtendedAffine_mul_cocharacterTranslation_eq f
  rw [weylGroupToExtendedAffine_mul_cocharacterTranslation] at h ⊢
  have hx := h.iwahoriWeylLength_mul_add_ncard_inversions x
  have h1 := h.iwahoriWeylLength_mul_add_ncard_inversions 1
  rw [map_one, one_mul, inversions_one, ncard_empty] at h1
  omega

variable {b} in
/-- **Splitting a dominant translation between two factors of additive length.** Let `m` be
dominant, let `x` make every positive root orthogonal to `m` negative, and let `t_r y` have minimal
length in its coset. Then for every `z` in the finite Weyl group the lengths add up in the
factorization `x t_(m + r) y = (x t_m z) (z⁻¹ t_r y)`. For irreducible root systems over an ordered
field and the length on the extended affine Weyl group this is
`RootPairing.Base.extendedAffineLength_mul_of_eq_mul`. -/
theorem IsMinimalInFiniteCoset.iwahoriWeylLength_mul_eq_add_of_mem_dominantChamber {r : N}
    {y : P.weylGroup} (h : b.IsMinimalInFiniteCoset
      (P.cocharacterTranslation (.ofAdd r) * P.weylGroupToExtendedAffine y))
    {m : N} {x : P.weylGroup} (hm : m ∈ dominantChamber P.flip b.flip)
    (hx : ∀ i, b.IsPos i → P.root' i m = 0 → ¬ b.IsPos (P.weylGroupToPerm x i))
    (z : P.weylGroup) :
    b.iwahoriWeylLength (P.weylGroupToExtendedAffine x * P.cocharacterTranslation (.ofAdd m) *
        P.weylGroupToExtendedAffine z * (P.weylGroupToExtendedAffine z⁻¹ *
          (P.cocharacterTranslation (.ofAdd r) * P.weylGroupToExtendedAffine y))) =
      b.iwahoriWeylLength (P.weylGroupToExtendedAffine x *
          P.cocharacterTranslation (.ofAdd m) * P.weylGroupToExtendedAffine z) +
        b.iwahoriWeylLength (P.weylGroupToExtendedAffine z⁻¹ *
          (P.cocharacterTranslation (.ofAdd r) * P.weylGroupToExtendedAffine y)) := by
  classical
  obtain ⟨hr, hy⟩ :=
    b.isMinimalInFiniteCoset_cocharacterTranslation_mul_weylGroupToExtendedAffine_iff.1 h
  have := b.flip.isReduced
  have := b.flip.flip.isReduced
  let := P.indexNeg
  have hW (w : P.weylGroup) (j) : b.alcoveShift (P.weylGroupToExtendedAffine w) j =
      (if b.IsPos (P.weylGroupToPerm w⁻¹ j) then 0 else -1) - if b.IsPos j then 0 else -1 := by
    simp [alcoveShift_def]
  have hdom {v : N} (hv : v ∈ dominantChamber P.flip b.flip) {i} (hi : b.IsPos i) :
      0 ≤ P.root' i v := by
    simpa only [flip_coroot'] using coroot'_nonneg_of_mem_posRoots P.flip b.flip hv (i := i)
      (by simpa [mem_posRoots, isPos_flip_iff] using hi)
  rw [iwahoriWeylLength_mul_eq_add_iff]
  intro j
  simp only [mul_inv_rev, ← map_inv, alcoveShift_mul, hW, alcoveShift_cocharacterTranslation]
  simp only [inv_inv, extendedAffineWeylGroupToWeylGroup_weylGroupToExtendedAffine, toAdd_inv,
    toAdd_ofAdd, map_neg, extendedAffineWeylGroupToWeylGroup_cocharacterTranslation, map_one,
    ← Equiv.Perm.inv_def, ← map_inv, inv_one, Equiv.Perm.one_apply]
  generalize P.weylGroupToPerm z j = k
  by_cases hk : b.IsPos k
  · have := hdom hr hk
    have hyk : ¬ b.IsPos (P.weylGroupToPerm y⁻¹ k) → P.root' k r ≠ 0 := fun h ↦
      hy k ((mem_inversions P b _ k).2 ⟨hk, h⟩)
    refine .inr ?_
    split_ifs <;> grind
  · have hk' := (IsPos.neg_iff_not b k).2 hk
    have := hdom hm hk'
    have hxk := hx _ hk'
    rw [P.weylGroupToPerm_neg, IsPos.neg_iff_not, not_not] at hxk
    rw [P.indexNeg_neg, P.root'_reflectionPerm_self, LinearMap.neg_apply] at this hxk
    refine .inl ?_
    split_ifs <;> grind

end RootPairing.Base
