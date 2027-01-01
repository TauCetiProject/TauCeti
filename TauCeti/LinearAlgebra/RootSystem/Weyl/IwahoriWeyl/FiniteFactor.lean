/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.GroupTheory.TwistedReduction
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NormalForm
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign

/-!
# The finite factor of an element of the Iwahori–Weyl group

Let `b` be a base of a finite root datum `P` with Weyl group `W`, and let `σ` be an
automorphism of `P` that preserves `b`. It acts on `W` and on the Iwahori–Weyl group `N ⋊ W` by
conjugation. Let `f = x t_λ y` be the dominant normal form of `f ∈ N ⋊ W`
(`RootPairing.Base.existsUnique_dominantNormalForm`). The *finite factor* of `f` is

`η_σ(f) = σ⁻¹(y) x ∈ W`

(`RootPairing.Base.finiteFactor`). It appears in the virtual dimension of the affine
Deligne–Lusztig varieties of `f`, and it is the finite part of a `σ`-conjugate of `f`: the
`σ`-conjugate of `f` by `σ⁻¹(y)⁻¹` is `η_σ(f) t_λ`
(`RootPairing.Base.conjWeylGroup_normalFormRight_mul_mul_inv`).

This `σ`-conjugation does not decrease the length, and it preserves the length exactly when
`ℓ(η_σ(f)) + ℓ(y) = ℓ(x)`
(`RootPairing.Base.iwahoriWeylLength_finiteFactor_mul_eq_iff`). This holds for `f = x t_λ`, where
the finite factor is `x`, and whenever `x` is the longest element of `W`. If it holds, then the
`σ`-conjugation is a composite of `σ`-conjugations by simple reflections of `W`, each of which
preserves the length (`RootPairing.Base.twistedReduces_finiteFactor_mul_iff`).

## Main definitions

* `RootPairing.Base.finiteFactor`: the finite factor `η_σ(f)`.

## Main results

* `RootPairing.Base.finiteFactor_eq` and `RootPairing.Base.IsMinimalInFiniteCoset.finiteFactor_eq`:
  the finite factor computed from any factorization `x t_λ y` with `λ` dominant and not orthogonal
  to an inversion of `y⁻¹`, or with `t_λ y` of minimal length in `W t_λ y`.
* `RootPairing.Base.conjWeylGroup_normalFormRight_mul_mul_inv`: `f` is `σ`-conjugate
  under `W` to `η_σ(f) t_λ`.
* `RootPairing.Base.natCast_ncard_inversions_finiteFactor`: the length of `η_σ(f)` has the parity of
  the length of the finite part of `f`.
* `RootPairing.Base.iwahoriWeylLength_le_iwahoriWeylLength_finiteFactor_mul` and
  `RootPairing.Base.iwahoriWeylLength_finiteFactor_mul_eq_iff`: the comparison of the lengths.
* `RootPairing.Base.twistedReduces_finiteFactor_mul_iff`: `f` reduces to `η_σ(f) t_λ` by simple
  reflections of `W` exactly when `ℓ(η_σ(f)) + ℓ(y) = ℓ(x)`.
* `RootPairing.Base.iwahoriWeylLength_finiteFactor_mul_of_normalFormLeft_eq_longestElement`:
  **the `σ`-conjugation of `w₀ t_λ y` to `σ⁻¹(y) w₀ t_λ` preserves the length**, `w₀` being the
  longest element.
* `iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_eq_finiteFactor_add`
  and `RootPairing.Base.iwahoriWeylLength_longestElement_mul_eq_finiteFactor_add`:
  **`ℓ(f) = ℓ(η_σ(f)) + ℓ(t_λ)`** for `f = x t_λ` and for `f = w₀ t_λ y`, where `λ` is dominant and
  no inversion of `y⁻¹` is orthogonal to `λ`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §10.1.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §2.2.
-/

public section

open Module Set TauCeti

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Finite ι] (b : P.Base) (σ : b.basedAut)

/-- **The finite factor** `η_σ(f) = σ⁻¹(y) x` of an element `f` of the Iwahori–Weyl group with
dominant normal form `x t_λ y`. -/
noncomputable def finiteFactor (f : P.extendedAffineWeylGroup) : P.weylGroup :=
  b.conjWeylGroup σ⁻¹ (b.normalFormRight f) * b.normalFormLeft f

/-- The finite factor in terms of the components of the normal form. -/
theorem finiteFactor_def (f : P.extendedAffineWeylGroup) :
    b.finiteFactor σ f = b.conjWeylGroup σ⁻¹ (b.normalFormRight f) * b.normalFormLeft f :=
  (rfl)

/-- For the trivial automorphism the finite factor of `x t_λ y` is `y x`. In particular it is
trivial for every translation, dominant or not, by
`RootPairing.Base.normalFormRight_mul_normalFormLeft_cocharacterTranslation`. -/
@[simp]
theorem finiteFactor_one (f : P.extendedAffineWeylGroup) :
    b.finiteFactor 1 f = b.normalFormRight f * b.normalFormLeft f := by
  simp [finiteFactor_def]

/-- Left multiplication by `w ∈ W`: `η_σ(w f) = σ⁻¹(y) w x` for `f` with normal form `x t_λ y`. In
particular `η_σ(w t_λ) = w` for dominant `λ`. -/
@[simp]
theorem finiteFactor_weylGroupToExtendedAffine_mul (w : P.weylGroup)
    (f : P.extendedAffineWeylGroup) :
    b.finiteFactor σ (P.weylGroupToExtendedAffine w * f) =
      b.conjWeylGroup σ⁻¹ (b.normalFormRight f) * (w * b.normalFormLeft f) := by
  simp [finiteFactor_def]

variable {b} in
/-- **The finite factor from a factorization**: if `λ` is dominant and no inversion of `y⁻¹` is
orthogonal to `λ`, then `η_σ(x t_λ y) = σ⁻¹(y) x`. -/
theorem finiteFactor_eq {lam : N} {y : P.weylGroup} (hlam : lam ∈ dominantChamber P.flip b.flip)
    (hy : ∀ i ∈ inversions P b y⁻¹, P.root' i lam ≠ 0) (x : P.weylGroup) :
    b.finiteFactor σ (P.weylGroupToExtendedAffine x *
      (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)) =
        b.conjWeylGroup σ⁻¹ y * x := by
  rw [finiteFactor_def, normalFormLeft_eq hlam hy, normalFormRight_eq hlam hy]

/-- For dominant `λ` the finite factor of `t_λ` is trivial. -/
@[simp]
theorem finiteFactor_cocharacterTranslation {lam : N}
    (hlam : lam ∈ dominantChamber P.flip b.flip) :
    b.finiteFactor σ (P.cocharacterTranslation (.ofAdd lam)) = 1 := by
  simp [finiteFactor_def, hlam]

/-- The finite factor of an element of `W` is the element itself. -/
@[simp]
theorem finiteFactor_weylGroupToExtendedAffine (w : P.weylGroup) :
    b.finiteFactor σ (P.weylGroupToExtendedAffine w) = w := by
  simp [finiteFactor_def]

/-- **`f` is `σ`-conjugate under `W` to `η_σ(f) t_λ`**, where `f = x t_λ y` is its normal form:
`σ⁻¹(y) f y⁻¹ = η_σ(f) t_λ`. The left side is `u⁻¹ f σ(u)` for `u = σ⁻¹(y)⁻¹`, and the action of `σ`
on `W` is the restriction of its conjugation action on `N ⋊ W`
(`RootPairing.weylGroupToExtendedAffine_conjWeylGroup`). -/
theorem conjWeylGroup_normalFormRight_mul_mul_inv (f : P.extendedAffineWeylGroup) :
    P.weylGroupToExtendedAffine (b.conjWeylGroup σ⁻¹ (b.normalFormRight f)) * f *
        (P.weylGroupToExtendedAffine (b.normalFormRight f))⁻¹ =
      P.weylGroupToExtendedAffine (b.finiteFactor σ f) *
        P.cocharacterTranslation (.ofAdd (b.normalFormCocharacter f)) := by
  rw [mul_inv_eq_iff_eq_mul, finiteFactor_def, map_mul, mul_assoc, mul_assoc,
    normalFormLeft_mul_cocharacterTranslation_mul_normalFormRight]

/-- **The finite factor has the parity of the finite part**: the lengths of
`η_σ(x t_λ y) = σ⁻¹(y) x` and of `x y` are congruent modulo `2`, since `σ` preserves lengths. -/
theorem natCast_ncard_inversions_finiteFactor (f : P.extendedAffineWeylGroup) :
    ((inversions P b (b.finiteFactor σ f)).ncard : ZMod 2) =
      (inversions P b (P.extendedAffineWeylGroupToWeylGroup f)).ncard := by
  have := b.isReduced
  have hf : b.normalFormLeft f * b.normalFormRight f = P.extendedAffineWeylGroupToWeylGroup f := by
    obtain ⟨w, z, rfl⟩ := exists_weylGroupToExtendedAffine_mul_cocharacterTranslation_eq f
    rw [b.normalFormLeft_mul_normalFormRight]
    simp
  have hmul (u v : P.weylGroup) : ((inversions P b (u * v)).ncard : ZMod 2) =
      (inversions P b u).ncard + (inversions P b v).ncard := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ 2).mpr (ncard_inversions_mul_modEq P b u v)
  rw [← hf, finiteFactor_def, hmul, hmul, ncard_inversions_conjWeylGroup, add_comm]

/-! ### Lengths -/

/-- The length of `η_σ(f)` is at most the sum of the lengths of the two finite factors of the
normal form. -/
theorem ncard_inversions_finiteFactor_le (f : P.extendedAffineWeylGroup) :
    (inversions P b (b.finiteFactor σ f)).ncard ≤
      (inversions P b (b.normalFormLeft f)).ncard +
        (inversions P b (b.normalFormRight f)).ncard := by
  have := b.isReduced
  have h := ncard_inversions_mul_le P b (b.conjWeylGroup σ⁻¹ (b.normalFormRight f))
    (b.normalFormLeft f)
  rw [ncard_inversions_conjWeylGroup] at h
  rw [finiteFactor_def]
  omega

/-- The length of the left factor `x` of the normal form is at most `ℓ(η_σ(f)) + ℓ(y)`. -/
theorem ncard_inversions_normalFormLeft_le (f : P.extendedAffineWeylGroup) :
    (inversions P b (b.normalFormLeft f)).ncard ≤
      (inversions P b (b.finiteFactor σ f)).ncard +
        (inversions P b (b.normalFormRight f)).ncard := by
  have := b.isReduced
  have h := ncard_inversions_mul_le P b (b.conjWeylGroup σ⁻¹ (b.normalFormRight f))⁻¹
    (b.finiteFactor σ f)
  rw [finiteFactor_def, inv_mul_cancel_left, ncard_inversions_inv,
    ncard_inversions_conjWeylGroup] at h
  rw [finiteFactor_def]
  omega

-- The length on the Iwahori–Weyl group needs the instances on the irreducible components.
variable [Free ℤ N] [Module.Finite ℤ N] [P.IsReduced] [DecidableEq ι]
  [Fintype P.rationalRootSystem.Component] [DecidableEq P.rationalRootSystem.Component]

variable {b} in
/-- **The finite factor from a factorization**: if `t_λ y` has minimal length in `W t_λ y`, then
`η_σ(x t_λ y) = σ⁻¹(y) x`. -/
theorem IsMinimalInFiniteCoset.finiteFactor_eq {lam : N} {y : P.weylGroup}
    (h : b.IsMinimalInFiniteCoset
      (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)) (x : P.weylGroup) :
    b.finiteFactor σ (P.weylGroupToExtendedAffine x *
      (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)) =
        b.conjWeylGroup σ⁻¹ y * x := by
  rw [finiteFactor_def, h.normalFormLeft_eq, h.normalFormRight_eq]

/-- **The length of `η_σ(f) t_λ`** is `ℓ(η_σ(f)) + ℓ(t_λ)`. -/
theorem iwahoriWeylLength_finiteFactor_mul (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength (P.weylGroupToExtendedAffine (b.finiteFactor σ f) *
        P.cocharacterTranslation (.ofAdd (b.normalFormCocharacter f))) =
      (inversions P b (b.finiteFactor σ f)).ncard +
        b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd (b.normalFormCocharacter f))) :=
  b.iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_of_mem_dominantChamber
    (b.normalFormCocharacter_mem_dominantChamber f) _

/-- **The `σ`-conjugate `η_σ(f) t_λ` of `f` is at least as long as `f`.** -/
theorem iwahoriWeylLength_le_iwahoriWeylLength_finiteFactor_mul (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength f ≤ b.iwahoriWeylLength (P.weylGroupToExtendedAffine (b.finiteFactor σ f) *
      P.cocharacterTranslation (.ofAdd (b.normalFormCocharacter f))) := by
  have h := b.iwahoriWeylLength_add_ncard_inversions_normalFormRight f
  have := b.ncard_inversions_normalFormLeft_le σ f
  rw [iwahoriWeylLength_finiteFactor_mul]
  omega

/-- **The `σ`-conjugate `η_σ(f) t_λ` has the length of `f = x t_λ y`** exactly when
`ℓ(η_σ(f)) + ℓ(y) = ℓ(x)`, that is, when the length of `σ⁻¹(y) x` is the smallest possible. -/
theorem iwahoriWeylLength_finiteFactor_mul_eq_iff (f : P.extendedAffineWeylGroup) :
    b.iwahoriWeylLength (P.weylGroupToExtendedAffine (b.finiteFactor σ f) *
        P.cocharacterTranslation (.ofAdd (b.normalFormCocharacter f))) = b.iwahoriWeylLength f ↔
      (inversions P b (b.finiteFactor σ f)).ncard + (inversions P b (b.normalFormRight f)).ncard =
        (inversions P b (b.normalFormLeft f)).ncard := by
  have h := b.iwahoriWeylLength_add_ncard_inversions_normalFormRight f
  rw [iwahoriWeylLength_finiteFactor_mul]
  omega

variable {b} in
/-- The induction for `twistedReduces_finiteFactor_mul_iff`: if `ℓ(σ⁻¹(y) x) + ℓ(y) = ℓ(x)`, then
`x t_λ y` reduces to `σ⁻¹(y) x t_λ`. If `y = y' s` for a simple reflection `s` with
`ℓ(y') < ℓ(y)`, then twisted conjugation by `σ⁻¹(s)` carries `x t_λ y` to `σ⁻¹(s) x t_λ y'`. -/
private theorem twistedReduces_of_isMinimalInFiniteCoset {lam : N} {y : P.weylGroup}
    (hy : b.IsMinimalInFiniteCoset
      (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y))
    {x : P.weylGroup} (h : (inversions P b (b.conjWeylGroup σ⁻¹ y * x)).ncard +
      (inversions P b y).ncard = (inversions P b x).ncard) :
    (P.conjExtendedAffineWeylGroup σ).toMonoidHom.TwistedReduces b.iwahoriWeylLength
      (fun i : b.support ↦ P.weylGroupToExtendedAffine (weylGroup.ofIdx P i))
      (P.weylGroupToExtendedAffine x *
        (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y))
      (P.weylGroupToExtendedAffine (b.conjWeylGroup σ⁻¹ y * x) *
        P.cocharacterTranslation (.ofAdd lam)) := by
  induction y using P.weylGroup_induction_on_mul_ofIdx b generalizing x with
  | one => simpa using MonoidHom.TwistedReduces.refl _
  | mul_ofIdx y i hi hpos ih =>
    have hiy : i ∉ inversions P b y := fun h ↦ ((mem_inversions P b y i).1 h).2 hpos
    have hy' := hy.of_mul_ofIdx hi hiy
    obtain ⟨s, hsi⟩ : ∃ s, b.conjWeylGroup σ⁻¹ (weylGroup.ofIdx P i) = s := ⟨_, rfl⟩
    have hs : s = weylGroup.ofIdx P (b.basedAutSupportPerm σ⁻¹ ⟨i, hi⟩) := by
      rw [← hsi, conjWeylGroup_ofIdx, coe_basedAutSupportPerm_apply]
    have hσs : b.conjWeylGroup σ s = weylGroup.ofIdx P i := by simp [← hsi]
    rw [ncard_inversions_mul_ofIdx_of_notMem P y b hi hiy, map_mul, mul_assoc, hsi] at h
    -- The new left factor `s * x` is shorter than `x` by one.
    have h₁ := ncard_inversions_mul_le P b s⁻¹ (s * x)
    have h₂ := ncard_inversions_mul_le P b (b.conjWeylGroup σ⁻¹ y)⁻¹
      (b.conjWeylGroup σ⁻¹ y * (s * x))
    rw [inv_mul_cancel_left, ncard_inversions_inv] at h₁ h₂
    rw [← hsi, ncard_inversions_conjWeylGroup, ncard_inversions_ofIdx P b hi, hsi] at h₁
    rw [ncard_inversions_conjWeylGroup] at h₂
    have hw := hy.iwahoriWeylLength_mul_add_ncard_inversions x
    have hw' := hy'.iwahoriWeylLength_mul_add_ncard_inversions (s * x)
    rw [ncard_inversions_mul_ofIdx_of_notMem P y b hi hiy] at hw
    rw [map_mul (b.conjWeylGroup σ⁻¹), mul_assoc (b.conjWeylGroup σ⁻¹ y), hsi]
    refine (MonoidHom.twistedReduces_iff_reflTransGen.mpr <| .single <|
      MonoidHom.twistedReductionStep_iff.mpr ⟨b.basedAutSupportPerm σ⁻¹ ⟨i, hi⟩, ?_, ?_⟩).trans
        (ih hy' (x := s * x) (by omega))
    · rw [← hs, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        ← weylGroupToExtendedAffine_conjWeylGroup, hσs]
      simp only [map_mul, mul_assoc, mul_inv_cancel, mul_one]
    · omega

/-- **Reduction to `η_σ(f) t_λ`.** Let `f = x t_λ y` be the normal form of `f`. Then `f` reduces to
its `σ`-conjugate `η_σ(f) t_λ` by `σ`-conjugations with finite simple reflections that do not
increase the length, exactly when `ℓ(η_σ(f)) + ℓ(y) = ℓ(x)`. In this case all steps preserve the
length, by `RootPairing.Base.iwahoriWeylLength_finiteFactor_mul_eq_iff`. -/
theorem twistedReduces_finiteFactor_mul_iff (f : P.extendedAffineWeylGroup) :
    (P.conjExtendedAffineWeylGroup σ).toMonoidHom.TwistedReduces b.iwahoriWeylLength
      (fun i : b.support ↦ P.weylGroupToExtendedAffine (weylGroup.ofIdx P i)) f
      (P.weylGroupToExtendedAffine (b.finiteFactor σ f) *
        P.cocharacterTranslation (.ofAdd (b.normalFormCocharacter f))) ↔
      (inversions P b (b.finiteFactor σ f)).ncard + (inversions P b (b.normalFormRight f)).ncard =
        (inversions P b (b.normalFormLeft f)).ncard := by
  refine ⟨fun h ↦ (b.iwahoriWeylLength_finiteFactor_mul_eq_iff σ f).mp <| h.length_le.antisymm <|
    b.iwahoriWeylLength_le_iwahoriWeylLength_finiteFactor_mul σ f, fun h ↦ ?_⟩
  rw [finiteFactor_def] at h ⊢
  have := twistedReduces_of_isMinimalInFiniteCoset σ
    (b.isMinimalInFiniteCoset_cocharacterTranslation_mul_normalFormRight f) h
  rwa [normalFormLeft_mul_cocharacterTranslation_mul_normalFormRight] at this

/-- **If the left factor is the longest element, then `η_σ(f) t_λ` has the length of `f`.** -/
theorem iwahoriWeylLength_finiteFactor_mul_of_normalFormLeft_eq_longestElement
    {f : P.extendedAffineWeylGroup} (hf : b.normalFormLeft f = longestElement P b) :
    b.iwahoriWeylLength (P.weylGroupToExtendedAffine (b.finiteFactor σ f) *
        P.cocharacterTranslation (.ofAdd (b.normalFormCocharacter f))) =
      b.iwahoriWeylLength f := by
  rw [iwahoriWeylLength_finiteFactor_mul_eq_iff, finiteFactor_def, hf,
    ← ncard_inversions_conjWeylGroup σ⁻¹ (b.normalFormRight f),
    ncard_inversions_mul_longestElement_add_ncard_inversions, ncard_inversions_longestElement]

variable {b}

/-- **The length of `x t_λ`** for dominant `λ` is `ℓ(η_σ(x t_λ)) + ℓ(t_λ)`. -/
theorem iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_eq_finiteFactor_add
    {lam : N} (hlam : lam ∈ dominantChamber P.flip b.flip) (x : P.weylGroup) :
    b.iwahoriWeylLength (P.weylGroupToExtendedAffine x * P.cocharacterTranslation (.ofAdd lam)) =
      (inversions P b (b.finiteFactor σ
        (P.weylGroupToExtendedAffine x * P.cocharacterTranslation (.ofAdd lam)))).ncard +
        b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd lam)) := by
  rw [iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_of_mem_dominantChamber
    _ hlam]
  simp [hlam]

/-- **The length of `w₀ t_λ y`** is `ℓ(η_σ(w₀ t_λ y)) + ℓ(t_λ)`, where `w₀` is the longest element,
`λ` is dominant and no inversion of `y⁻¹` is orthogonal to `λ`. -/
theorem iwahoriWeylLength_longestElement_mul_eq_finiteFactor_add {lam : N} {y : P.weylGroup}
    (hlam : lam ∈ dominantChamber P.flip b.flip)
    (hy : ∀ i ∈ inversions P b y⁻¹, P.root' i lam ≠ 0) :
    b.iwahoriWeylLength (P.weylGroupToExtendedAffine (longestElement P b) *
        (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)) =
      (inversions P b (b.finiteFactor σ (P.weylGroupToExtendedAffine (longestElement P b) *
        (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y)))).ncard +
        b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd lam)) := by
  rw [← b.iwahoriWeylLength_finiteFactor_mul_of_normalFormLeft_eq_longestElement σ
    (normalFormLeft_eq hlam hy _), iwahoriWeylLength_finiteFactor_mul,
    normalFormCocharacter_eq hlam hy]

end RootPairing.Base
