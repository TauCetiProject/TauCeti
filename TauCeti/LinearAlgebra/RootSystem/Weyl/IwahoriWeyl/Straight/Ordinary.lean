/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Admissible
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight.Classes

/-!
# Straight translations and ordinary elements of the admissible set

Let `P` be a reduced root datum with cocharacter lattice `N` and base `b`. Let a compact group `Γ`
act smoothly on `P` through the powers of an element `φ` which preserves `b`, and let `σ` be the
action of `φ` on the Iwahori–Weyl group `N ⋊ W`. This is the situation of an unramified reductive
group, with `φ` the Frobenius. For a cocharacter `x`, let `x⁺` be the dominant element of its Weyl
orbit, `tₓ` the translation by `x`, and `x^◇` the average of the `Γ`-orbit of `x⁺`
(`RootPairing.Base.hodgeDiamond`).

The dominant Newton point `ν⁺` of an element `w` of the admissible set `Adm(x)` satisfies
`⟨2ρ, ν⁺⟩ ≤ ℓ(w) ≤ ⟨2ρ, x^◇⟩`, for the sum `2ρ` of the positive roots. An element `w` is
**ordinary** for `x` if `ν⁺ = x^◇`. This file shows that the ordinary elements of `Adm(x)` are
exactly the `σ`-straight translations by elements of the Weyl orbit of `x`, and that they all lie in
the `σ`-conjugacy class of the translation by `x⁺`.

The translation by `x` itself has a dominant Newton point `ν⁺ ≤ x^◇`
(`RootPairing.Base.rootConeLE_dominantNewtonPoint_hodgeDiamond`), because `ν⁺` is an average of Weyl
conjugates of the `φⁱ x`, each of which has `Γ`-average at most `x^◇`. Equality holds exactly
if `tₓ` is straight. In this case every root which vanishes on the Newton point of `tₓ` vanishes on
`x` (`RootPairing.Base.root'_eq_zero_of_isStraight_of_root'_newtonPoint_eq_zero`). In terms of
the group, `x` is central in the centralizer of the Newton point, which is a Levi subgroup. The
cocharacter `x` need not be central in the whole group. The corresponding statement for `x⁺` and
`x^◇` is
`RootPairing.Base.root'_dominantRepresentative_eq_zero_of_root'_hodgeDiamond_eq_zero`.

Not every translation is straight: if `φ` exchanges the two factors of a product of two copies of
`SL₂`, the translation by `(α^∨, -α^∨)` has Newton point `0`, but positive length.

## Main results

* `RootPairing.Base.dominantNewtonPoint_cocharacterTranslation_eq_hodgeDiamond_iff`: **the
  translation `tₓ` has dominant Newton point `x^◇` exactly when it is straight.**
* `RootPairing.Base.dominantNewtonPoint_eq_hodgeDiamond_iff_of_mem_admissibleSet`: **the ordinary
  elements of `Adm(x)` are the straight translations by elements of the Weyl orbit of `x`.**
* `RootPairing.Base.twistedConjClasses_mk_eq_mk_cocharacterTranslation_iff_of_isStraight`: a
  straight element is `σ`-conjugate to the translation by `x⁺` exactly when its two invariants are
  `x^◇` and `x^♯`.
* `RootPairing.Base.twistedConjClasses_mk_eq_mk_cocharacterTranslation_of_dominantNewtonPoint_eq`:
  the ordinary elements of `Adm(x)` are `σ`-conjugate to the translation by `x⁺`.

## References

* M. Kisin, R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, Lemmas 2.1.7, 2.1.9 and 2.2.6.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §3 (straight elements).
-/

public section

open Function MonoidHom Representation Set TauCeti TensorProduct

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup} [Finite ι]

/-! ### Comparison with the rational Hodge invariant -/

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ]
  {μ : Γ →* P.Aut} {φ : Γ} [IsSmooth (P.dualGaloisRepresentation μ)] [P.flip.IsReduced]
  [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
  [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component] {x : N} {w : P.extendedAffineWeylGroup}

/-- **The translation by `x` has dominant Newton point `x^◇` exactly when it is straight.** Here `σ`
is the action of `φ`, which preserves the base, and `Γ` acts through the powers of `φ`. -/
theorem dominantNewtonPoint_cocharacterTranslation_eq_hodgeDiamond_iff
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) (hb : μ φ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup (μ φ) f) :
    b.dominantNewtonPoint σ (P.cocharacterTranslation (.ofAdd x)) = b.hodgeDiamond μ x ↔
      σ.IsStraight b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd x)) := by
  have hμ (γ : Γ) : μ γ ∈ b.basedAut := Subgroup.zpowers_le.mpr hb (hφ γ)
  rw [isStraight_iff_iwahoriWeylLength_eq hb hσ (mem_periodicPts_of_eq_conjExtendedAffineWeylGroup
    (P.isOfFinOrder_of_isSmooth μ φ) hσ _),
    iwahoriWeylLength_cocharacterTranslation_eq_toLinearMap_hodgeDiamond hμ]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  -- The sum of the positive roots is strictly monotone for the dominance order.
  by_contra hne
  have hle := (rootConeLE_iff_ratLE _).mp
    (rootConeLE_dominantNewtonPoint_hodgeDiamond hφ hb hσ (P.cocharacterTranslation (.ofAdd x)))
  rw [coe_cocharacterTranslation, AffineEquiv.constVAdd_apply, vadd_eq_add, toAdd_ofAdd,
    add_zero] at hle
  refine (hle.toLinearMap_apply_lt hne (c := twoWeylVector (P.baseChange ℚ) (b.baseChange ℚ))
    fun i hi ↦ ?_).ne ?_
  · rw [root'_flip_baseChange, coroot'_twoWeylVector _ _ (by simpa using hi)]
    exact two_pos
  · rw [toLinearMap_flip_baseChange_apply, toLinearMap_flip_baseChange_apply, h]

/-- **The ordinary elements of the admissible set are the straight translations by elements of the
Weyl orbit.** An element of `Adm(x)` has dominant Newton point `x^◇` exactly when it is a straight
translation by an element `y` of the orbit of `x`. Here `σ` is the action of `φ`, which preserves
the base, and `Γ` acts through the powers of `φ`. -/
theorem dominantNewtonPoint_eq_hodgeDiamond_iff_of_mem_admissibleSet
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) (hb : μ φ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup (μ φ) f) (hw : w ∈ b.admissibleSet x) :
    b.dominantNewtonPoint σ w = b.hodgeDiamond μ x ↔
      ∃ y ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) x,
        P.cocharacterTranslation (.ofAdd y) = w ∧ σ.IsStraight b.iwahoriWeylLength w := by
  have hμ (γ : Γ) : μ γ ∈ b.basedAut := Subgroup.zpowers_le.mpr hb (hφ γ)
  constructor
  · intro h
    -- An ordinary element has the maximal length `⟨2ρ, x^◇⟩`.
    have hl := b.toLinearMap_twoWeylVector_dominantNewtonPoint_le (w := w) hb hσ
    rw [h, ← iwahoriWeylLength_cocharacterTranslation_eq_toLinearMap_hodgeDiamond hμ,
      Nat.cast_le] at hl
    obtain ⟨y, hy, rfl⟩ := (b.iwahoriWeylLength_eq_iff_of_mem_admissibleSet hw).mp
      ((b.iwahoriWeylLength_le_of_mem_admissibleSet hw).antisymm hl)
    exact ⟨y, hy, rfl, (dominantNewtonPoint_cocharacterTranslation_eq_hodgeDiamond_iff hφ hb hσ).mp
      (h.trans (b.hodgeDiamond_eq_of_mem_orbit μ hy).symm)⟩
  · rintro ⟨y, hy, rfl, hs⟩
    rw [(dominantNewtonPoint_cocharacterTranslation_eq_hodgeDiamond_iff hφ hb hσ).mpr hs,
      b.hodgeDiamond_eq_of_mem_orbit μ hy]

/-! ### The ordinary class -/

/-- **The straight class of the translation by `x⁺`.** A straight element is `σ`-conjugate to the
translation by the dominant representative of `x` exactly when its dominant Newton point is `x^◇`
and its Kottwitz class is `x^♯`. Here `σ` is the action of `φ`, which preserves the base, and `Γ`
acts through the powers of `φ`. -/
theorem twistedConjClasses_mk_eq_mk_cocharacterTranslation_iff_of_isStraight
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) (hb : μ φ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup (μ φ) f)
    (hs : σ.IsStraight b.iwahoriWeylLength w) :
    TwistedConjClasses.mk σ w = TwistedConjClasses.mk σ
        (P.cocharacterTranslation (.ofAdd (P.flip.dominantRepresentative b.flip x))) ↔
      b.dominantNewtonPoint σ w = b.hodgeDiamond μ x ∧
        P.hodgeSharp μ (w.val 0) = P.hodgeSharp μ x := by
  have hd := isStraight_cocharacterTranslation (b := b) hb hσ
    (P.flip.dominantRepresentative_mem_dominantChamber b.flip x)
  rw [twistedConjClasses_mk_eq_mk_iff_of_isStraight hb (P.isOfFinOrder_of_isSmooth μ φ) hφ hσ hs hd,
    (dominantNewtonPoint_cocharacterTranslation_eq_hodgeDiamond_iff hφ hb hσ).mpr hd]
  simp

/-- **The ordinary elements of the admissible set lie in one straight class**: an element of
`Adm(x)` with dominant Newton point `x^◇` is `σ`-conjugate to the translation by the dominant
representative of `x`. Here `σ` is the action of `φ`, which preserves the base, and `Γ` acts through
the powers of `φ`. -/
theorem twistedConjClasses_mk_eq_mk_cocharacterTranslation_of_dominantNewtonPoint_eq
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) (hb : μ φ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup (μ φ) f) (hw : w ∈ b.admissibleSet x)
    (h : b.dominantNewtonPoint σ w = b.hodgeDiamond μ x) :
    TwistedConjClasses.mk σ w = TwistedConjClasses.mk σ
      (P.cocharacterTranslation (.ofAdd (P.flip.dominantRepresentative b.flip x))) := by
  obtain ⟨y, hy, rfl, hs⟩ :=
    (dominantNewtonPoint_eq_hodgeDiamond_iff_of_mem_admissibleSet hφ hb hσ hw).mp h
  exact (twistedConjClasses_mk_eq_mk_cocharacterTranslation_iff_of_isStraight hφ hb hσ hs).mpr
    ⟨h, by simpa using P.hodgeSharp_eq_of_mem_orbit μ hy⟩

end RootPairing.Base
