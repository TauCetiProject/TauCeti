/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Acceptable
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight.Classes

/-!
# Straight classes bounded by a cocharacter

Let `P` be a root datum with cocharacter lattice `N` and base `b`, with an action of a group `Γ`,
and let `σ` be an endomorphism of the Iwahori–Weyl group `N ⋊ W`. A cocharacter `x` has an integral
Hodge invariant `x^♯` in `(N ⧸ ℤΦ^∨)_Γ` and a rational one `x^◇` in `ℚ ⊗ N`. This file defines the
set of the `σ`-straight classes with Kottwitz class `x^♯` and dominant Newton point `ν ≤ x^◇`. The
same two conditions on a `σ`-conjugacy class of a reductive group `G` define the set `B(G, x)` of
Kottwitz.

## Main definitions

* `RootPairing.Base.acceptableStraightClasses b μ σ x`: the straight classes bounded by `x`.

## Main results

* `RootPairing.Base.mk_mem_acceptableStraightClasses_iff`: the class of a straight element belongs
  to the set exactly when the element satisfies the two conditions.
* `RootPairing.Base.mapsTo_twistedConjClassesNewtonPoint_acceptableStraightClasses`: the Newton
  points of these classes are acceptable.
* `RootPairing.Base.injOn_twistedConjClassesNewtonPoint_acceptableStraightClasses`: these classes
  are determined by their Newton points.

## References

* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §6.2 (the
  set `B(G, μ)`).
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §3 (straight conjugacy classes).
-/

public section

open Function MonoidHom Representation Set TensorProduct

namespace RootPairing.Base

variable {ι M N Γ : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Module.Free ℤ N] [Module.Finite ℤ N] {P : RootPairing ι ℤ M N} [Group Γ] [TopologicalSpace Γ]
  [SeparatelyContinuousMul Γ] [CompactSpace Γ] [Finite ι] [DecidableEq ι] [P.IsReduced]
  [P.flip.IsReduced] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component] {b : P.Base} {μ : Γ →* P.Aut}
  [IsSmooth (P.dualGaloisRepresentation μ)]
  {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup} {φ : Γ} {x : N}

variable (b μ σ x) in
/-- **The straight classes bounded by the cocharacter `x`**: the `σ`-conjugacy classes of the
straight elements `w` of `N ⋊ W` with Kottwitz class `x^♯` and dominant Newton point at most `x^◇`.
-/
def acceptableStraightClasses : Set σ.TwistedConjClasses :=
  TwistedConjClasses.mk σ '' {w | σ.IsStraight b.iwahoriWeylLength w ∧
    P.hodgeSharp μ (w.val 0) = P.hodgeSharp μ x ∧
      (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) (b.dominantNewtonPoint σ w)
        (b.hodgeDiamond μ x)}

theorem mem_acceptableStraightClasses {C : σ.TwistedConjClasses} :
    C ∈ b.acceptableStraightClasses μ σ x ↔ ∃ w, (σ.IsStraight b.iwahoriWeylLength w ∧
      P.hodgeSharp μ (w.val 0) = P.hodgeSharp μ x ∧
        (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) (b.dominantNewtonPoint σ w)
          (b.hodgeDiamond μ x)) ∧ TwistedConjClasses.mk σ w = C :=
  Iff.rfl

/-- **The class of a straight element `w` is bounded by `x`** exactly when the Kottwitz class of `w`
is `x^♯` and its dominant Newton point is at most `x^◇`. Here `σ` is the action of an inner form of
`φ`. -/
theorem mk_mem_acceptableStraightClasses_iff {F : ℚ ⊗[ℤ] N →ᵃ[ℚ] ℚ ⊗[ℤ] N}
    (h : P.IsInnerFrobenius (μ φ) σ F) {w : P.extendedAffineWeylGroup}
    (hw : σ.IsStraight b.iwahoriWeylLength w) :
    TwistedConjClasses.mk σ w ∈ b.acceptableStraightClasses μ σ x ↔
      P.hodgeSharp μ (w.val 0) = P.hodgeSharp μ x ∧
        (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) (b.dominantNewtonPoint σ w)
          (b.hodgeDiamond μ x) := by
  refine ⟨fun hmem ↦ ?_, fun hx ↦ mem_acceptableStraightClasses.mpr ⟨w, ⟨hw, hx⟩, rfl⟩⟩
  obtain ⟨v, ⟨-, hκ, hν⟩, hvw⟩ := mem_acceptableStraightClasses.mp hmem
  have hκ' := congrArg
    (twistedConjClassesToCoinvariants h.extendedAffineWeylGroupToCoinvariants_map) hvw
  have hν' := congrArg (b.twistedConjClassesNewtonPoint h.mem_periodicPts) hvw
  rw [twistedConjClassesToCoinvariants_mk, twistedConjClassesToCoinvariants_mk] at hκ'
  rw [twistedConjClassesNewtonPoint_mk, twistedConjClassesNewtonPoint_mk] at hν'
  exact ⟨hκ' ▸ hκ, hν' ▸ hν⟩

/-- **The dominant Newton points of the straight classes bounded by `x` are acceptable for `x`.** -/
theorem mapsTo_twistedConjClassesNewtonPoint_acceptableStraightClasses
    (hσ : ∀ g, g ∈ periodicPts σ) :
    MapsTo (b.twistedConjClassesNewtonPoint hσ) (b.acceptableStraightClasses μ σ x)
      (b.acceptableNewtonPoints μ σ x) := by
  rintro _ ⟨w, ⟨-, hκ, hν⟩, rfl⟩
  rw [twistedConjClassesNewtonPoint_mk]
  exact mem_acceptableNewtonPoints.mpr ⟨hν, w, hκ, rfl⟩

/-- **The straight classes bounded by `x` are determined by their dominant Newton points**, because
they have the same Kottwitz class. Here `σ` is conjugation by the based automorphism `μ φ`, and `Γ`
acts through its powers. -/
theorem injOn_twistedConjClassesNewtonPoint_acceptableStraightClasses (hb : μ φ ∈ b.basedAut)
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ))
    (hσ : ∀ g, σ g = P.conjExtendedAffineWeylGroup (μ φ) g) (hσ' : ∀ g, g ∈ periodicPts σ) :
    InjOn (b.twistedConjClassesNewtonPoint hσ') (b.acceptableStraightClasses μ σ x) := by
  rintro _ ⟨v, ⟨hv, hκv, -⟩, rfl⟩ _ ⟨w, ⟨hw, hκw, -⟩, rfl⟩ hvw
  rw [twistedConjClassesNewtonPoint_mk, twistedConjClassesNewtonPoint_mk] at hvw
  exact (twistedConjClasses_mk_eq_mk_iff_of_isStraight hb
    (P.isOfFinOrder_of_isSmooth_dualGaloisRepresentation μ φ) hφ hσ hv hw).mpr
      ⟨hvw, hκv.trans hκw.symm⟩

end RootPairing.Base
