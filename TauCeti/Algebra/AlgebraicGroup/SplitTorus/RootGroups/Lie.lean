/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Commutator

/-!
# The bracket of opposite root vectors

Let `x_i : 𝔾ₐ → G` be a system of root groups for a split maximal torus `T` of an affine group `G`
over a commutative ring. The differential of `x_i` at `1` is a root vector `e_i` in `Lie G`. This
file proves

`[e_i, e_{-i}] = dα_i^∨(1)`,

the relation `[e, f] = h` of `𝔰𝔩₂`, over every coefficient algebra and in every characteristic.

The proof computes a group commutator. If `a² = b² = 0`, the relation between opposite root groups
gives `[x_i(a), x_{-i}(b)] = α_i^∨(1 + ab)`. The bracket is the case in which `a` and `b` are the
two infinitesimals of the iterated dual numbers.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.commutatorElement_rootPoints_opposite`: the commutator of
  opposite root group elements with square-zero parameters.
* `TauCeti.SplitMaximalTorus.RootGroups.lie_rootVector_opposite`: the bracket of opposite root
  vectors is the differential of the coroot.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XX, Théorème 2.1 (the
  relation between opposite root groups).
* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 1.
-/

public section

open TauCeti WithConv _root_.TrivSqZeroExt DualNumber AdditiveGroup
open scoped commutatorElement

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)
variable {A : Type*} [CommRing A] [Algebra R A]

/-- If `a² = b² = 0`, then the commutator of `x_i(a)` and `x_{-i}(b)` is `α_i^∨(1 + ab)`. -/
theorem commutatorElement_rootPoints_opposite (i : ι) {a b : A} (ha : a * a = 0) (hb : b * b = 0)
    (c : Aˣ) (hc : (c : A) = 1 + a * b) :
    ⁅D.rootPoints i (.ofAdd a), D.rootPoints (P.reflectionPerm i i) (.ofAdd b)⁆ =
      T.corootPoints P i c := by
  have ha' : (↑c⁻¹ : A) * a = a := by
    rw [Units.inv_mul_eq_iff_eq_mul, hc]; linear_combination -b * ha
  have hb' : (↑c⁻¹ : A) * b = b := by
    rw [Units.inv_mul_eq_iff_eq_mul, hc]; linear_combination -a * hb
  -- The coroot point commutes with `x_{-i}(b)`, because `c⁻² b = b`.
  have hcb : (↑(c ^ P.pairing (P.reflectionPerm i i) i) : A) * b = b := by
    rw [P.pairing_reflectionPerm_self_left, P.pairing_same, zpow_neg, zpow_ofNat, ← inv_pow, sq,
      Units.val_mul, mul_assoc, hb', hb']
  rw [commutatorElement_def, D.rootPoints_mul_opposite i a b c hc, ha', hb', mul_inv_cancel_right,
    mul_inv_eq_iff_eq_mul, corootPoints_mul_rootPoints, hcb]

/-- **The bracket of opposite root vectors is the differential of the coroot**: if `e_i` is the
differential of `x_i` at `1`, then `[e_i, e_{-i}] = dα_i^∨(1)`. -/
theorem lie_rootVector_opposite (i : ι) :
    ⁅derivationComp (B := A) (D.rootHom i).hom (gaTangentLinearEquiv.symm 1),
        derivationComp (B := A) (D.rootHom (P.reflectionPerm i i)).hom
          (gaTangentLinearEquiv.symm 1)⁆ =
      derivationComp (B := A) (T.cocharacter P (P.coroot i))
        (MultiplicativeGroup.tangentLinearEquiv.symm 1) := by
  have h (j : ι) := D.rootPoints_inr j (1 : A)
  simp only [one_smul] at h
  symm
  rw [Derivation.eq_lie_iff_commutatorElement_dualNumberPoint, ← h, ← h, mapValue_rootPoints,
    mapValue_rootPoints, BialgHom.dualNumberPoint_derivationComp_tangentLinearEquiv_symm,
    ← corootPoints_def, mapValue_corootPoints]
  -- The commutator of `x_i(ε)` and `x_{-i}(ε')` is `α_i^∨(1 + ε ε')`.
  refine (D.commutatorElement_rootPoints_opposite i ?_ ?_ _ ?_).symm
  · rw [← map_mul, inr_mul_inr, map_zero]
  · rw [← map_mul, inr_mul_inr, map_zero]
  · ext <;> simp

end TauCeti.SplitMaximalTorus.RootGroups
