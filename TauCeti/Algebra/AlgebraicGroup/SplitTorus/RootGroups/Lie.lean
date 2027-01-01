/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Commutator

/-!
# The bracket of opposite root vectors

Let `x_i : 𝔾ₐ → G` be a system of root groups for a split maximal torus `T` of an affine group `G`
over a commutative ring. The differential of `x_i` at `0` sends the unit tangent vector `1` of
`𝔾ₐ` to a root vector `e_i` in `Lie G`. This file proves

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
  -- `c` fixes `b`, so all its powers do.
  have hcb : c ∈ MulAction.stabilizer Aˣ b := by
    rw [MulAction.mem_stabilizer_iff, Units.smul_def, smul_eq_mul, hc]
    linear_combination a * hb
  have hb' (n : ℤ) : (↑(c ^ n) : A) * b = b := by
    simpa only [MulAction.mem_stabilizer_iff, Units.smul_def, smul_eq_mul] using zpow_mem hcb n
  have h := D.rootPoints_mul_opposite i a b c hc
  rw [ha', ← zpow_neg_one, hb'] at h
  rw [commutatorElement_def, h, mul_inv_cancel_right, mul_inv_eq_iff_eq_mul,
    corootPoints_mul_rootPoints, hb']

/-- **The bracket of opposite root vectors is the differential of the coroot**: if `e_i` is
the image of the unit tangent vector `1` under the differential of `x_i` at `0`, then
`[e_i, e_{-i}] = dα_i^∨(1)`. -/
theorem lie_rootVector_opposite (i : ι) :
    ⁅derivationComp (B := A) (D.rootHom i).hom (gaTangentLinearEquiv.symm 1),
        derivationComp (B := A) (D.rootHom (P.reflectionPerm i i)).hom
          (gaTangentLinearEquiv.symm 1)⁆ =
      derivationComp (B := A) (T.cocharacter P (P.coroot i))
        (MultiplicativeGroup.tangentLinearEquiv.symm 1) := by
  have h (j : ι) := D.rootPoints_inr j (1 : A)
  simp only [one_smul] at h
  refine (Derivation.eq_lie_iff_commutatorElement_dualNumberPoint.mpr ?_).symm
  simp only [← h, mapValue_rootPoints, ← corootPoints_def, mapValue_corootPoints,
    BialgHom.dualNumberPoint_derivationComp_tangentLinearEquiv_symm]
  -- The commutator of `x_i(ε)` and `x_{-i}(ε')` is `α_i^∨(1 + ε ε')`.
  refine (D.commutatorElement_rootPoints_opposite i ?_ ?_ _ ?_).symm
  · rw [← map_mul, inr_mul_inr, map_zero]
  · rw [← map_mul, inr_mul_inr, map_zero]
  · ext <;> simp

end TauCeti.SplitMaximalTorus.RootGroups
