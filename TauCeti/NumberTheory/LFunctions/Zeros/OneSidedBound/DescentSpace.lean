/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.ModularForms.ThetaLift.RowGap
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm

/-!
# Signed Hermitian spaces for descent in a theta-lift chain

The descent spaces share a cyclotomic host and a numbering of the target coordinates.
Their Gram matrices are diagonal, with the cut between signs moving by one coordinate at
successive stages. One integral finite idele of conjugate norm `-1` gives the finite
frames at every stage; at the last stage the frame and the Gram matrix are both the identity.

The spaces follow `New.Data.spaceW` in `New/UpperBound/Objects/Rows.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1), using the existing
`FramedHermitianSpace.signed` construction.
-/

public noncomputable section

open IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NNReal NumberField NumberField.AdeleRing

namespace TauCeti.OneSidedBound

namespace Parameters

variable (P : Parameters) (s : ℕ)

/-- The host contains fourth and seventh roots of unity of exact order, so that `-1`
is the conjugate norm of an integral finite idele. -/
theorem exists_integralIdele_star_mul_self_eq_neg_one :
    ∃ ν : (integralAdeles (𝓞 (P.hostField s)) (P.hostField s))ˣ, star ν * ν = -1 := by
  have h₄ : 4 ∣ P.q₁ s := (by norm_num : 4 ∣ 18480).trans (P.dvd_q₀.trans (P.q₀_dvd_q₁ s))
  have h₇ : 7 ∣ P.q₁ s := (by norm_num : 7 ∣ 18480).trans (P.dvd_q₀.trans (P.q₀_dvd_q₁ s))
  have root (n : ℕ) (hn : n ∣ P.q₁ s) : IsPrimitiveRoot (P.hostRoot s ^ (P.q₁ s / n)) n :=
    IsPrimitiveRoot.pow (P.q₁_pos s) (P.isPrimitiveRoot_hostRoot s)
      (Nat.div_mul_cancel hn).symm
  exact exists_star_mul_self_eq_neg_one (root 4 h₄) (root 7 h₇)

/-- A single finite idele of norm `-1` used for all negative coordinates of the descent spaces. -/
private def descentFrameUnit : (integralAdeles (𝓞 (P.hostField s)) (P.hostField s))ˣ :=
  (P.exists_integralIdele_star_mul_self_eq_neg_one s).choose

private theorem star_descentFrameUnit_mul :
    star (((P.descentFrameUnit s : _) : 𝔸ᶠ[P.hostField s])) *
      ((P.descentFrameUnit s : _) : 𝔸ᶠ[P.hostField s]) = -1 := by
  have h : star (P.descentFrameUnit s) * P.descentFrameUnit s = -1 :=
    (P.exists_integralIdele_star_mul_self_eq_neg_one s).choose_spec
  rw [← coe_star_integralAdeles, ← Units.coe_star, ← Subalgebra.coe_mul, ← Units.val_mul,
    h, Units.val_neg, Units.val_one, Subalgebra.coe_neg, OneMemClass.coe_one]

end Parameters

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The diagonal Hermitian space `W_j` on the `3 ^ D.e'` target coordinates, using the
same finite adelic norm witness at every stage. Stage `j` has the sign cut `k + j - 1`,
where `k = 3 ^ D.e' + 1 - 2 ^ D.e`. -/
def descentSpace (j : ℕ) : FramedHermitianSpace (P.hostField (22 * D.e))
    (fun i : Fin (3 ^ D.e') ↦ descentPairSign (3 ^ D.e' + 1 - 2 ^ D.e) j i) :=
  FramedHermitianSpace.signed _ _ (P.star_descentFrameUnit_mul (22 * D.e)) _

/-- The Gram matrix of the descent space is the diagonal matrix of its signs. -/
theorem gram_descentSpace (j : ℕ) :
    (D.descentSpace j).gram = diagonal fun i : Fin (3 ^ D.e') ↦
      ((descentPairSign (3 ^ D.e' + 1 - 2 ^ D.e) j i : ℤ) : P.hostField (22 * D.e)) := by
  rw [descentSpace, FramedHermitianSpace.gram_signed]

/-- The rational basis is already an archimedean sign frame. -/
@[simp] theorem frame_fst_descentSpace (j : ℕ) : (D.descentSpace j).frame.1 = 1 := by
  rw [descentSpace, FramedHermitianSpace.frame_fst_signed]

/-- The finite frames are diagonal, with a common integral unit of conjugate norm `-1`
on all negative coordinates in the chain. -/
theorem exists_forall_val_frame_snd_descentSpace :
    ∃ ν : (integralAdeles (𝓞 (P.hostField (22 * D.e))) (P.hostField (22 * D.e)))ˣ,
      star ν * ν = -1 ∧ ∀ j : ℕ,
        ((D.descentSpace j).frame.2 : Matrix _ _ 𝔸ᶠ[P.hostField (22 * D.e)]) =
          diagonal fun i : Fin (3 ^ D.e') ↦
            if descentPairSign (3 ^ D.e' + 1 - 2 ^ D.e) j i = 1 then 1
            else ((ν : _) : 𝔸ᶠ[P.hostField (22 * D.e)]) := by
  refine ⟨P.descentFrameUnit _, (P.exists_integralIdele_star_mul_self_eq_neg_one _).choose_spec,
    fun j ↦ ?_⟩
  rw [descentSpace, FramedHermitianSpace.val_frame_snd_signed]

/-- At the last stage the sign cut lies past every target coordinate, so the Gram matrix
is the identity. -/
theorem descentPairSign_last (i : Fin (3 ^ D.e')) :
    descentPairSign (3 ^ D.e' + 1 - 2 ^ D.e) (2 ^ D.e) i = 1 := by
  rw [descentPairSign_apply, ite_eq_left (by omega)]

/-- The last descent space has the standard Gram matrix. -/
@[simp] theorem gram_descentSpace_last : (D.descentSpace (2 ^ D.e)).gram = 1 := by
  simp only [gram_descentSpace, D.descentPairSign_last, Units.val_one, Int.cast_one, diagonal_one]

/-- At the last stage the finite frame is the identity, as is the archimedean frame. -/
@[simp] theorem frame_snd_descentSpace_last : (D.descentSpace (2 ^ D.e)).frame.2 = 1 := by
  obtain ⟨_, _, hframe⟩ := D.exists_forall_val_frame_snd_descentSpace
  apply Units.ext
  rw [hframe]
  simp only [D.descentPairSign_last, ite_true, diagonal_one, Units.val_one]

end AdmissibleData

end TauCeti.OneSidedBound
