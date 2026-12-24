/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Target.Gap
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
  obtain ⟨_, h₄⟩ := P.exists_isPrimitiveRoot_hostField s
    ((by norm_num : 4 ∣ 5040).trans (P.five_thousand_forty_dvd_q₁ _))
  obtain ⟨_, h₇⟩ := P.exists_isPrimitiveRoot_hostField s
    ((by norm_num : 7 ∣ 5040).trans (P.five_thousand_forty_dvd_q₁ _))
  exact exists_star_mul_self_eq_neg_one h₄ h₇

/-- A single integral finite idele of conjugate norm `-1`, used for all negative coordinates of the
descent spaces and of the spaces of the theta chain. -/
def frameUnit : (integralAdeles (𝓞 (P.hostField s)) (P.hostField s))ˣ :=
  (P.exists_integralIdele_star_mul_self_eq_neg_one s).choose

/-- `conj ν * ν = -1` for `ν = P.frameUnit s`. -/
theorem star_frameUnit_mul_self :
    star (P.frameUnit s) * P.frameUnit s = -1 := by
  rw [frameUnit]
  exact (P.exists_integralIdele_star_mul_self_eq_neg_one s).choose_spec

end Parameters

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The diagonal Hermitian space `W_j` on the `3 ^ D.e'` target coordinates, using the
same finite adelic norm witness at every stage. Stage `j` has the sign cut `k + j - 1`,
where `k = 3 ^ D.e' + 1 - 2 ^ D.e`. -/
def descentSpace (j : ℕ) : FramedHermitianSpace (P.hostField (22 * D.e))
    (fun i : Fin (3 ^ D.e') ↦ descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) i) :=
  FramedHermitianSpace.signed _ _
    (coe_star_mul_self_eq_neg_one (E := P.hostField (22 * D.e))
      (ν := P.frameUnit (22 * D.e))
      (P.star_frameUnit_mul_self (22 * D.e))) _

/-- The Gram matrix of the descent space is the diagonal matrix of its signs. -/
theorem gram_descentSpace (j : ℕ) :
    (D.descentSpace j).gram = diagonal fun i : Fin (3 ^ D.e') ↦
      ((descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) i : ℤ) : P.hostField (22 * D.e)) := by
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
            if descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) i = 1 then 1
            else ((ν : _) : 𝔸ᶠ[P.hostField (22 * D.e)]) := by
  refine ⟨P.frameUnit _, P.star_frameUnit_mul_self _, fun j ↦ ?_⟩
  rw [descentSpace, FramedHermitianSpace.val_frame_snd_signed]

/-- The last descent space has the standard Gram matrix. -/
@[simp] theorem gram_descentSpace_last : (D.descentSpace (2 ^ D.e)).gram = 1 := by
  simp only [gram_descentSpace, descentCutSign_last, Units.val_one, Int.cast_one, diagonal_one]

/-- At the last stage the finite frame is the identity, as is the archimedean frame. -/
@[simp] theorem frame_snd_descentSpace_last : (D.descentSpace (2 ^ D.e)).frame.2 = 1 := by
  obtain ⟨_, _, hframe⟩ := D.exists_forall_val_frame_snd_descentSpace
  apply Units.ext
  rw [hframe]
  simp only [descentCutSign_last, ite_true, diagonal_one, Units.val_one]

/-- The signs of the descent space `W_j`: `1` before the cut `k + j - 1` with
`k = 3 ^ e' + 1 - 2 ^ e`, and `-1` from it on. -/
abbrev signsW (j : ℕ) : Fin (3 ^ D.e') → ℤˣ :=
  fun c ↦ descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) c

/-- A basis vector of `W_j` has sign `1` exactly before the cut `k + j - 1`. -/
theorem signsW_eq_one_iff {j : ℕ} {c : Fin (3 ^ D.e')} :
    D.signsW j c = 1 ↔ (c : ℕ) < (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 :=
  descentCutSign_eq_one_iff

/-- A basis vector of `W_j` has sign `-1` exactly from the cut `k + j - 1` on. -/
theorem signsW_eq_neg_one_iff {j : ℕ} {c : Fin (3 ^ D.e')} :
    D.signsW j c = -1 ↔ (3 ^ D.e' + 1 - 2 ^ D.e) + j - 1 ≤ (c : ℕ) :=
  descentCutSign_eq_neg_one_iff

end AdmissibleData

end TauCeti.OneSidedBound
