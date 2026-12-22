/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.Algebra.Ring.NegOnePow

/-!
# Signs in characteristic two

Over a ring of characteristic two, `-1 = 1`, so every ground-ring sign `(-1) ^ e`
(`TauCeti.negOnePowCast`) acts trivially on modules
(`TauCeti.negOnePowCast_smul_eq_self_of_charTwo`). This removes the Koszul signs of graded
equations when they are read in characteristic two. In particular every Koszul twist
(`TauCeti.InternalGrading.koszulTwist`), which scales the elements of degree `e` by such a sign,
is the identity (`TauCeti.InternalGrading.koszulTwist_eq_id_of_charTwo`).

## Main results

* `TauCeti.negOnePowCast_smul_eq_self_of_charTwo`: in characteristic two, the signs act trivially.
* `TauCeti.InternalGrading.koszulTwist_eq_id_of_charTwo` and
  `TauCeti.InternalGrading.twistedTuple_eq_self_of_charTwo`: in characteristic two, Koszul twists
  are the identity.
-/

public section

namespace TauCeti

variable {R A : Type*} [Ring R] [CharP R 2] [AddCommGroup A] [Module R A]

/-- Over a ring of characteristic two, every ground-ring sign `(-1) ^ e` acts trivially on its
modules. -/
@[simp]
theorem negOnePowCast_smul_eq_self_of_charTwo (e : ℤ) (a : A) : negOnePowCast R e • a = a := by
  rw [← negOnePow_smul_eq_negOnePowCast_smul,
    negOnePow_smul_eq_self_of_neg_one_eq_one (CharTwo.neg_eq (1 : R))]

/-- Over a ring of characteristic two, every Koszul twist is the identity: it scales each
homogeneous element by a sign `(-1) ^ (q * e)`, which is `1`. -/
@[simp]
theorem InternalGrading.koszulTwist_eq_id_of_charTwo (G : InternalGrading R A ℤ) (q : ℤ) :
    G.koszulTwist q = LinearMap.id := by
  refine DirectSum.decompose_lhom_ext (ℳ := G.piece) fun e => LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, Submodule.subtype_apply,
    G.koszulTwist_apply_of_mem (Submodule.coe_mem x) q, ← negOnePowCast_eq_intCast,
    negOnePowCast_smul_eq_self_of_charTwo]

/-- Over a ring of characteristic two, twisting a block of letters does not change a tuple. -/
@[simp]
theorem InternalGrading.twistedTuple_eq_self_of_charTwo (G : InternalGrading R A ℤ) (q : ℤ)
    {n : ℕ} (x : Fin n → A) (a p : ℕ) : G.twistedTuple q x a p = x := by
  funext i
  by_cases hi : a ≤ i.val ∧ i.val < a + p
  · rw [G.twistedTuple_apply_of_mem_Ico q x a p i hi, koszulTwist_eq_id_of_charTwo,
      LinearMap.id_apply]
  · exact G.twistedTuple_apply_of_not_mem_Ico q x a p i hi

end TauCeti
