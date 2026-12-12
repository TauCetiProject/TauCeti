/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Steinberg.Values
public import TauCeti.RepresentationTheory.CharacterTable.GL2.Steinberg
import TauCeti.Algebra.BigOperators.Fin

/-!
# The rank-two Steinberg character over a finite field

`TauCeti.HallAlgebra.steinbergClassFunction_def` expresses the Hall-algebra class function
as an alternating sum over cut sets. In rank two the summands are induction from the Borel
and from the whole group. By `TauCeti.character_GL2PrincipalSeries_one_one_eq_one_add`, their
difference equals the character of the projective-line augmentation representation on all of
`GL₂` over a finite field.
-/

public section

namespace TauCeti

open Matrix HallAlgebra

variable {k : Type*} [Field k] [Fintype k]

/-- Over a finite field the rank-two Hall-algebra Steinberg class function agrees on every
matrix with the character of the augmentation representation on the projective line. -/
theorem steinbergClassFunction_one_eq_ofFDRep_GL2Steinberg :
    steinbergClassFunction (k := k) 1 = ClassFunction.ofFDRep (GL2Steinberg k) := by
  classical
  have hB : blockTriangularGroup k
      (fun i : Fin 2 ↦ (({0} : Finset (Fin 1)).filter (·.castSucc < i)).card) = GL2Borel k := by
    apply blockTriangularGroup_eq_upperTriangularGroup_of_strictMono
    have he : (fun i : Fin 2 ↦ (({0} : Finset (Fin 1)).filter (·.castSucc < i)).card) =
        fun i ↦ i.val := by decide
    rw [he]
    exact fun _ _ hij ↦ Fin.lt_def.mp hij
  have hempty : blockTriangularGroup k
      (fun i : Fin 2 ↦ ((∅ : Finset (Fin 1)).filter (·.castSucc < i)).card) = ⊤ := by
    simp
  have hcuts (f : Finset (Fin 1) → ClassFunction ℂ (GL (Fin 2) k)) :
      ∑ s, f s = f ∅ + f {0} := by
    have : Subsingleton (Finset (Fin (0 : Fin 1).val)) :=
      inferInstanceAs (Subsingleton (Finset (Fin 0)))
    rw [Fin.sum_univ_finset_eq_add_sum_insert_max, Fin.sum_univ_one, Fintype.sum_subsingleton _ ∅]
    rfl
  ext g
  have htop : (⊤ : Subgroup (GL (Fin 2) k)).indClassFun 1 g = (1 : ℂ) := by
    rw [Subgroup.indClassFun_top (fun _ _ ↦ rfl), Pi.one_apply]
  have hborel : (GL2Borel k).indClassFun 1 g = 1 + (GL2Steinberg k).character g := by
    rw [← character_GL2BorelRep_one_one k, Subgroup.indClassFun_ofFDRep_character,
      ← GL2PrincipalSeries_def, character_GL2PrincipalSeries_one_one_eq_one_add]
  rw [steinbergClassFunction_def, hcuts]
  simp only [Finset.card_empty, Nat.sub_zero, pow_one, Finset.card_singleton, Nat.sub_self,
    pow_zero, one_smul, Submodule.coe_add, Pi.add_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, Subgroup.indClassFunction_apply, ClassFunction.ofFDRep_apply]
  rw [hempty, hB, htop, hborel]
  ring

end TauCeti
