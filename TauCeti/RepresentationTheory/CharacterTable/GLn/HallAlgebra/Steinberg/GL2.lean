/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Steinberg.Values
public import TauCeti.RepresentationTheory.CharacterTable.GL2.Steinberg
import TauCeti.Algebra.BigOperators.Finset.Powerset

/-!
# The rank-two Steinberg character over a finite field

`TauCeti.HallAlgebra.steinbergClassFunction_def` expresses the Hall-algebra class function
as an alternating sum over cut sets. In rank two the summands are induction from the Borel
and from the whole group. By `TauCeti.character_GL2PrincipalSeries_one_one_eq_one_add`, their
difference equals the character of the projective-line augmentation representation on all of
`GL₂` over a finite field.

The alternating parabolic induction formula is Carter, *Finite Groups of Lie Type* (1985), §6.4.
For the projective-line augmentation construction see Fulton and Harris, *Representation Theory:
A First Course* (1991), §5.2.
-/

public section

namespace TauCeti

open Matrix HallAlgebra

variable {k : Type*} [Field k] [Fintype k]

/-- Over a finite field the rank-two Hall-algebra Steinberg class function and the projective-line
augmentation character agree on every element of `GL₂`. -/
theorem steinbergClassFunction_one_eq_ofFDRep_GL2Steinberg :
    steinbergClassFunction (k := k) 1 = ClassFunction.ofFDRep (GL2Steinberg k) := by
  classical
  let P (s : Finset (Fin 1)) :=
    blockTriangularGroup k (fun i : Fin 2 ↦ (s.filter (·.castSucc < i)).card)
  have hfull : ({0} : Finset (Fin 1)) = Finset.univ := by decide
  have hB : P {0} = GL2Borel k := by
    rw [hfull]
    exact blockTriangularGroup_fullCuts k 1
  have hempty : P ∅ = ⊤ := by simp [P]
  ext g
  let f (s : Finset (Fin 1)) : ℂ := (P s).indClassFun 1 g
  have hcuts : (∑ s, (-1 : ℂ) ^ (1 - s.card) * f s) = f {0} - f ∅ := by
    have h := Finset.sum_powerset_insert_neg_one_pow_mul (s := (∅ : Finset (Fin 1)))
      (a := 0) (by simp) f
    rw [Finset.insert_empty, Finset.card_singleton, hfull, Finset.powerset_univ] at h
    simpa only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.sub_self,
      pow_zero, one_mul, Finset.insert_empty, hfull] using h
  have htop : (⊤ : Subgroup (GL (Fin 2) k)).indClassFun 1 g = (1 : ℂ) := by
    rw [Subgroup.indClassFun_top (fun _ _ ↦ rfl), Pi.one_apply]
  have hborel : (GL2Borel k).indClassFun 1 g = 1 + (GL2Steinberg k).character g := by
    rw [← character_GL2BorelRep_one_one k, Subgroup.indClassFun_ofFDRep_character,
      ← GL2PrincipalSeries_def, character_GL2PrincipalSeries_one_one_eq_one_add]
  rw [steinbergClassFunction_def]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
    smul_eq_mul, Subgroup.indClassFunction_apply, ClassFunction.ofFDRep_apply]
  -- Fold the trivial character induced from `P s`, evaluated at `g`, into `f s` to match `hcuts`.
  change (∑ s, (-1 : ℂ) ^ (1 - s.card) * f s) = _
  rw [hcuts]
  -- Unfold `f` to expose `P {0}` and `P ∅` for the Borel and whole-group rewrites.
  change (P {0}).indClassFun 1 g - (P ∅).indClassFun 1 g = _
  rw [hB, hempty, htop, hborel]
  ring

-- The all-rank elliptic formula agrees through the character comparison at rank two.
example (g : GL (Fin 2) k) (hg : Irreducible g.val.charpoly) :
    (GL2Steinberg k).character g = -1 := by
  have h := g.steinbergClassFunction_apply_of_irreducible_charpoly hg
  rw [steinbergClassFunction_one_eq_ofFDRep_GL2Steinberg, ClassFunction.ofFDRep_apply] at h
  simpa only [pow_one] using h

end TauCeti
