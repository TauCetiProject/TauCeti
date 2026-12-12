/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Steinberg.Values
public import TauCeti.RepresentationTheory.CharacterTable.GL2.Steinberg
import TauCeti.LinearAlgebra.Charpoly.Degree
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Semisimple

/-!
# The Steinberg character at elliptic elements

An endomorphism with irreducible characteristic polynomial has only two invariant subspaces.
Its Hall Möbius value is therefore `-1`, and the Steinberg character of the general linear
group in rank `n + 1` takes the value `(-1)^n` there.

In rank two the alternating sum over parabolics gives the character of the augmentation
representation on the projective line: the only cut gives the Borel and the empty cut gives
the whole group. Thus the elliptic value of that representation is also `-1`.
-/

public section

open Matrix

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k]

/-- The Hall Möbius function is `-1` at an endomorphism with irreducible characteristic
polynomial, since the interval of invariant subspaces contains just its two endpoints. -/
theorem moebius_ofEnd_of_irreducible_charpoly [Finite k] {V : Type*} [AddCommGroup V]
    [Module k V] [Module.Finite k V] (f : Module.End k V) (hf : Irreducible f.charpoly) :
    moebius (SimilarityClass.ofEnd f) = -1 := by
  classical
  rcases subsingleton_or_nontrivial V with h | h
  · exact (hf.not_isUnit (f.charpoly_eq_one_of_subsingleton ▸ isUnit_one)).elim
  let : Fintype f.invtSubmodule := Fintype.ofFinite _
  let : LocallyFiniteOrder f.invtSubmodule := Fintype.toLocallyFiniteOrder
  have hne : (⊥ : f.invtSubmodule) ≠ ⊤ := fun h ↦
    bot_ne_top (congrArg Subtype.val h : (⊥ : Submodule k V) = ⊤)
  have hI : Finset.Ico (⊥ : f.invtSubmodule) ⊤ = {⊥} := by
    ext W
    simp only [Finset.mem_Ico, bot_le, true_and, Finset.mem_singleton]
    refine ⟨fun hW ↦ ?_, fun hW ↦ hW ▸ lt_of_le_of_ne bot_le hne⟩
    by_contra h
    exact f.not_irreducible_charpoly_of_le_comap W.prop
      (fun e ↦ h (Subtype.ext e)) (fun e ↦ hW.ne (Subtype.ext e)) hf
  rw [f.moebius_ofEnd_eq_mu, IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hne, hI]
  simp

/-- The Steinberg class function in rank `n + 1` takes the value `(-1)^n` at an element
with irreducible characteristic polynomial. -/
theorem steinbergClassFunction_apply_of_irreducible_charpoly [Finite k] {n : ℕ}
    (g : GL (Fin (n + 1)) k) (hg : Irreducible g.val.charpoly) :
    (steinbergClassFunction (k := k) n).val g = (-1 : ℂ) ^ n := by
  rw [steinbergClassFunction_apply, moebius_ofEnd_of_irreducible_charpoly, pow_succ]
  · simp
  · simpa only [Matrix.toLin'_apply', Matrix.charpoly_mulVecLin] using hg

end TauCeti.HallAlgebra

namespace TauCeti

open HallAlgebra

variable {k : Type*} [Field k] [Fintype k]

/-- In rank two the Hall algebra's alternating sum over parabolics is the character of the
augmentation representation on the projective line. -/
theorem steinbergClassFunction_one_eq_ofFDRep_GL2Steinberg :
    steinbergClassFunction (k := k) 1 = ClassFunction.ofFDRep (GL2Steinberg k) := by
  classical
  have hcuts : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have htop : blockTriangularGroup k
      (fun i : Fin 2 ↦ ((∅ : Finset (Fin 1)).filter (·.castSucc < i)).card) = ⊤ := by
    apply top_unique
    intro g _
    apply mem_blockTriangularGroup_iff.mpr
    intro i j hij
    simp at hij
  have hB : blockTriangularGroup k
      (fun i : Fin 2 ↦ (({0} : Finset (Fin 1)).filter (·.castSucc < i)).card) = GL2Borel k := by
    have he : (fun i : Fin 2 ↦ (({0} : Finset (Fin 1)).filter (·.castSucc < i)).card) =
        fun i ↦ i.val := by decide
    rw [he]
    ext g
    exact mem_blockTriangularGroup_iff.trans UpperTriangularGroup.mem_iff.symm
  ext g
  rw [steinbergClassFunction_def, hcuts, Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [Finset.card_empty, Nat.sub_zero, pow_one,
    Finset.card_singleton, Nat.sub_self, pow_zero, one_smul, Submodule.coe_add, Pi.add_apply,
    Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, Subgroup.indClassFunction_apply,
    ClassFunction.ofFDRep_apply]
  rw [hB, htop]
  have hchar : (GL2BorelRep k 1 1).character = 1 := by
    funext b
    simp [character_GL2BorelRep]
  rw [Subgroup.indClassFun_top (fun _ _ ↦ rfl), ← hchar, Subgroup.indClassFun_ofFDRep_character,
    ← GL2PrincipalSeries_def, character_GL2PrincipalSeries_one_one_eq_one_add]
  change -1 * 1 + (1 + _) = _
  ring

/-- At a matrix whose characteristic polynomial is irreducible, the character of the
rank-two projective-line augmentation representation is `-1`. -/
theorem character_GL2Steinberg_of_irreducible_charpoly (g : GL (Fin 2) k)
    (hg : Irreducible g.val.charpoly) : (GL2Steinberg k).character g = -1 := by
  have h := steinbergClassFunction_apply_of_irreducible_charpoly (n := 1) g hg
  simpa only [steinbergClassFunction_one_eq_ofFDRep_GL2Steinberg, ClassFunction.ofFDRep_apply,
    pow_one] using h

end TauCeti
