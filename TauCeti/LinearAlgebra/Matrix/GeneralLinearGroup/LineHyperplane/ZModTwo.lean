/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LineHyperplane
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.Finiteness
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.GroupAction.SubMulAction
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Fixed points and hyperplanes over the field of two elements

Each projective point has a unique nonzero representative. For any invertible binary
matrix, the number of fixed points and the number of fixed hyperplanes both equal
the number of nonzero vectors in its fixed space.
-/

public section

open Matrix MulAction Pointwise Module

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over the field of two elements, stabilizing a coordinate line is fixing its basis vector. -/
theorem lineStabilizer_zmod_two (i : n) :
    lineStabilizer (ZMod 2) i =
      stabilizer (GL n (ZMod 2)) (Pi.single i 1 : n → ZMod 2) := by
  ext g
  rw [lineStabilizer_def, mem_stabilizer_iff, mem_stabilizer_iff]
  refine Submodule.smul_span_singleton_eq_iff.trans ?_
  refine ⟨?_, fun h ↦ ⟨1, by simpa using h⟩⟩
  rintro ⟨c, hc⟩
  rcases ZMod.eq_zero_or_eq_one c with rfl | rfl
  · rw [zero_smul] at hc
    exact ((smul_ne_zero_iff_ne g).mpr (Pi.single_ne_zero_iff.mpr one_ne_zero) hc).elim
  · rwa [one_smul] at hc

/-- The projective permutation character over the binary field counts the nonzero vectors
in the fixed space. -/
theorem natCard_fixedBy_quotient_lineStabilizer_zmod_two (i : n) (g : GL n (ZMod 2)) :
    Nat.card (fixedBy (GL n (ZMod 2) ⧸ lineStabilizer (ZMod 2) i) g) =
      2 ^ finrank (ZMod 2) (LinearMap.ker ((g : Matrix n n (ZMod 2)).mulVecLin - 1)) - 1 := by
  let V := n → ZMod 2
  let P := Units.nonZeroSubMul (Matrix n n (ZMod 2)) V
  let e : P := ⟨Pi.single i 1, Units.mem_nonZeroSubMul.mpr
    (Pi.single_ne_zero_iff.mpr one_ne_zero)⟩
  let S := LinearMap.ker ((g : Matrix n n (ZMod 2)).mulVecLin - 1)
  rw [lineStabilizer_zmod_two, ← SubMulAction.stabilizer_of_subMul e,
    natCard_fixedBy_quotient_stabilizer]
  have hcard : Nat.card S = 2 ^ finrank (ZMod 2) S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
  have hn : Nat.card ((S : Set V) \ {0} : Set V) = Nat.card S - 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem S.zero_mem,
      ← Nat.card_coe_set_eq]
    rfl
  have hfix (v : n → ZMod 2) : v ∈ S ↔ g • v = v := by
    dsimp only [S]
    rw [Module.End.mem_ker_sub_one_iff, Matrix.mulVecLin_apply, Units.smul_def,
      Matrix.smul_eq_mulVec]
  rw [← hcard, ← hn]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.val, ?_, x.val.property⟩
      invFun := fun x ↦ ⟨⟨x.val, x.property.2⟩, ?_⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  · exact (hfix _).mpr (congrArg Subtype.val (mem_fixedBy.mp x.property))
  · exact mem_fixedBy.mpr (Subtype.ext ((hfix _).mp x.property.1))

/-- The number of fixed hyperplanes over the binary field equals the number of nonzero
fixed vectors. -/
theorem natCard_fixedBy_quotient_hyperplaneStabilizer_zmod_two (i : n) (g : GL n (ZMod 2)) :
    Nat.card (fixedBy (GL n (ZMod 2) ⧸ hyperplaneStabilizer (ZMod 2) i) g) =
      2 ^ finrank (ZMod 2) (LinearMap.ker ((g : Matrix n n (ZMod 2)).mulVecLin - 1)) - 1 := by
  have ha := almostConjugate_lineStabilizer_hyperplaneStabilizer (K := ZMod 2) i
  rw [← Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq.mp ha g,
    natCard_fixedBy_quotient_lineStabilizer_zmod_two]

end TauCeti
