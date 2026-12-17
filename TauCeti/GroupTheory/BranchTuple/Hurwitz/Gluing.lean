/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BranchTuple.Hurwitz.Fiber
public import TauCeti.GroupTheory.SpecificGroups.Braid.Block
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Algebraic gluing of Hurwitz fibres

Concatenating branch tuples models gluing marked covers. Independent braids act on the two
blocks through `BraidGroup.blockSum`. A fixed prefix gives an equivariant map along
`BraidGroup.shiftHom`, which supplies the gluing maps used for stabilization; for a constant
block this equivariant map is `TauCeti.HurwitzFiber.glueHom`. Concatenation
preserves the class condition, and a full-monodromy suffix still generates the group after
any prefix is added. `TauCeti.HurwitzFiber.product_glue` computes the ordered boundary product
after a constant block is added. The underlying concatenation identities for ordered products
and generated subgroups, `TauCeti.BranchTuple.product_append` and
`TauCeti.BranchTuple.generated_append`, are in `TauCeti.GroupTheory.BranchTuple.Basic`.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), §2.6.
-/

public section

namespace TauCeti

open BraidGroup

variable {G : Type*} [Group G] {m n : ℕ}

namespace BranchTuple

/-- A Hurwitz move in the right block leaves the prefix unchanged. -/
private theorem hurwitzMove_append (t : BranchTuple m G) (s : BranchTuple n G) (i : Fin (n - 1)) :
    hurwitzMove (⟨m + i, by have := i.isLt; omega⟩ : Fin (m + n - 1)) (Fin.append t s) =
      Fin.append t (hurwitzMove i s) := by
  have h₀ : strand (⟨m + i, by have := i.isLt; omega⟩ : Fin (m + n - 1)) =
      Fin.natAdd m (strand i) := Fin.ext (by simp)
  have h₁ : strandSucc (⟨m + i, by have := i.isLt; omega⟩ : Fin (m + n - 1)) =
      Fin.natAdd m (strandSucc i) := Fin.ext (by simp; omega)
  simp only [hurwitzMove_eq_update, h₀, h₁, Fin.append_right, Fin.update_append_natAdd]

/-- Concatenation with an arbitrary fixed prefix intertwines the suffix braid action with the
block inclusion. -/
theorem hurwitzAction_shift (t : BranchTuple m G) (s : BranchTuple n G) (b : BraidGroup n) :
    hurwitzAction (shiftHom m n b) (Fin.append t s) = Fin.append t (hurwitzAction b s) := by
  symm
  apply apply_hurwitzAction_of_apply_hurwitzMove
    (hurwitzAction.comp (shiftHom m n))
  intro i u
  rw [MonoidHom.comp_apply, shiftHom_sigma, hurwitzAction_sigma, hurwitzMove_append]

private theorem hurwitzMove_append_left (t : BranchTuple m G) (s : BranchTuple n G)
    (i : Fin (m - 1)) :
    hurwitzMove (⟨i, by have := i.isLt; omega⟩ : Fin (m + n - 1)) (Fin.append t s) =
      Fin.append (hurwitzMove i t) s := by
  have h₀ : strand (⟨i, by have := i.isLt; omega⟩ : Fin (m + n - 1)) =
      Fin.castAdd n (strand i) := Fin.ext (by simp)
  have h₁ : strandSucc (⟨i, by have := i.isLt; omega⟩ : Fin (m + n - 1)) =
      Fin.castAdd n (strandSucc i) := Fin.ext (by simp)
  simp only [hurwitzMove_eq_update, h₀, h₁, Fin.append_left, Fin.update_append_castAdd]

/-- Acting on the prefix uses the inclusion on the first block of strands. -/
theorem hurwitzAction_castAddHom (t : BranchTuple m G) (s : BranchTuple n G)
    (b : BraidGroup m) :
    hurwitzAction (castAddHom m n b) (Fin.append t s) = Fin.append (hurwitzAction b t) s := by
  symm
  apply apply_hurwitzAction_of_apply_hurwitzMove
    (hurwitzAction.comp (castAddHom m n)) (F := fun u ↦ Fin.append u s)
  intro i u
  rw [MonoidHom.comp_apply, castAddHom_sigma, hurwitzAction_sigma, hurwitzMove_append_left]

/-- Independent braids on the two blocks act on their concatenation through the block sum. -/
theorem hurwitzAction_blockSum (t : BranchTuple m G) (s : BranchTuple n G)
    (b : BraidGroup m) (d : BraidGroup n) :
    hurwitzAction (blockSum m n (b, d)) (Fin.append t s) =
      Fin.append (hurwitzAction b t) (hurwitzAction d s) := by
  rw [blockSum_apply, map_mul, Equiv.Perm.mul_apply, hurwitzAction_shift,
    hurwitzAction_castAddHom]

end BranchTuple

namespace HurwitzFiber

open BranchTuple

variable {c : ConjClasses G} {prefixFull full : Bool}

/-- Prepend a tuple in the same conjugacy class to a fibre point. The generation condition is
inherited from the suffix alone. -/
def prepend (t : HurwitzFiber c prefixFull m) (s : HurwitzFiber c full n) :
    HurwitzFiber c full (m + n) where
  tuple := Fin.append t.tuple s.tuple
  mem := Fin.addCases (by simpa using t.mem) (by simpa using s.mem)
  gen h := by simp [s.gen h]

/-- Concatenation on fibres is concatenation of the underlying tuples. -/
@[simp]
theorem prepend_tuple (t : HurwitzFiber c prefixFull m) (s : HurwitzFiber c full n) :
    (prepend t s).tuple = Fin.append t.tuple s.tuple := (rfl)

/-- The suffix action on fibre concatenation is carried by the right block inclusion. -/
theorem prepend_smul (t : HurwitzFiber c prefixFull m) (s : HurwitzFiber c full n)
    (b : BraidGroup n) : prepend t (b • s) = shiftHom m n b • prepend t s := by
  apply tuple_injective
  simp only [prepend_tuple, tuple_smul, hurwitzAction_shift]

/-- Fibre concatenation commutes with simultaneous conjugation of both inputs. -/
theorem prepend_conjAct_smul (x : ConjAct G) (t : HurwitzFiber c prefixFull m)
    (s : HurwitzFiber c full n) : prepend (x • t) (x • s) = x • prepend t s := by
  apply tuple_injective
  simp only [prepend_tuple, tuple_conjAct_smul, conjAct_smul_eq, smul_eq_comp, Fin.comp_append]

/-- Independent actions on the two fibre points act on their concatenation via the block sum. -/
theorem prepend_blockSum_smul (t : HurwitzFiber c prefixFull m) (s : HurwitzFiber c full n)
    (b : BraidGroup m) (d : BraidGroup n) :
    prepend (b • t) (d • s) = blockSum m n (b, d) • prepend t s := by
  apply tuple_injective
  simp only [prepend_tuple, tuple_smul, hurwitzAction_blockSum]

/-- Prepending an arbitrary marked tuple, equivariant for braids on the suffix. -/
def prependHom (t : HurwitzFiber c prefixFull m) :
    HurwitzFiber c full n →ₑ[shiftHom m n] HurwitzFiber c full (m + n) where
  toFun := prepend t
  map_smul' b s := prepend_smul t s b

@[simp]
theorem prependHom_apply (t : HurwitzFiber c prefixFull m)
    (s : HurwitzFiber c full n) : prependHom t s = prepend t s :=
  (rfl)

/-- Concatenation of fibre points is concatenation of their class-valued tuples. -/
@[simp]
theorem equivFunCarrier_prepend (t : HurwitzFiber c false m) (s : HurwitzFiber c false n) :
    equivFunCarrier (prepend t s) = Fin.append (equivFunCarrier t) (equivFunCarrier s) := by
  apply Subtype.val_injective.comp_left
  simpa only [Function.comp_def, coe_equivFunCarrier_apply, prepend_tuple] using
    (Fin.comp_append Subtype.val (equivFunCarrier t) (equivFunCarrier s)).symm

/-- Prepend a constant block of `m` elements of the conjugacy class. -/
def glue (m : ℕ) (g : c.carrier) (s : HurwitzFiber c full n) : HurwitzFiber c full (m + n) :=
  prepend ⟨fun _ ↦ g, fun _ ↦ g.property, Bool.false_ne_true.elim⟩ s

/-- The tuple obtained by constant-block gluing. -/
@[simp]
theorem glue_tuple (g : c.carrier) (s : HurwitzFiber c full n) :
    (glue m g s).tuple = Fin.append (fun _ ↦ (g : G)) s.tuple := (rfl)

/-- Constant-block gluing in class-valued coordinates. -/
@[simp]
theorem equivFunCarrier_glue (g : c.carrier) (s : HurwitzFiber c false n) :
    equivFunCarrier (glue m g s) =
      Fin.append (fun _ : Fin m ↦ g) (equivFunCarrier s) := by
  rw [glue, equivFunCarrier_prepend]
  congr 1
  exact funext fun i ↦ Subtype.ext (coe_equivFunCarrier_apply _ i)

/-- Constant-block gluing is equivariant for suffix braids. -/
theorem glue_smul (g : c.carrier) (s : HurwitzFiber c full n) (b : BraidGroup n) :
    glue m g (b • s) = shiftHom m n b • glue m g s := by
  exact prepend_smul _ s b

/-- Gluing the constant block `(g, …, g)` of length `m` on the left, as a map of fibres
equivariant along the block inclusion `TauCeti.BraidGroup.shiftHom m n`. -/
def glueHom (m : ℕ) (g : c.carrier) :
    HurwitzFiber c full n →ₑ[shiftHom m n] HurwitzFiber c full (m + n) where
  toFun := glue m g
  map_smul' b s := glue_smul g s b

/-- The equivariant gluing map is `TauCeti.HurwitzFiber.glue`. -/
@[simp]
theorem glueHom_apply (g : c.carrier) (s : HurwitzFiber c full n) :
    glueHom m g s = glue m g s :=
  (rfl)

/-- Constant-block gluing transports conjugation of the suffix by conjugating the prefix back. -/
theorem glue_conjAct_smul (h : G) (g : c.carrier) (s : HurwitzFiber c full n) :
    glue m g (ConjAct.toConjAct h • s) = ConjAct.toConjAct h •
      glue m ⟨h⁻¹ * (g : G) * h, ConjClasses.conj_inv_mem_carrier g.property h⟩ s := by
  apply tuple_injective
  simp only [glue_tuple, tuple_conjAct_smul, conjAct_smul_eq, smul_eq_comp, Fin.comp_append]
  congr 1
  funext i
  simp only [Function.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    ConjAct.ofConjAct_toConjAct]
  simp [← mul_assoc]

/-- A constant block multiplies the boundary on the left by the corresponding power. -/
theorem product_glue (g : c.carrier) (s : HurwitzFiber c full n) :
    product (glue m g s).tuple = (g : G) ^ m * product s.tuple := by
  simp

end HurwitzFiber

end TauCeti
