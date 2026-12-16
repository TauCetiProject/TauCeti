/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Basic

/-!
# Tensor-length grading of relative quadratic algebras

The base has length zero and the generators have length one. A defining relation
has length two, so it vanishes in the direct sum of the homogeneous pieces.
The quotient universal property then supplies the inverse to summing the pieces.
-/

public section

noncomputable section

open MulOpposite
open scoped DirectSum

namespace TauCeti.RelativeQuadraticAlgebra

variable {k S V : Type*} [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  (R : Relations k S V)

local notation "Q" => RelativeQuadraticAlgebra R

/-- Expressions of a fixed tensor length in the relative quadratic quotient.
Base elements contribute zero to the length and generators contribute one. -/
inductive HasLength : ℕ → Q → Prop
  | base (s : S) : HasLength 0 (base R s)
  | gen (v : V) : HasLength 1 (ι R v)
  | zero (n : ℕ) : HasLength n 0
  | add {n x y} : HasLength n x → HasLength n y → HasLength n (x + y)
  | smul {n x} (c : k) : HasLength n x → HasLength n (c • x)
  | mul {m n x y} : HasLength m x → HasLength n y → HasLength (m + n) (x * y)

/-- The homogeneous component of tensor length `n`. -/
def lengthPiece (n : ℕ) : Submodule k Q where
  carrier := {x | HasLength R n x}
  zero_mem' := .zero _
  add_mem' := .add
  smul_mem' c _ := .smul c

/-- Membership in a length component is witnessed by an expression of that length. -/
theorem mem_lengthPiece (n : ℕ) (x : Q) : x ∈ lengthPiece R n ↔ HasLength R n x :=
  Iff.rfl

/-- The image of the base lies in length zero. -/
theorem base_mem_lengthPiece_zero (s : S) : base R s ∈ lengthPiece R 0 :=
  (mem_lengthPiece R 0 _).2 (.base s)

/-- The image of a generator lies in length one. -/
theorem ι_mem_lengthPiece_one (v : V) : ι R v ∈ lengthPiece R 1 :=
  (mem_lengthPiece R 1 _).2 (.gen v)

/-- A product of two generators has length two. -/
@[simp]
theorem ι_mul_ι_mem_lengthPiece_two (x y : V) : ι R x * ι R y ∈ lengthPiece R 2 :=
  (mem_lengthPiece R 2 _).2 (.mul (.gen x) (.gen y))

/-- Multiplication adds the tensor lengths of homogeneous elements. -/
instance : SetLike.GradedMonoid (lengthPiece R) where
  one_mem := by
    simpa only [map_one] using base_mem_lengthPiece_zero R (1 : S)
  mul_mem _ _ _ _ hx hy := HasLength.mul hx hy

-- The scalar case generalizes the calculation in the unpublished DGAInfinity-11.2-Koszulity
-- formalisation by The Tau Ceti contributors, version 7, patch 29 (SymmetricQuadraticGrading).
/-- Over a scalar base, the length-`n` piece is the `n`-th power of the generator range. -/
theorem lengthPiece_eq_pow_range_ι [Module kᵐᵒᵖ V] [IsScalarTower k kᵐᵒᵖ V]
    (R : Relations k k V) (n : ℕ) :
    lengthPiece R n = LinearMap.range (ι R) ^ n := by
  have hbase (a : k) : base R a = algebraMap k (RelativeQuadraticAlgebra R) a := by
    simpa only [Algebra.algebraMap_self_apply] using (base R).commutes a
  apply le_antisymm
  · intro x hx
    rw [mem_lengthPiece] at hx
    induction hx with
    | base a =>
      rw [pow_zero, hbase]
      exact Submodule.algebraMap_mem a
    | gen v => simpa only [pow_one] using LinearMap.mem_range_self (ι R) v
    | zero n => exact Submodule.zero_mem _
    | add _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
    | smul a _ ih => exact Submodule.smul_mem _ a ih
    | mul _ _ ihx ihy =>
      rw [pow_add]
      exact Submodule.mul_mem_mul ihx ihy
  · induction n with
    | zero =>
      rw [pow_zero]
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hx
      simpa only [hbase] using base_mem_lengthPiece_zero R a
    | succ n ih =>
      rw [pow_succ]
      refine Submodule.mul_le.mpr ?_
      rintro x hx _ ⟨v, rfl⟩
      exact SetLike.mul_mem_graded (ih hx) (ι_mem_lengthPiece_one R v)

/-- Under an algebra homomorphism, the scalar length-`n` piece maps to the `n`-th power of the
range of the transported generator map. -/
theorem map_lengthPiece_eq_pow_range [Module kᵐᵒᵖ V] [IsScalarTower k kᵐᵒᵖ V]
    {A : Type*} [Semiring A] [Algebra k A] (P : Relations k k V)
    (e : RelativeQuadraticAlgebra P →ₐ[k] A) (n : ℕ) :
    (lengthPiece P n).map e.toLinearMap = LinearMap.range (e.toLinearMap.comp (ι P)) ^ n := by
  rw [lengthPiece_eq_pow_range_ι]
  simpa only [LinearMap.range_comp] using
    Submodule.map_pow (LinearMap.range (ι P)) e n

local notation "L" => fun n ↦ Subtype (fun x ↦ x ∈ lengthPiece R n)
local notation "G" => ⨁ n, lengthPiece R n

private def baseTag : S →ₐ[k] G :=
  { (DirectSum.ofZeroRingHom L).comp
      ((base R).toRingHom.codRestrict (SetLike.GradeZero.subsemiring (lengthPiece R))
        (base_mem_lengthPiece_zero R)) with
    commutes' c := by
      rw [DirectSum.algebraMap_apply]
      exact congrArg (DirectSum.of L 0) (Subtype.ext ((base R).commutes c)) }

private theorem baseTag_apply (s : S) :
    baseTag R s = DirectSum.of L 0 ⟨base R s, base_mem_lengthPiece_zero R s⟩ := by
  rfl

private def genTag : V →ₗ[k] G :=
  (DirectSum.lof k ℕ L 1).comp ((ι R).codRestrict (lengthPiece R 1) (ι_mem_lengthPiece_one R))

private theorem genTag_apply (v : V) :
    genTag R v = DirectSum.of L 1 ⟨ι R v, ι_mem_lengthPiece_one R v⟩ := by
  rw [genTag, LinearMap.comp_apply, DirectSum.lof_eq_of]
  exact congrArg (DirectSum.of L 1) (Subtype.ext (LinearMap.codRestrict_apply _ _ _))

private theorem tagLeft (s : S) (v : V) : genTag R (s • v) = baseTag R s * genTag R v := by
  rw [genTag_apply, baseTag_apply, genTag_apply, DirectSum.of_mul_of]
  exact congrArg (DirectSum.of L 1) (Subtype.ext (ι_smul R s v))

private theorem tagRight (s : S) (v : V) : genTag R (op s • v) = genTag R v * baseTag R s := by
  rw [genTag_apply, genTag_apply, baseTag_apply, DirectSum.of_mul_of]
  exact congrArg (DirectSum.of L 1) (Subtype.ext (ι_op_smul R s v))

private theorem eval₂_tag (z : BalancedTensorProduct k S V V) :
    ∃ h : eval₂ (base R) (ι R) (ι_smul R) (ι_op_smul R) z ∈ lengthPiece R 2,
      eval₂ (baseTag R) (genTag R) (tagLeft R) (tagRight R) z = DirectSum.of L 2 ⟨_, h⟩ := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x y =>
    refine ⟨?_, ?_⟩
    · rw [eval₂_tmul]
      exact ι_mul_ι_mem_lengthPiece_two R x y
    · rw [eval₂_tmul, genTag_apply, genTag_apply, DirectSum.of_mul_of]
      exact congrArg (DirectSum.of L 2) (Subtype.ext (eval₂_tmul ..).symm)
  | ha x y hx hy =>
    obtain ⟨hx, ex⟩ := hx
    obtain ⟨hy, ey⟩ := hy
    refine ⟨by rw [map_add]; exact (lengthPiece R 2).add_mem hx hy, ?_⟩
    rw [map_add, ex, ey, ← map_add]
    exact congrArg (DirectSum.of L 2) (Subtype.ext (map_add _ _ _).symm)

/-- Evaluation of the balanced tensor square lies in length two. -/
theorem eval₂_base_ι_mem_lengthPiece_two (z : BalancedTensorProduct k S V V) :
    eval₂ (base R) (ι R) (ι_smul R) (ι_op_smul R) z ∈ lengthPiece R 2 := by
  obtain ⟨h, _⟩ := eval₂_tag R z
  exact h

/-- Decompose an element of the relative quadratic quotient into its tensor-length components. -/
private def decomposeLength : Q →ₐ[k] G := by
  refine lift (A := G) R (baseTag R) (genTag R) (tagLeft R) (tagRight R) fun z hz ↦ ?_
  obtain ⟨_, htag⟩ := eval₂_tag R z
  have hzero := eval₂_base_ι_eq_zero R hz
  rw [htag]
  exact (congrArg (DirectSum.of L 2) (Subtype.ext hzero : _ = (0 : L 2))).trans (map_zero _)

/-- The decomposition places a base element entirely in the length-zero summand. -/
@[simp]
private theorem decomposeLength_base (s : S) :
    decomposeLength R (base R s) = DirectSum.of L 0 ⟨base R s, base_mem_lengthPiece_zero R s⟩ := by
  rw [decomposeLength, lift_base, baseTag_apply]

/-- The decomposition places a generator entirely in the length-one summand. -/
@[simp]
private theorem decomposeLength_ι (v : V) :
    decomposeLength R (ι R v) = DirectSum.of L 1 ⟨ι R v, ι_mem_lengthPiece_one R v⟩ := by
  rw [decomposeLength, lift_ι, genTag_apply]

/-- The decomposition puts a homogeneous element in its own length summand. -/
private theorem decomposeLength_of_mem {n : ℕ} {x : Q} (hx : x ∈ lengthPiece R n) :
    decomposeLength R x = DirectSum.of L n ⟨x, hx⟩ := by
  have h := (mem_lengthPiece R n x).1 hx
  -- The subtype is independent of the proof of component membership.
  change decomposeLength R x = DirectSum.of L n ⟨x, (mem_lengthPiece R n x).2 h⟩
  clear hx
  induction h with
  | base s => exact decomposeLength_base R s
  | gen v => exact decomposeLength_ι R v
  | zero n =>
    -- The zero of the length component is the subtype of the ambient zero.
    change decomposeLength R 0 = DirectSum.of L n 0
    simp
  | add _ _ ihx ihy =>
    rw [map_add, ihx, ihy, ← map_add]
    exact congrArg (DirectSum.of L _) (Subtype.ext (Submodule.coe_add ..))
  | smul c _ ih =>
    rw [map_smul, ih, ← DirectSum.of_smul]
    exact congrArg (DirectSum.of L _) (Subtype.ext (Submodule.coe_smul ..))
  | mul _ _ ihx ihy =>
    rw [map_mul, ihx, ihy, DirectSum.of_mul_of]
    exact congrArg (DirectSum.of L _) (Subtype.ext (SetLike.coe_gMul ..))

/-- The natural-number grading on a relative quadratic quotient by tensor length. -/
@[no_expose] instance lengthGrading : GradedAlgebra (lengthPiece R) :=
  GradedAlgebra.ofAlgHom _ (decomposeLength R)
    (hom_ext R (fun s ↦ by simp) (fun v ↦ by simp))
    (fun _ x ↦ decomposeLength_of_mem R x.property)

end TauCeti.RelativeQuadraticAlgebra
