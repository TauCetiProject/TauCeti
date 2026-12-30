/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Borcherds.Basic
public import TauCeti.Algebra.Vertex.SkewSymmetry
public import Mathlib.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Semisimple.CentralCharacter

/-!
# The center of a formal vertex algebra

The center consists of states killed by all nonnegative products. Its multiplication is the
negative-one product and translation is a derivation. It acts faithfully on all states by the
negative-one product, and this action commutes with all modes
(`TauCeti.FormalVertexAxioms.centerToEnd`). The vertex algebra is thus a module over its center, and
this action has values in the center of the algebra of the endomorphisms commuting with it
(`TauCeti.FormalVertexAxioms.centerEndHom`). The finite-sum proofs follow the
commutative vertex algebra arguments in Fedor K. Popov and Leonardo Rastelli's Lean_VOA,
`VOA/Core/Commutativity.lean`, revision faedf8eb9e3fe275d3ac09e645aac694e496e965.
The native statements retain the arbitrary commutative scalar ring and use unique divisibility
only for the state-level Borcherds and skew identities. No CFT positivity is required.
-/

public section
noncomputable section

open scoped VertexOperator
open Finset VertexOperator

namespace TauCeti.FormalVertexAxioms

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable (A : FormalVertexAxioms R V)

/-- States annihilated by every nonnegative mode of every state. -/
def center : Submodule R V :=
  ⨅ (a : V) (n : ℤ) (_ : 0 ≤ n), LinearMap.ker ((A.field a)[[n]])

/-- Membership in the center is the vanishing of all nonnegative products. -/
@[simp]
theorem mem_center (v : V) :
    v ∈ A.center ↔ ∀ (a : V) (n : ℤ), 0 ≤ n → ((A.field a)[[n]]) v = 0 := by
  simp [center, Submodule.mem_iInf]

/-- The vacuum belongs to the center. -/
theorem vacuum_mem_center : A.vacuum ∈ A.center := by
  rw [mem_center]
  exact A.ncoeff_field_apply_vacuum_of_nonneg

/-- Translation preserves the center. -/
theorem translation_mem_center {v : V} (hv : v ∈ A.center) :
    A.translation v ∈ A.center := by
  rw [mem_center] at hv ⊢
  intro a n hn
  rw [A.ncoeff_field_apply_translation, hv a n hn, map_zero, zero_add]
  by_cases h : n = 0
  · simp [h]
  · rw [hv a (n - 1) (by omega), smul_zero]

variable [HasUniqueDiv V]

/-- A central state's nonnegative products vanish on every state, by skew symmetry. -/
theorem ncoeff_field_eq_zero_of_mem_center {v : V} (hv : v ∈ A.center) (n : ℤ)
    (hn : 0 ≤ n) : (A.field v)[[n]] = 0 := by
  ext a
  have h := A.ncoeff_field_apply_eq_sum_ncoeff_field_apply_vacuum v a n 0
    (fun k hk ↦ (A.mem_center v).mp hv a k (by omega))
  simpa using h

/-- Every mode of a central state commutes with every state mode. -/
theorem lie_ncoeff_field_eq_zero_of_mem_center {v : V} (hv : v ∈ A.center)
    (a : V) (m n : ℤ) : ⁅(A.field a)[[m]], (A.field v)[[n]]⁆ = 0 := by
  simpa using A.lie_ncoeff_field_eq_sum a v m n (N := 0)
    (fun j _ ↦ (A.mem_center v).mp hv a j (Int.natCast_nonneg j))

/-- The negative-one product of two central states is central. -/
theorem ncoeff_neg_one_field_apply_mem_center {u v : V} (hu : u ∈ A.center)
    (hv : v ∈ A.center) : ((A.field u)[[-1]]) v ∈ A.center := by
  rw [mem_center]
  intro a n hn
  have h := LinearMap.congr_fun (A.lie_ncoeff_field_eq_zero_of_mem_center hu a n (-1)) v
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    (A.mem_center v).mp hv a n hn, map_zero, sub_zero, LinearMap.zero_apply] at h
  exact h

/-- The negative-one product is commutative on the center. -/
theorem ncoeff_neg_one_field_apply_comm {u v : V} (hu : u ∈ A.center) :
    ((A.field u)[[-1]]) v = ((A.field v)[[-1]]) u := by
  have h := A.ncoeff_field_apply_eq_sum_ncoeff_field_apply_vacuum u v (-1) 1
    (fun k hk ↦ (A.mem_center u).mp hu v k (by omega))
  simpa using h

/-- The negative-one product is associative when its rightmost state is central. -/
theorem ncoeff_neg_one_field_apply_assoc (u v : V) {w : V} (hw : w ∈ A.center) :
    ((A.field (((A.field u)[[-1]]) v))[[-1]]) w =
      ((A.field u)[[-1]]) (((A.field v)[[-1]]) w) := by
  have h := A.ncoeff_field_ncoeff_apply_apply_eq_sum u v w (-1) (-1) (K := 1)
    (fun j _ ↦ (A.mem_center w).mp hw u j (Int.natCast_nonneg j))
    (fun j hj ↦ (A.mem_center w).mp hw v (-1 + j) (by omega))
  simpa [(A.mem_center w).mp hw u 0 (by omega)] using h

/-- Multiplication on the existing center subtype is the negative-one product. -/
instance : Mul A.center where
  mul u v := ⟨((A.field u)[[-1]]) v, A.ncoeff_neg_one_field_apply_mem_center u.property v.property⟩

/-- The multiplicative unit is the vacuum. -/
instance : One A.center where
  one := ⟨A.vacuum, A.vacuum_mem_center⟩

/-- Center multiplication has the expected underlying state. The `simp` normal form of the product
uses the action of the center instead, see
`TauCeti.FormalVertexAxioms.coe_center_mul_eq_centerToEnd_apply`. -/
theorem coe_center_mul (u v : A.center) :
    ((u * v : A.center) : V) = ((A.field u)[[-1]]) v :=
  (rfl)

omit [HasUniqueDiv V] in
/-- The unit of the center is the vacuum. -/
@[simp]
theorem coe_center_one : ((1 : A.center) : V) = A.vacuum :=
  (rfl)

/-- The center is a commutative ring for the negative-one product. -/
instance : CommRing A.center where
  __ := (inferInstance : AddCommGroup A.center)
  __ := (inferInstance : Mul A.center)
  __ := (inferInstance : One A.center)
  mul_assoc u v w := Subtype.ext (A.ncoeff_neg_one_field_apply_assoc u v w.property)
  one_mul v := Subtype.ext (by simp [coe_center_mul])
  mul_one v := Subtype.ext (by simp [coe_center_mul])
  mul_comm u v := Subtype.ext (A.ncoeff_neg_one_field_apply_comm u.property)
  left_distrib u v w := Subtype.ext (by simp [coe_center_mul])
  right_distrib u v w := Subtype.ext (by simp [coe_center_mul])
  zero_mul v := Subtype.ext (by simp [coe_center_mul])
  mul_zero v := Subtype.ext (by simp [coe_center_mul])
  npow := npowRec

/-- The center is an algebra over the original scalar ring. -/
instance : Algebra R A.center :=
  Algebra.ofModule
    (fun r u v ↦ Subtype.ext (by simp [coe_center_mul]))
    (fun r u v ↦ Subtype.ext (by simp [coe_center_mul]))

/-- Scalar multiplication of the vacuum is the scalar embedding into the center. -/
@[simp]
theorem coe_algebraMap_center (r : R) :
    ((algebraMap R A.center r : A.center) : V) = r • A.vacuum := by
  simp only [Algebra.algebraMap_eq_smul_one, Submodule.coe_smul, coe_center_one]

/-- **The center acts on the states**: the homomorphism from the commutative algebra of central
states to the endomorphisms of `V` which sends `u` to the operator `v ↦ u₍₋₁₎ v`. -/
def centerToEnd : A.center →ₐ[R] Module.End R V :=
  AlgHom.ofLinearMap
    { toFun u := (A.field u)[[-1]]
      map_add' u v := by simp
      map_smul' r u := by simp }
    (by simp) fun u v ↦ LinearMap.ext fun w ↦ by
      have huv := A.ncoeff_neg_one_field_apply_comm (v := w) (u * v).property
      have hv := A.ncoeff_neg_one_field_apply_comm (v := w) v.property
      have hc := LinearMap.congr_fun (sub_eq_zero.1 <| (Ring.lie_def _ _).symm.trans <|
        A.lie_ncoeff_field_eq_zero_of_mem_center u.property w (-1) (-1)) v
      rw [coe_center_mul] at huv
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coe_center_mul, mul_apply_eq_comp] at hc ⊢
      rw [huv, hc, hv]

/-- A central state `u` acts by `v ↦ u₍₋₁₎ v`. -/
theorem centerToEnd_apply (u : A.center) : A.centerToEnd u = (A.field u)[[-1]] :=
  (rfl)

/-- The action of the center on central states is the multiplication of the center. -/
@[simp]
theorem coe_center_mul_eq_centerToEnd_apply (u v : A.center) :
    ((u * v : A.center) : V) = A.centerToEnd u v := by
  rw [coe_center_mul, centerToEnd_apply]

/-- A central state is recovered from its action on the vacuum. -/
@[simp]
theorem centerToEnd_apply_vacuum (u : A.center) : A.centerToEnd u A.vacuum = u := by
  rw [centerToEnd_apply, A.ncoeff_neg_one_field_apply_vacuum]

/-- The center acts faithfully. -/
theorem centerToEnd_injective : Function.Injective A.centerToEnd := fun u v h ↦ Subtype.ext <| by
  rw [← A.centerToEnd_apply_vacuum u, h, A.centerToEnd_apply_vacuum]

/-- The action of a central state commutes with every mode. -/
theorem commute_ncoeff_field_centerToEnd (a : V) (n : ℤ) (u : A.center) :
    Commute ((A.field a)[[n]]) (A.centerToEnd u) := by
  rw [centerToEnd_apply, commute_iff_lie_eq]
  exact A.lie_ncoeff_field_eq_zero_of_mem_center u.property a n (-1)

/-! ### The vertex algebra as a module over its center -/

omit [HasUniqueDiv V] in
/-- A central state `z` acts on the vertex algebra by its negative-one mode `z₍₋₁₎`. -/
instance : SMul A.center V where
  smul z v := ((A.field z)[[-1]]) v

omit [HasUniqueDiv V] in
/-- A central state acts on the vertex algebra by its negative-one mode. -/
theorem center_smul_def (z : A.center) (v : V) : z • v = ((A.field z)[[-1]]) v :=
  (rfl)

/-- A formal vertex algebra is a module over its center, a central state `z` acting by its
negative-one mode `z₍₋₁₎`. On the center itself this is multiplication. -/
instance : Module A.center V where
  one_smul v := by simp [center_smul_def]
  mul_smul z w v := by
    simp only [center_smul_def, ← centerToEnd_apply, map_mul, mul_apply_eq_comp]
  smul_zero z := by simp [center_smul_def]
  smul_add z v w := by simp [center_smul_def]
  add_smul z w v := by simp [center_smul_def]
  zero_smul v := by simp [center_smul_def]

/-- The module structure over the center is the action `TauCeti.FormalVertexAxioms.centerToEnd`. -/
theorem center_smul_eq_centerToEnd_apply (z : A.center) (v : V) : z • v = A.centerToEnd z v := by
  rw [center_smul_def, centerToEnd_apply]

omit [HasUniqueDiv V] in
/-- On the vacuum a central state acts by creating itself. -/
@[simp]
theorem center_smul_vacuum (z : A.center) : z • A.vacuum = z := by
  rw [center_smul_def, A.ncoeff_neg_one_field_apply_vacuum]

/-- The action of the center on itself is its multiplication, so the inclusion of the center is a
homomorphism of modules over it. -/
@[simp]
theorem center_smul_coe (z w : A.center) : z • (w : V) = (z * w : A.center) := by
  rw [center_smul_def, coe_center_mul]

/-- The action of the center is compatible with the scalars. -/
instance : IsScalarTower R A.center V where
  smul_assoc r z v := by simp [center_smul_def]

/-- The action of the center, with values in the center of the algebra of the endomorphisms of the
vertex algebra that commute with it. -/
def centerEndHom : A.center →ₐ[R] Subalgebra.center R (Module.End A.center V) :=
  (centerToCenterEnd R A.center V).comp (Subalgebra.centerEquivSelf R A.center).symm

/-- The endomorphism attached to a central state is its action. -/
@[simp]
theorem coe_centerEndHom_apply (z : A.center) (v : V) :
    (A.centerEndHom z : Module.End A.center V) v = z • v := by
  rw [centerEndHom, AlgHom.comp_apply, coe_centerToCenterEnd_apply,
    TauCeti.centerToEnd_apply, AlgEquiv.coe_toAlgHom, Subalgebra.coe_centerEquivSelf_symm_apply]

/-- The action of a central state `z` and an endomorphism `φ` of the vertex algebra over its center
differ by an endomorphism that kills the vacuum exactly when `φ|0⟩ = z`. -/
theorem centerEndHom_sub_mem_torsionOf_vacuum_iff {z : A.center} {φ : Module.End A.center V} :
    (A.centerEndHom z : Module.End A.center V) - φ ∈
        Ideal.torsionOf (Module.End A.center V) V A.vacuum ↔ φ A.vacuum = z := by
  rw [Ideal.mem_torsionOf_iff, Module.End.smul_def, LinearMap.sub_apply, coe_centerEndHom_apply,
    center_smul_vacuum, sub_eq_zero, eq_comm]

/-- The action of a central state kills the vacuum exactly when the state is zero. -/
theorem centerEndHom_mem_torsionOf_vacuum_iff {z : A.center} :
    (A.centerEndHom z : Module.End A.center V) ∈
        Ideal.torsionOf (Module.End A.center V) V A.vacuum ↔ z = 0 := by
  have h := A.centerEndHom_sub_mem_torsionOf_vacuum_iff (z := z) (φ := 0)
  rwa [sub_zero, LinearMap.zero_apply, eq_comm, ZeroMemClass.coe_eq_zero] at h

/-- The canonical derivation on the commutative center algebra is translation. -/
def centerDerivation : Derivation R A.center A.center where
  toLinearMap := A.translation.restrict fun _ hv ↦ A.translation_mem_center hv
  map_one_eq_zero' := Subtype.ext A.translation_vacuum
  leibniz' u v := by
    simp only [smul_eq_mul, mul_comm v]
    apply Subtype.ext
    simpa only [LinearMap.restrict_apply, coe_center_mul, Submodule.coe_add, add_comm]
      using A.translation_ncoeff_apply u v (-1)

/-- The center derivation acts by the original translation on underlying states. -/
@[simp]
theorem coe_centerDerivation_apply (v : A.center) :
    (A.centerDerivation v : V) = A.translation v :=
  (rfl)

end TauCeti.FormalVertexAxioms
