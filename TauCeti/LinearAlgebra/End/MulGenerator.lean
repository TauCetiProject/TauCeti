/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp

/-!
# Multiplication by a generator of a field extension

Let `z` generate the field `F` as a `k`-algebra, and let `V` be an `F`-vector space. Multiplication
by `z` is a `k`-linear endomorphism of `V`. A `k`-subspace of `V` invariant under it is invariant
under all of `F`, so its invariant subspaces are the `F`-subspaces of `V`. When `V` is
finite-dimensional, its characteristic polynomial is a power of the minimal polynomial of `z`.
Likewise a `k`-linear map commuting with multiplication by `z` is `F`-linear, so the `F`-linear
automorphisms of `V` are the `k`-linear automorphisms commuting with multiplication by `z`:
`GL_F(V)` is the centraliser of `z` in `GL_k(V)`.

## Main results

* `Module.End.smul_mem_of_mem_invtSubmodule_lsmul`: a `k`-subspace invariant under multiplication
  by `z` is stable under multiplication by every element of `F`.
* `Module.End.invtSubmoduleLsmulOrderIso`: the invariant subspaces of multiplication by `z` are the
  `F`-subspaces.
* `Module.End.charpoly_lsmul_eq_minpoly_pow`: multiplication by `z` has characteristic polynomial
  `minpoly k z ^ dim_F V`.
* `LinearMap.map_smul_of_map_smul_generator`: a `k`-linear map commuting with multiplication by `z`
  commutes with multiplication by every element of `F`.
* `Module.End.linearEquivEquivCommuteGenerator`: the `F`-linear automorphisms of `V` are the
  `k`-linear automorphisms commuting with multiplication by `z`.
-/

public section

open Module Polynomial

namespace Module.End

variable {k F V : Type*} [CommSemiring k] [Semiring F] [Algebra k F] [AddCommMonoid V]
  [Module k V] [Module F V] [IsScalarTower k F V] {z : F}

/-- If `z` generates `F` as a `k`-algebra, a `k`-subspace of an `F`-vector space `V` that is
invariant under multiplication by `z` is stable under multiplication by every element of `F`. -/
theorem smul_mem_of_mem_invtSubmodule_lsmul (hz : Algebra.adjoin k {z} = ⊤) {W : Submodule k V}
    (hW : W ∈ (Algebra.lsmul k k V z).invtSubmodule) (c : F) {x : V} (hx : x ∈ W) :
    c • x ∈ W := by
  have hc : c ∈ Algebra.adjoin k {z} := hz ▸ Algebra.mem_top
  induction hc using Algebra.adjoin_induction generalizing x with
  | mem a ha =>
    rw [Set.mem_singleton_iff.1 ha]
    exact (mem_invtSubmodule _).1 hW hx
  | algebraMap r => simpa only [algebraMap_smul] using W.smul_mem r hx
  | add a b _ _ ha hb => simpa only [add_smul] using W.add_mem (ha hx) (hb hx)
  | mul a b _ _ ha hb => simpa only [mul_smul] using ha (hb hx)

variable (V) in
/-- If `z` generates `F` as a `k`-algebra, the `k`-subspaces of an `F`-vector space `V` that are
invariant under multiplication by `z` are the `F`-subspaces of `V`. -/
@[expose] def invtSubmoduleLsmulOrderIso (hz : Algebra.adjoin k {z} = ⊤) :
    (Algebra.lsmul k k V z).invtSubmodule ≃o Submodule F V where
  toFun W :=
    { toAddSubmonoid := (W : Submodule k V).toAddSubmonoid
      smul_mem' c _ hx := smul_mem_of_mem_invtSubmodule_lsmul hz W.prop c hx }
  invFun U := ⟨U.restrictScalars k, (mem_invtSubmodule _).2 fun _ hx ↦ U.smul_mem z hx⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The `F`-subspace attached to an invariant subspace has the same elements. -/
@[simp]
theorem mem_invtSubmoduleLsmulOrderIso (hz : Algebra.adjoin k {z} = ⊤)
    (W : (Algebra.lsmul k k V z).invtSubmodule) {x : V} :
    x ∈ invtSubmoduleLsmulOrderIso V hz W ↔ x ∈ (W : Submodule k V) :=
  Iff.rfl

/-- The `F`-subspace attached to an invariant subspace `W`, viewed as a `k`-subspace, is `W`. -/
@[simp]
theorem restrictScalars_invtSubmoduleLsmulOrderIso (hz : Algebra.adjoin k {z} = ⊤)
    (W : (Algebra.lsmul k k V z).invtSubmodule) :
    (invtSubmoduleLsmulOrderIso V hz W).restrictScalars k = W :=
  rfl

/-- The invariant subspace attached to an `F`-subspace `U` is `U` viewed as a `k`-subspace. -/
@[simp]
theorem coe_invtSubmoduleLsmulOrderIso_symm_apply (hz : Algebra.adjoin k {z} = ⊤)
    (U : Submodule F V) :
    ((invtSubmoduleLsmulOrderIso V hz).symm U : Submodule k V) = U.restrictScalars k :=
  rfl

end Module.End

namespace LinearMap

variable {k F V : Type*} [CommSemiring k] [Semiring F] [Algebra k F] [AddCommMonoid V]
  [Module k V] [Module F V] [IsScalarTower k F V] {z : F}

/-- If `z` generates `F` as a `k`-algebra, a `k`-linear map between `F`-modules that commutes
with multiplication by `z` commutes with multiplication by every element of `F`. -/
theorem map_smul_of_map_smul_generator {W : Type*} [AddCommMonoid W] [Module k W] [Module F W]
    [IsScalarTower k F W] (hz : Algebra.adjoin k {z} = ⊤) (f : V →ₗ[k] W)
    (hf : ∀ x, f (z • x) = z • f x) (c : F) (x : V) : f (c • x) = c • f x := by
  have hc : c ∈ Algebra.adjoin k {z} := hz ▸ Algebra.mem_top
  induction hc using Algebra.adjoin_induction generalizing x with
  | mem a ha => rw [Set.mem_singleton_iff.1 ha]; exact hf x
  | algebraMap r => simp only [algebraMap_smul, map_smul]
  | add a b _ _ ha hb => simp only [add_smul, map_add, ha, hb]
  | mul a b _ _ ha hb => simp only [mul_smul, ha, hb]

end LinearMap

namespace Module.End

variable {k F V : Type*} [CommSemiring k] [Semiring F] [Algebra k F] [AddCommMonoid V]
  [Module k V] [Module F V] [IsScalarTower k F V] {z : F}

variable (V) in
/-- If `z` generates `F` as a `k`-algebra, the `F`-linear automorphisms of an `F`-vector space `V`
are the `k`-linear automorphisms that commute with multiplication by `z`. -/
def linearEquivEquivCommuteGenerator (hz : Algebra.adjoin k {z} = ⊤) :
    (V ≃ₗ[F] V) ≃ {e : V ≃ₗ[k] V // ∀ x, e (z • x) = z • e x} where
  toFun e := ⟨e.restrictScalars k, fun x ↦ e.map_smul z x⟩
  invFun e :=
    { e.val with
      map_smul' := LinearMap.map_smul_of_map_smul_generator hz e.val.toLinearMap e.property }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `k`-linear automorphism attached to an `F`-linear automorphism `e` is `e` itself. -/
@[simp]
theorem coe_linearEquivEquivCommuteGenerator_apply (hz : Algebra.adjoin k {z} = ⊤)
    (e : V ≃ₗ[F] V) (x : V) :
    (linearEquivEquivCommuteGenerator V hz e : V ≃ₗ[k] V) x = e x :=
  (rfl)

/-- The `F`-linear automorphism attached to a `k`-linear automorphism `e` commuting with
multiplication by `z` is `e` itself. -/
@[simp]
theorem linearEquivEquivCommuteGenerator_symm_apply_apply (hz : Algebra.adjoin k {z} = ⊤)
    (e : {e : V ≃ₗ[k] V // ∀ x, e (z • x) = z • e x}) (x : V) :
    (linearEquivEquivCommuteGenerator V hz).symm e x = (e : V ≃ₗ[k] V) x :=
  (rfl)

end Module.End

namespace Module.End

variable {k F V : Type*} [Field k] [Field F] [Algebra k F] [AddCommGroup V] [Module k V]
  [Module F V] [IsScalarTower k F V] {z : F}

/-- If `z` generates the finite extension `F` of `k` as a `k`-algebra, multiplication by `z` on a
finite-dimensional `F`-vector space `V` has characteristic polynomial `minpoly k z ^ dim_F V`. -/
theorem charpoly_lsmul_eq_minpoly_pow [FiniteDimensional k F] [Module.Finite k V]
    (hz : Algebra.adjoin k {z} = ⊤) :
    (Algebra.lsmul k k V z).charpoly = minpoly k z ^ finrank F V := by
  have hz_int : IsIntegral k z := .of_finite k z
  -- `minpoly k z` kills multiplication by `z`, so the characteristic polynomial is a power of it.
  have h_aeval : aeval (Algebra.lsmul k k V z) (minpoly k z) = 0 := by
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨j, hj⟩ := LinearMap.exists_charpoly_eq_pow_of_isNilpotent_aeval _
    (minpoly.irreducible hz_int) (minpoly.monic hz_int) (h_aeval ▸ IsNilpotent.zero)
  -- Compare degrees: `j · [F : k] = dim_k V = [F : k] · dim_F V`.
  have h_deg : (minpoly k z).natDegree = finrank k F := by
    rw [← IntermediateField.adjoin.finrank hz_int,
      IntermediateField.adjoin_eq_top_of_algebra k {z} hz, IntermediateField.finrank_top']
  have h_dim : j * finrank k F = finrank k F * finrank F V := by
    rw [Module.finrank_mul_finrank k F V, ← h_deg, ← natDegree_pow, ← hj,
      LinearMap.charpoly_natDegree]
  rw [hj, Nat.eq_of_mul_eq_mul_left (finrank_pos (R := k) (M := F))
    (show finrank k F * j = finrank k F * finrank F V by rw [mul_comm]; exact h_dim)]

end Module.End
