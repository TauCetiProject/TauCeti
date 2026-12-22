/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp
import TauCeti.LinearAlgebra.End.Centralizer.Basic
import TauCeti.RingTheory.Jacobson.FiniteType

/-!
# Multiplication by a generator of a field extension

Let `z` generate the field `F` as a `k`-algebra, and let `V` be an `F`-vector space. Multiplication
by `z` is a `k`-linear endomorphism of `V`. A `k`-subspace of `V` invariant under it is invariant
under all of `F`, so its invariant subspaces are the `F`-subspaces of `V`. When `V` is
finite-dimensional, its characteristic polynomial is a power of the minimal polynomial of `z`;
in particular multiplication by any `x` on a finite field extension `F / k` has characteristic
polynomial `minpoly k x ^ [F : k(x)]`.
Likewise a `k`-linear map commuting with multiplication by `z` is `F`-linear, so the `F`-linear
automorphisms of `V` are the `k`-linear automorphisms commuting with multiplication by `z`:
`GL_F(V)` is the centraliser of `z` in `GL_k(V)`.

## Main results

* `TauCeti.invtSubmoduleLsmulOrderIso`: the invariant subspaces of multiplication by `z` are the
  `F`-subspaces.
* `TauCeti.charpoly_lsmul_eq_minpoly_pow`: multiplication by `z` has characteristic polynomial
  `minpoly k z ^ dim_F V`.
* `TauCeti.charpoly_lmul_eq_minpoly_pow`: multiplication by `x` on a finite field extension
  `F / k` has characteristic polynomial `minpoly k x ^ [F : k(x)]`.
* `TauCeti.linearEquivEquivCommuteGenerator`: the `F`-linear automorphisms of `V` are the
  `k`-linear automorphisms commuting with multiplication by `z`.
-/

public section

open Module Polynomial

namespace TauCeti

variable {k F V : Type*} [CommSemiring k] [Semiring F] [Algebra k F] [AddCommMonoid V]
  [Module k V] [Module F V] [IsScalarTower k F V] {z : F}

variable (V) in
/-- If `z` generates `F` as a `k`-algebra, the `k`-subspaces of an `F`-vector space `V` that are
invariant under multiplication by `z` are the `F`-subspaces of `V`. -/
def invtSubmoduleLsmulOrderIso (hz : Algebra.adjoin k {z} = ⊤) :
    (Algebra.lsmul k k V z).invtSubmodule ≃o Submodule F V where
  toFun W :=
    { toAddSubmonoid := (W : Submodule k V).toAddSubmonoid
      smul_mem' c _ hx := (W : Submodule k V).smul_mem_of_mem_adjoin
        (by simpa using fun x hx ↦ (Module.End.mem_invtSubmodule _).1 W.prop hx)
        (hz ▸ Algebra.mem_top) hx }
  invFun U := ⟨U.restrictScalars k, (Module.End.mem_invtSubmodule _).2 fun _ hx ↦ U.smul_mem z hx⟩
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
  (rfl)

/-- The invariant subspace attached to an `F`-subspace `U` is `U` viewed as a `k`-subspace. -/
@[simp]
theorem coe_invtSubmoduleLsmulOrderIso_symm_apply (hz : Algebra.adjoin k {z} = ⊤)
    (U : Submodule F V) :
    ((invtSubmoduleLsmulOrderIso V hz).symm U : Submodule k V) = U.restrictScalars k :=
  (rfl)

variable (V) in
/-- If `z` generates `F` as a `k`-algebra, the `F`-linear automorphisms of an `F`-vector space `V`
are the `k`-linear automorphisms that commute with multiplication by `z`. -/
def linearEquivEquivCommuteGenerator (hz : Algebra.adjoin k {z} = ⊤) :
    (V ≃ₗ[F] V) ≃ {e : V ≃ₗ[k] V // ∀ x, e (z • x) = z • e x} where
  toFun e := ⟨e.restrictScalars k, fun x ↦ e.map_smul z x⟩
  invFun e :=
    { e.val with
      map_smul' c x := by
        -- `e` lies in the centraliser of multiplication by `z`, which consists of `F`-linear maps.
        have he : e.val.toLinearMap ∈ Subalgebra.centralizer k (Algebra.lsmul k k V '' {z}) := by
          rw [Set.image_singleton, Subalgebra.mem_centralizer_iff]
          rintro _ rfl
          exact LinearMap.ext fun x ↦ (e.property x).symm
        have h := (centralizerLsmulAlgEquivEnd {z} hz ⟨_, he⟩).map_smul c x
        rw [centralizerLsmulAlgEquivEnd_apply,
          centralizerLsmulAlgEquivEnd_apply] at h
        -- The goal is `h` with `e` written through `toFun` and `c` through `RingHom.id F`.
        exact h }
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

end TauCeti

namespace TauCeti

variable {k F V : Type*} [Field k] [Field F] [Algebra k F] [AddCommGroup V] [Module k V]
  [Module F V] [IsScalarTower k F V] {z : F}

/-- If `z` generates the field `F` as a `k`-algebra, multiplication by `z` on a finite-dimensional
`F`-vector space `V` has characteristic polynomial `minpoly k z ^ dim_F V`. -/
theorem charpoly_lsmul_eq_minpoly_pow [Module.Finite k V] (hz : Algebra.adjoin k {z} = ⊤) :
    (Algebra.lsmul k k V z).charpoly = minpoly k z ^ finrank F V := by
  have := finite_of_adjoin_singleton_eq_top hz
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
  have h_dim : finrank k F * j = finrank k F * finrank F V := by
    rw [Module.finrank_mul_finrank k F V, ← h_deg, mul_comm, ← natDegree_pow, ← hj,
      LinearMap.charpoly_natDegree]
  rw [hj, Nat.eq_of_mul_eq_mul_left finrank_pos h_dim]

open IntermediateField in
/-- Multiplication by `x` on a finite field extension `F / k` has characteristic polynomial
`minpoly k x ^ [F : k(x)]`: it is multiplication by the generator of `k(x)` on the `k(x)`-vector
space `F`. -/
theorem charpoly_lmul_eq_minpoly_pow [FiniteDimensional k F] (x : F) :
    (Algebra.lmul k F x).charpoly = minpoly k x ^ finrank k⟮x⟯ F := by
  have h := charpoly_lsmul_eq_minpoly_pow (V := F) (z := AdjoinSimple.gen k x)
    (by simpa using (adjoin.powerBasis (.of_finite k x)).adjoin_gen_eq_top)
  rwa [minpoly_gen] at h

end TauCeti
