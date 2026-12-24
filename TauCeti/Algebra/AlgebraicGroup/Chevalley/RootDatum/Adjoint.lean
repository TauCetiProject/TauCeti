/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.RootDatum.OfBasis
import TauCeti.Algebra.Lie.RestrictScalars
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.LinearAlgebra.RootSystem.TwoRoots

/-!
# The adjoint module of a root datum with two roots

Let `P` be a root pairing over `ℤ` with exactly two roots `±α`, enumerated by `s : Fin 2 ≃ ι`, with
a table `c` of Chevalley constants. The Chevalley Lie algebra acts on its rational extension by the
adjoint representation. With the integral Chevalley Lie algebra as the lattice this is a
realization, whose weights are `0` and `±α`. Its weight lattice is the root lattice, which can be
smaller than the character lattice.

The square of the operator of a root vector is divisible by two and its cube is zero, so its divided
powers preserve the lattice.

## Main definitions

* `RootPairing.ChevalleyConstants.adjointLieHom`: the adjoint representation of the integral
  Chevalley Lie algebra on its rational extension, for every finite root pairing.
* `RootPairing.ChevalleyConstants.adjointRealization`: the adjoint module of a datum with two roots
  as a realization.

## Main results

* `RootPairing.ChevalleyConstants.mem_adjointRealization_lattice`: the lattice of the adjoint module
  is the integral Chevalley Lie algebra.
* `RootPairing.ChevalleyConstants.weightLattice_adjointRealization`: the weight lattice is the root
  lattice.
* `RootPairing.ChevalleyConstants.exists_toLinearMap_weight_adjointRealization_ne_zero`: every
  coroot has a nonzero pairing with some weight.
-/

public section

open Module TauCeti TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace RootPairing.ChevalleyConstants

open ChevalleyLieAlgebra (cartan)

attribute [local instance 100] LieRing.ofAssociativeRing

section LieHom

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants)

/-- The adjoint representation of the integral Chevalley Lie algebra on its rational extension. -/
noncomputable def adjointLieHom :
    ChevalleyLieAlgebra c →ₗ⁅ℤ⁆ Module.End ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) :=
  ((LieAlgebra.ad ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) : _ →ₗ⁅ℚ⁆ _).restrictScalars ℤ).comp
    (TauCeti.LieAlgebra.includeRight ℤ (ChevalleyLieAlgebra c) ℚ)

/-- The adjoint representation on the pure tensors `1 ⊗ y`. -/
@[simp]
theorem adjointLieHom_apply_tmul (x y : ChevalleyLieAlgebra c) :
    c.adjointLieHom x (1 ⊗ₜ y) = 1 ⊗ₜ ⁅x, y⁆ := by
  rw [adjointLieHom]
  simp

variable (s : Fin 2 ≃ ι) {r : ℕ} (bY : Basis (Fin r) ℤ Y)

/-- The basis of the rational Chevalley Lie algebra by the Cartan vectors of `bY` and the two root
vectors. -/
noncomputable def adjointBasis : Basis (Fin (r + 2)) ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) :=
  ((ChevalleyLieAlgebra.basis c bY).baseChange ℚ).reindex
    ((Equiv.sumCongr (Equiv.refl _) s.symm).trans finSumFinEquiv)

/-- The first vectors of the adjoint basis are the Cartan vectors of `bY`. -/
@[simp]
theorem adjointBasis_castAdd (a : Fin r) :
    c.adjointBasis s bY (Fin.castAdd 2 a) = 1 ⊗ₜ cartan c (bY a) := by
  simp [adjointBasis]

/-- The last two vectors of the adjoint basis are the root vectors. -/
@[simp]
theorem adjointBasis_natAdd (a : Fin 2) :
    c.adjointBasis s bY (Fin.natAdd r a) = 1 ⊗ₜ ChevalleyLieAlgebra.root c (s a) := by
  simp [adjointBasis]

/-- Every index of the adjoint basis belongs to a Cartan vector or to a root vector. -/
private theorem adjoint_cases (a : Fin (r + 2)) :
    (∃ y, c.adjointBasis s bY a = 1 ⊗ₜ cartan c y ∧
      Fin.append (0 : Fin r → X) (P.root ∘ s) a = 0) ∨
      ∃ i, c.adjointBasis s bY a = 1 ⊗ₜ ChevalleyLieAlgebra.root c i ∧
        Fin.append (0 : Fin r → X) (P.root ∘ s) a = P.root i := by
  refine Fin.addCases (fun a ↦ .inl ⟨bY a, ?_, ?_⟩) (fun a ↦ .inr ⟨s a, ?_, ?_⟩) a <;> simp

/-- The integral span of the adjoint basis is the integral Chevalley Lie algebra: it consists of the
pure tensors `1 ⊗ x`. -/
theorem span_range_adjointBasis :
    Submodule.span ℤ (Set.range (c.adjointBasis s bY)) =
      LinearMap.range (TensorProduct.mk ℤ ℚ (ChevalleyLieAlgebra c) 1) := by
  rw [adjointBasis, Basis.range_reindex, ← Basis.range_mk_one_eq_span]

include s in
/-- For a Cartan vector or a root vector `x`, the double bracket `⁅e i, ⁅e i, x⁆⁆` with the root
vector `e i` is twice an integral multiple of `e i`. -/
private theorem exists_root_lie_root_lie (i : ι) (x : ChevalleyLieAlgebra c)
    (hx : (∃ y, x = cartan c y) ∨ ∃ j, x = ChevalleyLieAlgebra.root c j) :
    ∃ n : ℤ, ⁅ChevalleyLieAlgebra.root c i, ⁅ChevalleyLieAlgebra.root c i, x⁆⁆ =
      (2 : ℤ) • n • ChevalleyLieAlgebra.root c i := by
  obtain ⟨y, rfl⟩ | ⟨j, rfl⟩ := hx
  · exact ⟨0, by simp⟩
  · rcases P.eq_or_eq_reflectionPerm_of_equiv_fin_two s i j with rfl | rfl
    · exact ⟨0, by rw [lie_self, lie_zero, zero_smul, smul_zero]⟩
    · refine ⟨-1, ?_⟩
      rw [ChevalleyLieAlgebra.root_lie_root_reflectionPerm, ChevalleyLieAlgebra.root_lie_cartan,
        P.root_coroot_two]
      simp

/-- The divided powers of the root operators preserve the integral Chevalley Lie algebra. -/
theorem dividedPower_adjointLieHom_mem (i : ι) (k : ℕ) (a : Fin (r + 2)) :
    Associative.dividedPower k (c.adjointLieHom (ChevalleyLieAlgebra.root c i))
      (c.adjointBasis s bY a) ∈ Submodule.span ℤ (Set.range (c.adjointBasis s bY)) := by
  obtain ⟨x, hx, hx'⟩ : ∃ x, c.adjointBasis s bY a = 1 ⊗ₜ x ∧
      ((∃ y, x = cartan c y) ∨ ∃ j, x = ChevalleyLieAlgebra.root c j) := by
    obtain ⟨z, h, -⟩ | ⟨i, h, -⟩ := adjoint_cases c s bY a
    exacts [⟨_, h, .inl ⟨z, rfl⟩⟩, ⟨_, h, .inr ⟨i, rfl⟩⟩]
  obtain ⟨n, hn⟩ := exists_root_lie_root_lie c s i x hx'
  have h2 : (c.adjointLieHom (ChevalleyLieAlgebra.root c i) ^ 2) (1 ⊗ₜ x) =
      (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (n • ChevalleyLieAlgebra.root c i)) := by
    rw [pow_two, _root_.mul_apply_eq_comp, adjointLieHom_apply_tmul, adjointLieHom_apply_tmul, hn,
      TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ]
    norm_num
  rw [hx, span_range_adjointBasis]
  match k with
  | 0 => simp
  | 1 =>
    rw [Associative.dividedPower_one, adjointLieHom_apply_tmul]
    exact ⟨_, rfl⟩
  | 2 =>
    rw [Associative.dividedPower_def, LinearMap.smul_apply, h2, smul_smul]
    exact ⟨n • ChevalleyLieAlgebra.root c i, by simp⟩
  | k + 3 =>
    have h3 : (c.adjointLieHom (ChevalleyLieAlgebra.root c i) ^ 3) (1 ⊗ₜ x) = 0 := by
      rw [pow_succ' _ 2]
      simp [h2, adjointLieHom_apply_tmul]
    simp [Associative.dividedPower_def, pow_add, h3]

end LieHom

section Realization

/- The module of a realization is in `Type`, so the roots and the cocharacters are too. -/
variable {ι Y : Type} {X : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants) (s : Fin 2 ≃ ι) {r : ℕ}
  (bY : Basis (Fin r) ℤ Y)

/-- **The adjoint module** of a datum with two roots `±α`, with the integral Chevalley Lie algebra
as its lattice, as a realization. -/
@[expose] noncomputable def adjointRealization : Realization c bY :=
  .ofBasis bY c.adjointLieHom (c.adjointBasis s bY) (Fin.append 0 (P.root ∘ s))
    (fun y a ↦ by
      obtain ⟨z, h, h'⟩ | ⟨i, h, h'⟩ := adjoint_cases c s bY a
      · rw [h, h', adjointLieHom_apply_tmul]; simp
      · rw [h, h', adjointLieHom_apply_tmul]; simp)
    (dividedPower_adjointLieHom_mem c s bY)

/-- The Chevalley Lie algebra acts on the adjoint module by the adjoint representation. -/
theorem adjointRealization_representation_ι (x : ChevalleyLieAlgebra c) :
    (c.adjointRealization s bY).representation
      (_root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] x)) = c.adjointLieHom x :=
  Realization.ofBasis_representation_ι ..

/-- **The lattice of the adjoint module** is the integral Chevalley Lie algebra: it consists of the
pure tensors `1 ⊗ x`. -/
@[simp]
theorem mem_adjointRealization_lattice {w : ℚ ⊗[ℤ] ChevalleyLieAlgebra c} :
    w ∈ (c.adjointRealization s bY).lattice ↔ ∃ x : ChevalleyLieAlgebra c, 1 ⊗ₜ x = w :=
  (Realization.mem_ofBasis_lattice ..).trans <| by
    rw [span_range_adjointBasis, LinearMap.mem_range]
    simp only [TensorProduct.mk_apply]

/-- The basis of the adjoint module consists of the Cartan vectors of `bY` and the two root
vectors. -/
@[simp]
theorem coe_adjointRealization_basis (a : Fin (r + 2)) :
    ((c.adjointRealization s bY).basis a : (c.adjointRealization s bY).carrier) =
      c.adjointBasis s bY a :=
  Realization.coe_ofBasis_basis ..

/-- The weights of the adjoint module are zero on the Cartan vectors, and the two roots. -/
@[simp]
theorem weight_adjointRealization (a : Fin (r + 2)) :
    (c.adjointRealization s bY).weight a = Fin.append (0 : Fin r → X) (P.root ∘ s) a :=
  Realization.ofBasis_weight ..

/-- The weight lattice of the adjoint module is the root lattice. -/
@[simp]
theorem weightLattice_adjointRealization :
    (c.adjointRealization s bY).weightLattice = Submodule.span ℤ (Set.range P.root) := by
  refine (Realization.weightLattice_ofBasis ..).trans ?_
  have h : Submodule.span ℤ (Set.range (0 : Fin r → X)) = ⊥ :=
    Submodule.span_eq_bot.2 (Set.forall_mem_range.2 fun _ ↦ rfl)
  rw [Submodule.span_range_fin_append, h, bot_sup_eq, EquivLike.range_comp]

/-- Every coroot has a nonzero pairing with a weight of the adjoint module, namely with its root.
So the root subgroups on the adjoint module are closed subgroup schemes. -/
theorem exists_toLinearMap_weight_adjointRealization_ne_zero (i : ι) :
    ∃ a, P.toLinearMap ((c.adjointRealization s bY).weight a) (P.coroot i) ≠ 0 := by
  refine ⟨Fin.natAdd r (s.symm i), ?_⟩
  have h : (c.adjointRealization s bY).weight (Fin.natAdd r (s.symm i)) = P.root i :=
    (weight_adjointRealization ..).trans (by simp)
  rw [h, P.root_coroot_two]
  exact two_ne_zero

end Realization

end RootPairing.ChevalleyConstants
