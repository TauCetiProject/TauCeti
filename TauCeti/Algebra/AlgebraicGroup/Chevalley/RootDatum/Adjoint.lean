/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.RootDatum.OfBasis
import TauCeti.Algebra.Lie.Chevalley.RootString
import TauCeti.Algebra.Lie.RestrictScalars
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-!
# The adjoint module of a root datum

Let `P` be a finite root pairing over `ℤ`, whose roots are enumerated by `s : Fin m ≃ ι`, with a
table `c` of Chevalley constants. The Chevalley Lie algebra acts on its rational extension by the
adjoint representation. With the integral Chevalley Lie algebra as the lattice this is a
realization, whose weights are `0` and the roots. Its weight lattice is the root lattice, which can
be smaller than the character lattice.

The `k`-th power of the operator of a root vector is divisible by `k!` on the integral Chevalley Lie
algebra (`RootPairing.ChevalleyLieAlgebra.exists_ad_root_pow_eq_factorial_smul`), so its divided
powers preserve the lattice.

## Main definitions

* `RootPairing.ChevalleyConstants.adjointLieHom`: the adjoint representation of the integral
  Chevalley Lie algebra on its rational extension, for every finite root pairing.
* `RootPairing.ChevalleyConstants.adjointRealization`: the adjoint module as a realization.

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

variable {m : ℕ} (s : Fin m ≃ ι) {r : ℕ} (bY : Basis (Fin r) ℤ Y)

/-- The basis of the rational Chevalley Lie algebra by the Cartan vectors of `bY` and the root
vectors. -/
noncomputable def adjointBasis : Basis (Fin (r + m)) ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) :=
  ((ChevalleyLieAlgebra.basis c bY).baseChange ℚ).reindex
    ((Equiv.sumCongr (Equiv.refl _) s.symm).trans finSumFinEquiv)

/-- The first vectors of the adjoint basis are the Cartan vectors of `bY`. -/
@[simp]
theorem adjointBasis_castAdd (a : Fin r) :
    c.adjointBasis s bY (Fin.castAdd m a) = 1 ⊗ₜ cartan c (bY a) := by
  simp [adjointBasis]

/-- The remaining vectors of the adjoint basis are the root vectors. -/
@[simp]
theorem adjointBasis_natAdd (a : Fin m) :
    c.adjointBasis s bY (Fin.natAdd r a) = 1 ⊗ₜ ChevalleyLieAlgebra.root c (s a) := by
  simp [adjointBasis]

/-- Every index of the adjoint basis belongs to a Cartan vector or to a root vector. -/
private theorem adjoint_cases (a : Fin (r + m)) :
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

/-- The powers of the adjoint representation on the pure tensors `1 ⊗ y`. -/
private theorem adjointLieHom_pow_apply_tmul (x y : ChevalleyLieAlgebra c) (k : ℕ) :
    (c.adjointLieHom x ^ k) (1 ⊗ₜ y) =
      1 ⊗ₜ (LieAlgebra.ad ℤ (ChevalleyLieAlgebra c) x ^ k) y := by
  have h : Function.Semiconj (fun z : ChevalleyLieAlgebra c ↦ (1 : ℚ) ⊗ₜ[ℤ] z)
      (LieAlgebra.ad ℤ (ChevalleyLieAlgebra c) x) (c.adjointLieHom x) :=
    fun z ↦ (c.adjointLieHom_apply_tmul x z).symm
  rw [pow_apply_eq_iterate, pow_apply_eq_iterate]
  exact (h.iterate_right k y).symm

/-- The divided powers of the root operators preserve the integral Chevalley Lie algebra. -/
theorem dividedPower_adjointLieHom_mem (i : ι) (k : ℕ) (a : Fin (r + m)) :
    Associative.dividedPower k (c.adjointLieHom (ChevalleyLieAlgebra.root c i))
      (c.adjointBasis s bY a) ∈ Submodule.span ℤ (Set.range (c.adjointBasis s bY)) := by
  have ha := Submodule.subset_span (R := ℤ) (Set.mem_range_self (f := c.adjointBasis s bY) a)
  rw [span_range_adjointBasis] at ha ⊢
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := ChevalleyLieAlgebra.exists_ad_root_pow_eq_factorial_smul c i k x
  refine ⟨y, ?_⟩
  rw [← hx, TensorProduct.mk_apply, TensorProduct.mk_apply, Associative.dividedPower_def,
    LinearMap.smul_apply, adjointLieHom_pow_apply_tmul, hy, TensorProduct.tmul_smul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero), one_smul]

end LieHom

section Realization

/- The module of a realization is in `Type`, so the roots and the cocharacters are too. -/
variable {ι Y : Type} {X : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants) {m : ℕ} (s : Fin m ≃ ι) {r : ℕ}
  (bY : Basis (Fin r) ℤ Y)

/-- **The adjoint module** of a finite root datum, with the integral Chevalley Lie algebra as its
lattice, as a realization. -/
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

/-- The basis of the adjoint module consists of the Cartan vectors of `bY` and the root
vectors. -/
@[simp]
theorem coe_adjointRealization_basis (a : Fin (r + m)) :
    ((c.adjointRealization s bY).basis a : (c.adjointRealization s bY).carrier) =
      c.adjointBasis s bY a :=
  Realization.coe_ofBasis_basis ..

/-- The weights of the adjoint module are zero on the Cartan vectors, and the roots. -/
@[simp]
theorem weight_adjointRealization (a : Fin (r + m)) :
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
