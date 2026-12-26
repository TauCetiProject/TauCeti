/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# Rigidified lattices

Let `B → K` and `B → C` be maps of commutative rings, for instance `W(R) → W(R)[1/p]` and the
truncation `W(R) → W_h(R)` for a perfect ring `R` of characteristic `p`. A *rigidified lattice* is a
finite projective `B`-lattice `Λ` in `K^ι` together with a trivialization `C^ι ≃ C ⊗[B] Λ` of its
reduction over `C`.

The group `GL ι C` acts on the right on rigidified lattices by changing the trivialization, and
rigidified lattices with the same lattice differ by a unique element of `GL ι C`: where
rigidifications exist, they form a torsor.

A matrix over `K` whose columns lie in `Λ` and reduce to the images of the standard basis vectors is
a *lift* of the trivialization. A rigidified lattice is determined by its lattice and a lift, which
is how the constructions on rigidified lattices are compared.

## Main definitions

* `TauCeti.RigidifiedLattice B K C ι`: lattices in `K^ι` with a trivialization of their reduction
  over `C`.
* `TauCeti.RigidifiedLattice.IsLift`: the matrices over `K` lifting the trivialization.
* The right action of `GL ι C` on `TauCeti.RigidifiedLattice B K C ι`, as an action of the opposite
  group `(GL ι C)ᵐᵒᵖ`.

## Main results

* `TauCeti.RigidifiedLattice.existsUnique_op_smul_eq_iff`: two rigidified lattices have the same
  lattice exactly when a unique element of `GL ι C` carries one to the other.
* `TauCeti.RigidifiedLattice.exists_isLift`: lifts exist when `B → C` is surjective.
* `TauCeti.RigidifiedLattice.ext_of_triv_single`: a lattice and the values of the trivialization on
  the standard basis vectors determine a rigidified lattice.
* `TauCeti.RigidifiedLattice.ext_of_isLift`: a lattice and a lift determine the trivialization.
* `TauCeti.RigidifiedLattice.IsLift.op_smul`: the action of `GL ι C` on lifts.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open Matrix MulOpposite
open scoped TensorProduct

namespace TauCeti

/-- A *rigidified lattice*: a finite projective `B`-lattice in `K^ι` together with a trivialization
of its reduction over `C`. For `B = W(R)`, `K = W(R)[1/p]` and `C = W_h(R)`, with `R` perfect of
characteristic `p`, these are the lattices of the Witt vector affine Grassmannian of `GL_ι` with a
trivialization modulo `p ^ h`. -/
structure RigidifiedLattice (B K C ι : Type*) [CommRing B] [CommRing K] [CommRing C]
    [Algebra B K] [Algebra B C] where
  /-- The underlying lattice. -/
  lattice : ProjectiveLattice B K (ι → K)
  /-- The trivialization of the reduction `C ⊗[B] lattice` of the lattice. -/
  triv : (ι → C) ≃ₗ[C] C ⊗[B] lattice.toSubmodule

namespace RigidifiedLattice

variable {B K C ι : Type*} [CommRing B] [CommRing K] [CommRing C] [Algebra B K] [Algebra B C]

section Lift

variable [DecidableEq ι]

/-- A matrix `g` over `K` *lifts* the trivialization of a rigidified lattice `x` if its columns lie
in the lattice and their classes in the reduction of the lattice are the images of the standard
basis vectors under the trivialization. -/
def IsLift (x : RigidifiedLattice B K C ι) (g : Matrix ι ι K) : Prop :=
  ∀ j, ∃ h : g.col j ∈ x.lattice, x.triv (Pi.single j 1) = 1 ⊗ₜ ⟨g.col j, h⟩

variable {x y : RigidifiedLattice B K C ι} {g : Matrix ι ι K}

/-- Membership of the columns, and the values of the trivialization on the standard basis. -/
theorem isLift_iff : x.IsLift g ↔
    ∀ j, ∃ h : g.col j ∈ x.lattice, x.triv (Pi.single j 1) = 1 ⊗ₜ ⟨g.col j, h⟩ :=
  Iff.rfl

/-- The columns of a lift lie in the lattice. -/
theorem IsLift.col_mem (h : x.IsLift g) (j : ι) : g.col j ∈ x.lattice :=
  (h j).1

/-- The trivialization sends the `j`-th standard basis vector to the class of the `j`-th column of a
lift. -/
theorem IsLift.triv_single (h : x.IsLift g) (j : ι) :
    x.triv (Pi.single j 1) = 1 ⊗ₜ ⟨g.col j, h.col_mem j⟩ :=
  (h j).2

/-- A trivialization has a lift when `B → C` is surjective. -/
theorem exists_isLift (hC : Function.Surjective (algebraMap B C)) (x : RigidifiedLattice B K C ι) :
    ∃ g, x.IsLift g := by
  choose v hv using fun j ↦ TensorProduct.mk_surjective B x.lattice.toSubmodule C hC
    (x.triv (Pi.single j 1))
  exact ⟨Matrix.of fun i j ↦ (v j : ι → K) i, fun j ↦ ⟨(v j).property, (hv j).symm⟩⟩

/-- Two rigidified lattices with the same lattice are equal if their trivializations agree on the
standard basis vectors. -/
theorem ext_of_triv_single [Finite ι] (hxy : x.lattice = y.lattice)
    (h : ∀ j, (LinearEquiv.ofEq _ _ (congrArg ProjectiveLattice.toSubmodule hxy)).lTensor C
      (x.triv (Pi.single j 1)) = y.triv (Pi.single j 1)) : x = y := by
  obtain ⟨Λ, e⟩ := x
  obtain ⟨Λ', e'⟩ := y
  obtain rfl : Λ = Λ' := hxy
  congr 1
  refine LinearEquiv.toLinearMap_injective (LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_)
  simpa using h j

/-- Two rigidified lattices with the same lattice and a common lift of their trivializations are
equal. -/
theorem ext_of_isLift [Finite ι] (hxy : x.lattice = y.lattice) (hx : x.IsLift g) (hy : y.IsLift g) :
    x = y :=
  ext_of_triv_single hxy fun j ↦ by
    rw [hx.triv_single, hy.triv_single, LinearEquiv.lTensor_tmul]
    exact congrArg _ (Subtype.ext (LinearEquiv.coe_ofEq_apply _ _))

end Lift

section Action

variable [Fintype ι] [DecidableEq ι]

/-- Change of trivialization: `op γ • x` has the lattice of `x` and the trivialization
`v ↦ x.triv (γ *ᵥ v)`. -/
noncomputable instance : SMul (GL ι C)ᵐᵒᵖ (RigidifiedLattice B K C ι) where
  smul γ x := ⟨x.lattice, (LinearMap.GeneralLinearGroup.generalLinearEquiv C (ι → C)
    (GeneralLinearGroup.toLin γ.unop)).trans x.triv⟩

variable (γ : GL ι C) (x : RigidifiedLattice B K C ι)

/-- The change of trivialization on a rigidified lattice given by its components. -/
theorem op_smul_mk (Λ : ProjectiveLattice B K (ι → K)) (e : (ι → C) ≃ₗ[C] C ⊗[B] Λ.toSubmodule) :
    op γ • mk Λ e = mk Λ ((LinearMap.GeneralLinearGroup.generalLinearEquiv C (ι → C)
      (GeneralLinearGroup.toLin γ)).trans e) :=
  rfl

-- The proof is `(rfl)` rather than `rfl` so that `dsimp` does not use this lemma. Otherwise `simp`
-- would rewrite the type of `(op γ • x).triv`, and `triv_op_smul` would no longer apply.
/-- Changing the trivialization does not change the lattice. -/
@[simp]
theorem lattice_op_smul : (op γ • x).lattice = x.lattice :=
  (rfl)

/-- The trivialization of `op γ • x` is that of `x` precomposed with `γ`. -/
@[simp]
theorem triv_op_smul (v : ι → C) : (op γ • x).triv v = x.triv ((γ : Matrix ι ι C) *ᵥ v) :=
  rfl

/-- The group `GL ι C` acts on the right on rigidified lattices by changing the trivialization:
`op γ • x` has the lattice of `x` and the trivialization `v ↦ x.triv (γ *ᵥ v)`. -/
noncomputable instance : MulAction (GL ι C)ᵐᵒᵖ (RigidifiedLattice B K C ι) where
  one_smul x := by
    obtain ⟨Λ, e⟩ := x
    rw [← op_one, op_smul_mk]
    congr 1
    ext v
    simp
  mul_smul γ γ' x := by
    induction γ using MulOpposite.rec' with | _ γ
    induction γ' using MulOpposite.rec' with | _ γ'
    obtain ⟨Λ, e⟩ := x
    rw [← op_mul, op_smul_mk, op_smul_mk, op_smul_mk]
    congr 1
    ext v
    simp

variable {x} {y : RigidifiedLattice B K C ι} {γ}

/-- **Rigidifications of a lattice form a torsor.** Two rigidified lattices have the same lattice
exactly when a unique element of `GL ι C` carries one to the other. -/
theorem existsUnique_op_smul_eq_iff : (∃! γ : GL ι C, op γ • x = y) ↔ x.lattice = y.lattice := by
  constructor
  · rintro ⟨γ, rfl, -⟩
    exact (lattice_op_smul γ x).symm
  · obtain ⟨Λ, e⟩ := x
    obtain ⟨Λ', e'⟩ := y
    rintro (rfl : Λ = Λ')
    let γ : GL ι C := (Pi.basisFun C ι).toGL (e'.trans e.symm)
    have hγ (v : ι → C) : (γ : Matrix ι ι C) *ᵥ v = e.symm (e' v) :=
      Module.Basis.val_toGL_basisFun_mulVec _ v
    refine ⟨γ, ?_, fun δ hδ ↦ ?_⟩
    · beta_reduce
      rw [op_smul_mk]
      congr 1
      ext v
      simp [hγ]
    · refine Units.ext (mulVec_injective (funext fun v ↦ ?_))
      beta_reduce at hδ
      rw [op_smul_mk, mk.injEq, heq_eq_eq] at hδ
      have h : e ((δ : Matrix ι ι C) *ᵥ v) = e' v := by simp [← hδ.2]
      rw [hγ, ← h, e.symm_apply_apply]

/-- The action of `GL ι C` on rigidified lattices is free. -/
@[simp]
theorem op_smul_eq_op_smul_iff {γ' : GL ι C} : op γ • x = op γ' • x ↔ γ = γ' :=
  ⟨fun h ↦ (existsUnique_op_smul_eq_iff.mpr (lattice_op_smul γ' x).symm).unique h rfl,
    congrArg (op · • x)⟩

/-- If `g` lifts the trivialization of `x` and the matrix `M` over `B` reduces to `γ`, then `g * M`
lifts the trivialization of `op γ • x`. -/
theorem IsLift.op_smul {g : Matrix ι ι K} (hg : x.IsLift g) {M : Matrix ι ι B}
    (hM : M.map (algebraMap B C) = γ) : (op γ • x).IsLift (g * M.map (algebraMap B K)) := by
  obtain ⟨Λ, e⟩ := x
  rw [op_smul_mk]
  refine isLift_iff.mpr fun j ↦ ?_
  have hcol : (g * M.map (algebraMap B K)).col j =
      ((∑ i, M i j • ⟨g.col i, hg.col_mem i⟩ : Λ.toSubmodule) : ι → K) := by
    ext i
    simp [Matrix.mul_apply, Algebra.smul_def, mul_comm]
  have hmem : (g * M.map (algebraMap B K)).col j ∈ Λ := hcol ▸ Subtype.property _
  refine ⟨hmem, ?_⟩
  have hsum : (γ : Matrix ι ι C) *ᵥ Pi.single j 1 =
      ∑ i, algebraMap B C (M i j) • Pi.single i (1 : C) := by
    ext i
    simp [← hM, Pi.single_apply, Algebra.algebraMap_eq_smul_one]
  simp only [LinearEquiv.trans_apply, LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
    GeneralLinearGroup.coe_toLin, mulVecLin_apply]
  rw [hsum, map_sum, show (⟨_, hmem⟩ : Λ.toSubmodule) = _ from Subtype.ext hcol,
    TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hg.triv_single, algebraMap_smul, TensorProduct.tmul_smul]

end Action

end RigidifiedLattice

end TauCeti
