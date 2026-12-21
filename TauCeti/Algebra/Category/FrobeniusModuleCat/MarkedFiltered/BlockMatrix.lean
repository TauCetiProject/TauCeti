/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.MarkedFiltered.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.LeadingBlocks
public import TauCeti.LinearAlgebra.Matrix.LDU
public import TauCeti.LinearAlgebra.ExtendByZero

import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Block-matrix models for marked filtered Frobenius modules

When each graded piece `P i` carries a finite basis `b i` indexed by `α i` over a commutative
ring `S` with a shift, marked filtered modules with graded tuple `P` correspond to block upper
triangular matrices over `Σ i, α i` whose diagonal blocks are the system matrices of `P i`
(`MarkedFilteredModule.ofBlockTriangular`, `MarkedFilteredModule.exists_iso_ofBlockTriangular`),
modulo block upper unitriangular gauge equivalence
(`MarkedFilteredModule.nonempty_iso_ofBlockTriangular_iff`).

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §3.1.2 and Appendices A.3 and A.6.
-/

public noncomputable section

open CategoryTheory Limits Matrix

universe u

namespace TauCeti.FrobeniusModuleCat

section BlockMatrix

variable {S : Type u} [CommRing S] {τ : S →+* S} {n : ℕ}
  {α : Fin n → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

open BlockTriangularGroup

variable (P : Fin n → FrobeniusModuleCat τ) (b : ∀ i, Module.Basis (α i) S (P i).carrier)

private theorem isLowerSet_lt_val (k : Fin (n + 1)) :
    IsLowerSet {j : Fin n | j.val < k.val} :=
  fun _ _ hle hj ↦ lt_of_le_of_lt (Fin.le_def.mp hle) hj

private abbrev asBlockGroup {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA : A.BlockTriangular Sigma.fst) (hu : IsUnit A) :
    blockTriangularGroup S (@Sigma.fst (Fin n) α) :=
  ⟨hu.unit, mem_blockTriangularGroup_iff.mpr hA⟩

private lemma leadingBlock_succ_mul_inclusion
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA : A.BlockTriangular Sigma.fst) (hu : IsUnit A) (i : Fin n) :
    let J := (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix
      id (LeadingIdx.old i)
    (A.submatrix Subtype.val Subtype.val) * J = J * A.submatrix Subtype.val Subtype.val := by
  have h := leadingBlock_mul_inclusion (asBlockGroup hA hu)
    (fun j ↦ j.val < i.castSucc.val) (fun j ↦ j.val < i.succ.val)
    (isLowerSet_lt_val _) (isLowerSet_lt_val _) (fun _ hj ↦ Nat.lt_succ_of_lt hj)
  rw [coe_leadingBlock, coe_leadingBlock] at h
  exact h

private lemma selector_mul {κ ι : Type u} [DecidableEq κ] [Fintype κ]
    (e : ι → κ) (C : Matrix κ κ S) :
    (1 : Matrix κ κ S).submatrix e id * C = C.submatrix e id := by
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
    Matrix.one_submatrix_mul e (Equiv.refl _) C

private lemma lastBlock_projection
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA : A.BlockTriangular Sigma.fst) (i : Fin n) (D : Matrix (α i) (α i) S)
    (hdiag : ∀ a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = D a₁ a₂) :
    let C : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S :=
      A.submatrix Subtype.val Subtype.val
    C.submatrix (LeadingIdx.last i) id =
      D * (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix
        (LeadingIdx.last i) id := by
  intro C
  have hs (a : α i) (p : LeadingIdx α i.succ) (hp : C (LeadingIdx.last i a) p ≠ 0) :
      p ∈ Set.range (LeadingIdx.last i) := by
    obtain ⟨⟨j, c⟩, hj⟩ := p
    have hji : j ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp hj)
    have he : j = i := le_antisymm hji (le_of_not_gt fun hlt ↦ hp (hA hlt))
    subst j
    exact ⟨c, Subtype.ext rfl⟩
  have hright := Matrix.submatrix_mul_of_injective C
    (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S)
    (LeadingIdx.last i) (LeadingIdx.last i) id (LeadingIdx.last i).injective hs
  rw [Matrix.mul_one, show C.submatrix (LeadingIdx.last i) (LeadingIdx.last i) =
      D from Matrix.ext hdiag] at hright
  exact hright

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
private theorem extend_old_apply (i : Fin n) (v : LeadingIdx α i.castSucc → S)
    (p : LeadingIdx α i.succ) :
    Function.ExtendByZero.linearMap S S (LeadingIdx.old i) v p =
      if h : p.val.fst.val < i.val then v ⟨p.val, h⟩ else 0 := by
  split
  · next h =>
    exact Function.ExtendByZero.linearMap_apply_of_injective S
      (LeadingIdx.old i).injective v ⟨p.val, h⟩
  · next h =>
    apply Function.ExtendByZero.linearMap_apply_of_notMem_range
    rintro ⟨q, rfl⟩
    exact h q.property

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
private lemma extend_old_add_extend_last (i : Fin n) (v : LeadingIdx α i.succ → S)
    (p : LeadingIdx α i.succ) :
    Function.ExtendByZero.linearMap S S (LeadingIdx.old i)
        (LinearMap.funLeft S S (LeadingIdx.old i) v) p +
      Function.ExtendByZero.linearMap S S (LeadingIdx.last i)
        (LinearMap.funLeft S S (LeadingIdx.last i) v) p = v p := by
  rw [extend_old_apply]
  by_cases h : p.val.fst.val < i.val
  · rw [dite_eq_left h, Function.ExtendByZero.linearMap_apply_of_notMem_range,
      add_zero]
    · -- The subtype constructor with the same value recovers p by proof irrelevance.
      rfl
    · rintro ⟨a, rfl⟩; exact lt_irrefl _ h
  · rw [dite_eq_right h, zero_add]
    cases p with | mk x hx => cases x with | mk j a =>
      have heq : j = i := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hx) (not_lt.mp h))
      subst heq
      exact Function.ExtendByZero.linearMap_apply_of_injective S
        (LeadingIdx.last j).injective _ a

private lemma toMatrix_extend_old (i : Fin n) :
    LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
        (Function.ExtendByZero.linearMap S S (LeadingIdx.old (α := α) i)) =
      (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix
        id (LeadingIdx.old i) := by
  ext q p
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    Function.ExtendByZero.linearMap_single S (LeadingIdx.old i).injective]
  simp [Pi.single_apply, Matrix.one_apply]

private lemma oldBlockLinearMap_comm
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA : A.BlockTriangular Sigma.fst) (hu : IsUnit A) (i : Fin n) :
    let L := LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
      (Function.ExtendByZero.linearMap S S (LeadingIdx.old i))
    L.map τ * A.submatrix Subtype.val Subtype.val = A.submatrix Subtype.val Subtype.val * L := by
  intro L
  let J := (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix
    id (LeadingIdx.old i)
  dsimp only [L]
  rw [toMatrix_extend_old, show J.map τ = J from Matrix.map_submatrix_one τ _ _]
  exact (leadingBlock_succ_mul_inclusion hA hu i).symm

private abbrev lastBlockLinearMap (i : Fin n) :
    (LeadingIdx α i.succ → S) →ₗ[S] (P i).carrier :=
  (b i).equivFun.symm.toLinearMap.comp (LinearMap.funLeft S S (LeadingIdx.last i))

private lemma lastBlockLinearMap_comm
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA : A.BlockTriangular Sigma.fst) (i : Fin n)
    (hdiag : ∀ a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂) :
    let L := LinearMap.toMatrix (Pi.basisFun S _) (b i) (lastBlockLinearMap P b i)
    L.map τ * A.submatrix Subtype.val Subtype.val = ((P i).systemMatrix (b i)).val * L := by
  intro L
  let J := (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix
    (LeadingIdx.last i) id
  have hm : L = J := by
    ext a p
    dsimp only [L, lastBlockLinearMap, J]
    rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
  rw [hm, show J.map τ = J from Matrix.map_submatrix_one τ _ _, selector_mul]
  exact lastBlock_projection hA i _ hdiag

omit [∀ i, DecidableEq (α i)] in
private theorem incl_comp_lastBlockLinearMap (i : Fin n) :
    (ModuleCat.ofHom (Function.ExtendByZero.linearMap S S (LeadingIdx.old i)) :
      ModuleCat.of S (LeadingIdx α i.castSucc → S) ⟶ ModuleCat.of S (LeadingIdx α i.succ → S)) ≫
      ModuleCat.ofHom (lastBlockLinearMap P b i) = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext fun v ↦ (b i).equivFun.injective <| by
    -- In basis coordinates the projection of an extended vector is its last block.
    change (b i).equivFun ((b i).equivFun.symm _) = (b i).equivFun 0
    rw [LinearEquiv.apply_symm_apply, map_zero]
    funext a
    exact (extend_old_apply i v (LeadingIdx.last i a)).trans (dite_eq_right (lt_irrefl _))

omit [∀ i, DecidableEq (α i)] in
private theorem shortExact_lastBlock (i : Fin n) :
    (ShortComplex.mk (ModuleCat.ofHom (Function.ExtendByZero.linearMap S S (LeadingIdx.old i)))
      (ModuleCat.ofHom (lastBlockLinearMap P b i))
      (incl_comp_lastBlockLinearMap P b i)).ShortExact := by
  let rMap : ModuleCat.of S (LeadingIdx α i.succ → S) ⟶
      ModuleCat.of S (LeadingIdx α i.castSucc → S) :=
    ModuleCat.ofHom (LinearMap.funLeft S S (LeadingIdx.old i))
  let sMap : (P i).carrier ⟶ ModuleCat.of S (LeadingIdx α i.succ → S) :=
    ModuleCat.ofHom ((Function.ExtendByZero.linearMap S S (LeadingIdx.last i)).comp
      (b i).equivFun.toLinearMap)
  exact ShortComplex.Splitting.shortExact
    { r := rMap, s := sMap
      f_r := ModuleCat.hom_ext <| LinearMap.ext fun v ↦
        Function.ExtendByZero.funLeft_linearMap S (LeadingIdx.old i).injective v
      s_g := ModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
        -- In coordinates the section extends by zero and the projection restricts back.
        change (b i).equivFun.symm (LinearMap.funLeft S S (LeadingIdx.last i)
          (Function.ExtendByZero.linearMap S S (LeadingIdx.last i) ((b i).equivFun v))) = v
        rw [Function.ExtendByZero.funLeft_linearMap S (LeadingIdx.last i).injective,
          LinearEquiv.symm_apply_apply]
      id := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ funext fun p ↦ by
        simp only [lastBlockLinearMap, rMap, sMap, ModuleCat.hom_add, ModuleCat.hom_comp,
          ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply, Pi.add_apply]
        exact extend_old_add_extend_last i _ p }

variable [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} τ)]

/-- Construct a marked filtered module with graded tuple `P` from a block upper triangular matrix
whose diagonal blocks are the system matrices of `P i` in the bases `b i`. -/
-- Exposed so that `(ofBlockTriangular ...).step k` is definitionally `ofSystemMatrix ...`.
@[expose] def MarkedFilteredModule.ofBlockTriangular
    (A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S) (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂) :
    MarkedFilteredModule P :=
  let fL (i : Fin n) : (LeadingIdx α i.castSucc → S) →ₗ[S] (LeadingIdx α i.succ → S) :=
    Function.ExtendByZero.linearMap S S (LeadingIdx.old i)
  let gL (i : Fin n) : (LeadingIdx α i.succ → S) →ₗ[S] (P i).carrier :=
    (b i).equivFun.symm.toLinearMap.comp (LinearMap.funLeft S S (LeadingIdx.last i))
  let hu := isUnit_of_blockTriangular_of_diag_eq (fun i ↦ (P i).systemMatrix (b i)) hA hdiag
  let G : blockTriangularGroup S (@Sigma.fst (Fin n) α) :=
    ⟨hu.unit, mem_blockTriangularGroup_iff.mpr hA⟩
  let step (k : Fin (n + 1)) :=
    ofSystemMatrix τ (P := ModuleCat.of S (LeadingIdx α k → S))
      (Pi.basisFun S (LeadingIdx α k))
        (leadingBlock (fun j : Fin n ↦ j.val < k.val) (by exact isLowerSet_lt_val k) G)
  let inclHom (i : Fin n) : step i.castSucc ⟶ step i.succ :=
    homMk (ModuleCat.ofHom (fL i)) <|
      (map_comp_linearization_hom_iff_toMatrix (M := step i.castSucc) (N := step i.succ)
        (Pi.basisFun S _) (Pi.basisFun S _) (ModuleCat.ofHom (fL i))).mpr <| by
        rw [systemMatrix_ofSystemMatrix, systemMatrix_ofSystemMatrix,
          coe_leadingBlock, coe_leadingBlock]
        exact oldBlockLinearMap_comm hA hu i
  let projHom (i : Fin n) : step i.succ ⟶ P i :=
    homMk (ModuleCat.ofHom (gL i)) <|
      (map_comp_linearization_hom_iff_toMatrix (M := step i.succ) (N := P i)
        (Pi.basisFun S _) (b i) (ModuleCat.ofHom (gL i))).mpr <| by
        rw [systemMatrix_ofSystemMatrix, coe_leadingBlock]
        exact lastBlockLinearMap_comm P b hA i (hdiag i)
  let hcomp (i : Fin n) :
      (ModuleCat.ofHom (fL i) : ModuleCat.of S (LeadingIdx α i.castSucc → S) ⟶
        ModuleCat.of S (LeadingIdx α i.succ → S)) ≫ ModuleCat.ofHom (gL i) = 0 := by
    exact incl_comp_lastBlockLinearMap P b i
  let hincl_f (i : Fin n) : (inclHom i).hom.f = ModuleCat.ofHom (fL i) := homMk_hom_f _ _
  let hproj_f (i : Fin n) : (projHom i).hom.f = ModuleCat.ofHom (gL i) := homMk_hom_f _ _
  let inclProjPf (i : Fin n) : inclHom i ≫ projHom i = 0 :=
    FrobeniusModuleCat.hom_ext <| by
      rw [comp_hom_f, zero_hom_f, hincl_f i, hproj_f i]; exact hcomp i
  -- The underlying short complex splits by restriction to the earlier blocks and extension
  -- by zero from the final block.
  { step, incl := inclHom, proj := projHom, incl_proj := inclProjPf
    isZero_zero := (forget τ).isZero_of_isZero_obj <|
      ModuleCat.isZero_iff_subsingleton.mpr <|
        have : IsEmpty (LeadingIdx α 0) := ⟨fun p ↦ Nat.not_lt_zero _ p.property⟩
        inferInstanceAs (Subsingleton (LeadingIdx α 0 → S))
    shortExact := fun i ↦ by
      apply (CategoryTheory.ShortExact.shortExact_map_iff (forget τ)).mp
      let S_mod := ShortComplex.mk (ModuleCat.ofHom (fL i)) (ModuleCat.ofHom (gL i)) (hcomp i)
      refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := S_mod)
        (S₂ := (ShortComplex.mk (inclHom i) (projHom i) (inclProjPf i)).map (forget τ))
        (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_) (shortExact_lastBlock P b i)
      · rw [Iso.refl_hom, Iso.refl_hom]
        -- Unfold the mapped short complex so that the identity maps have the concrete domains.
        change 𝟙 _ ≫ (forget τ).map (inclHom i) = ModuleCat.ofHom (fL i) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, forget_map, hincl_f i]
      · rw [Iso.refl_hom, Iso.refl_hom]
        -- Unfold the mapped projection before simplifying the identity composites.
        change 𝟙 _ ≫ (forget τ).map (projHom i) = ModuleCat.ofHom (gL i) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, forget_map, hproj_f i] }

/-- Each filtration step is the coordinate module on the leading blocks. -/
theorem MarkedFilteredModule.ofBlockTriangular_step_carrier
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (k : Fin (n + 1)) :
    ((MarkedFilteredModule.ofBlockTriangular P b A hA hdiag).step k).carrier =
      ModuleCat.of S (LeadingIdx α k → S) := (rfl)

@[simp] theorem MarkedFilteredModule.ofBlockTriangular_step_systemMatrix
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (k : Fin (n + 1)) :
    (((MarkedFilteredModule.ofBlockTriangular P b A hA hdiag).step k).systemMatrix
      (Pi.basisFun S (LeadingIdx α k))).val = A.submatrix Subtype.val Subtype.val := by
  dsimp [MarkedFilteredModule.ofBlockTriangular]
  rw [systemMatrix_ofSystemMatrix, coe_leadingBlock]
  rfl

theorem MarkedFilteredModule.ofBlockTriangular_incl
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (i : Fin n) (v : LeadingIdx α i.castSucc → S) :
    ((MarkedFilteredModule.ofBlockTriangular P b A hA hdiag).incl i).hom.f v =
      Function.ExtendByZero.linearMap S S (LeadingIdx.old i) v := by
  let M := MarkedFilteredModule.ofBlockTriangular P b A hA hdiag
  exact congrArg (fun φ : ModuleCat.of S (LeadingIdx α i.castSucc → S) ⟶
    ModuleCat.of S (LeadingIdx α i.succ → S) ↦ φ v)
    (homMk_hom_f (M := M.step i.castSucc) (N := M.step i.succ)
      (ModuleCat.ofHom (Function.ExtendByZero.linearMap S S (LeadingIdx.old i))) _)

@[simp] theorem MarkedFilteredModule.ofBlockTriangular_incl_apply
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (i : Fin n) (v : LeadingIdx α i.castSucc → S) (p : LeadingIdx α i.succ) :
    ((MarkedFilteredModule.ofBlockTriangular P b A hA hdiag).incl i).hom.f v p =
      if h : p.val.fst.val < i.val then v ⟨p.val, h⟩ else 0 := by
  rw [MarkedFilteredModule.ofBlockTriangular_incl]
  exact extend_old_apply i v p

@[simp] theorem MarkedFilteredModule.ofBlockTriangular_proj_apply
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (i : Fin n) (v : LeadingIdx α i.succ → S) (a : α i) :
    (b i).repr (((MarkedFilteredModule.ofBlockTriangular P b A hA hdiag).proj i).hom.f v) a =
      v ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩ := by
  let M := MarkedFilteredModule.ofBlockTriangular P b A hA hdiag
  let gL : (LeadingIdx α i.succ → S) →ₗ[S] (P i).carrier := (b i).equivFun.symm.toLinearMap.comp
    (LinearMap.funLeft S S (LeadingIdx.last i))
  exact (congrArg (fun φ : ModuleCat.of S (LeadingIdx α i.succ → S) ⟶ (P i).carrier ↦
    (b i).repr (φ v) a)
    (homMk_hom_f (M := M.step i.succ) (N := P i) (ModuleCat.ofHom gL) _)).trans
    (congrFun ((b i).equivFun.apply_symm_apply _) a)

private lemma toMatrix_stepMap_comm_incl_entry
    {A₁ A₂ : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA₁ : A₁.BlockTriangular Sigma.fst)
    (hdiag₁ : ∀ i a₁ a₂, A₁ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (hA₂ : A₂.BlockTriangular Sigma.fst)
    (hdiag₂ : ∀ i a₁ a₂, A₂ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (e : MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁ ⟶
      MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂)
    (i : Fin n) (q : LeadingIdx α i.succ) (p : LeadingIdx α i.castSucc) :
    LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
        (e.stepMap i.succ).hom.f.hom q ⟨p.val, Nat.lt_succ_of_lt p.property⟩ =
      if hq : q.val.fst.val < i.val then
        LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
          (e.stepMap i.castSucc).hom.f.hom ⟨q.val, hq⟩ p
      else 0 := by
  have hc := congrArg (fun φ ↦
    φ.hom.f (Pi.basisFun S (LeadingIdx α i.castSucc) p) q) (e.comm_incl i)
  have hincl_basis : ((MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁).incl i).hom.f
      (Pi.basisFun S (LeadingIdx α i.castSucc) p) =
      Pi.basisFun S (LeadingIdx α i.succ) ⟨p.val, Nat.lt_succ_of_lt p.property⟩ := by
    rw [MarkedFilteredModule.ofBlockTriangular_incl, Pi.basisFun_apply, Pi.basisFun_apply]
    exact Function.ExtendByZero.linearMap_single S (LeadingIdx.old i).injective p (1 : S)
  let f₁ : (LeadingIdx α i.succ → S) →ₗ[S] (LeadingIdx α i.succ → S) := (e.stepMap i.succ).hom.f.hom
  let f₀ : (LeadingIdx α i.castSucc → S) →ₗ[S] (LeadingIdx α i.castSucc → S) :=
    (e.stepMap i.castSucc).hom.f.hom
  let w : LeadingIdx α i.castSucc → S := f₀ (Pi.basisFun S _ p)
  -- Evaluate the inclusion square using the linear maps of the two consecutive steps.
  change f₁ (((MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁).incl i).hom.f
      (Pi.basisFun S _ p)) q =
    ((MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂).incl i).hom.f w q at hc
  rw [hincl_basis, MarkedFilteredModule.ofBlockTriangular_incl_apply P b hA₂ hdiag₂ i w q] at hc
  -- Keep the underlying linear maps named while reading their matrix entries.
  change LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) f₁ q _ =
    if hq : q.val.fst.val < i.val then
      LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) f₀ ⟨q.val, hq⟩ p else 0
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
  exact hc.trans (by split_ifs <;> simp [w])

private lemma toMatrix_stepMap_eq_leading
    {A₁ A₂ : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA₁ : A₁.BlockTriangular Sigma.fst)
    (hdiag₁ : ∀ i a₁ a₂, A₁ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (hA₂ : A₂.BlockTriangular Sigma.fst)
    (hdiag₂ : ∀ i a₁ a₂, A₂ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (e : MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁ ⟶
      MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂) :
    let G := (LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
      (e.stepMap (Fin.last n)).hom.f.hom).submatrix
      (leadingEquivLast α).symm (leadingEquivLast α).symm
    (∀ (k : Fin (n + 1)) (q p : LeadingIdx α k),
      LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
        (e.stepMap k).hom.f.hom q p = G q.val p.val) := by
  intro G
  have hstep : ∀ (k : Fin (n + 1)) (q p : LeadingIdx α k),
      LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
        (e.stepMap k).hom.f.hom q p = G q.val p.val := fun k ↦ by
    induction k using Fin.reverseInduction with
    | last => intro _ _; rfl
    | cast i ih =>
      intro q p
      have h1 := toMatrix_stepMap_comm_incl_entry P b hA₁ hdiag₁ hA₂ hdiag₂ e i
        ⟨q.val, Nat.lt_succ_of_lt q.property⟩ p
      have hq_lt : q.val.fst.val < i.val := q.property
      rw [dite_eq_left hq_lt] at h1
      exact h1.symm.trans (ih ⟨q.val, Nat.lt_succ_of_lt q.property⟩
        ⟨p.val, Nat.lt_succ_of_lt p.property⟩)
  exact hstep

private lemma blockUnitriangular_of_leading_comm
    {A₁ A₂ : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA₁ : A₁.BlockTriangular Sigma.fst)
    (hdiag₁ : ∀ i a₁ a₂, A₁ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (hA₂ : A₂.BlockTriangular Sigma.fst)
    (hdiag₂ : ∀ i a₁ a₂, A₂ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (e : MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁ ⟶
      MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂) :
    let G := (LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
      (e.stepMap (Fin.last n)).hom.f.hom).submatrix
      (leadingEquivLast α).symm (leadingEquivLast α).symm
    G.BlockUnitriangular Sigma.fst ∧ G.map τ * A₁ = A₂ * G := by
  intro G
  have hstep := toMatrix_stepMap_eq_leading P b hA₁ hdiag₁ hA₂ hdiag₂ e
  refine ⟨Matrix.blockUnitriangular_iff_forall_le.mpr ?_, ?_⟩
  · rintro ⟨i, a⟩ p hp
    let j : LeadingIdx α i.succ := ⟨p, Nat.lt_succ_of_le (Fin.le_def.mp hp)⟩
    have hc := congrArg (fun φ ↦ (b i).repr (φ.hom.f
      (Pi.basisFun S (LeadingIdx α i.succ) j)) a) (e.comm_proj i)
    let f : (LeadingIdx α i.succ → S) →ₗ[S] (LeadingIdx α i.succ → S) :=
      (e.stepMap i.succ).hom.f.hom
    -- Evaluate the commuting projection square on a basis vector of the step.
    change (b i).repr (((MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂).proj i).hom.f
        (f (Pi.basisFun S _ j))) a =
      (b i).repr (((MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁).proj i).hom.f
        (Pi.basisFun S _ j)) a at hc
    rw [MarkedFilteredModule.ofBlockTriangular_proj_apply,
      MarkedFilteredModule.ofBlockTriangular_proj_apply] at hc
    refine (hstep i.succ ⟨⟨i, a⟩, Nat.lt_succ_self _⟩ j).symm.trans ?_
    -- The leading-step matrix uses the underlying linear map `f`.
    change LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) f _ _ = _
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, hc]
    simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, Subtype.ext_iff, j]
  have hh := (homEquivMatrix (Pi.basisFun S _) (Pi.basisFun S _)
    (e.stepMap (Fin.last n))).property
  simp only [MarkedFilteredModule.ofBlockTriangular_step_systemMatrix] at hh
  let l := (leadingEquivLast α).symm
  have hr := congrArg (fun M ↦ M.submatrix l l) hh
  rw [← Matrix.submatrix_mul_equiv _ _ _ l, ← Matrix.submatrix_mul_equiv _ _ _ l] at hr
  have he := homEquivMatrix_apply (Pi.basisFun S _) (Pi.basisFun S _) (e.stepMap (Fin.last n))
  -- The system matrices use the concrete function-space carriers of the final steps.
  rw [he] at hr
  exact hr

private lemma leading_mulVec_extend_old
    {G : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hG : G.BlockUnitriangular Sigma.fst) (i : Fin n) (v : LeadingIdx α i.castSucc → S) :
    G.submatrix Subtype.val Subtype.val *ᵥ
        (Function.ExtendByZero.linearMap S S (LeadingIdx.old i) v) =
      Function.ExtendByZero.linearMap S S (LeadingIdx.old i)
        (G.submatrix Subtype.val Subtype.val *ᵥ v) := by
  have he := leadingBlock_succ_mul_inclusion hG.blockTriangular
    ((Matrix.isUnit_iff_isUnit_det G).mpr hG.isUnit_det) i
  let J := Function.ExtendByZero.linearMap S S (LeadingIdx.old (α := α) i)
  have hJ (w : LeadingIdx α i.castSucc → S) :
      (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix id
        (LeadingIdx.old i) *ᵥ w = J w := by
    rw [← toMatrix_extend_old]
    exact LinearMap.toMatrix'_mulVec J w
  have hv (w : LeadingIdx α i.castSucc → S) := congrArg (fun A ↦ A *ᵥ w) he
  simp only [← Matrix.mulVec_mulVec] at hv
  rw [← hJ, ← hJ]
  exact hv v

private lemma leading_mulVec_last
    {G : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hG : G.BlockUnitriangular Sigma.fst) (i : Fin n) (v : LeadingIdx α i.succ → S) (a : α i) :
    (G.submatrix Subtype.val Subtype.val *ᵥ v) (LeadingIdx.last i a) = v (LeadingIdx.last i a) := by
  have hrow : (G.submatrix Subtype.val Subtype.val :
      Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S) (LeadingIdx.last i a) =
      (1 : Matrix _ _ S) (LeadingIdx.last i a) := by
    funext p
    rw [Matrix.submatrix_apply, Matrix.blockUnitriangular_iff_forall_le.mp hG _ _
      (Fin.le_def.mpr (Nat.lt_succ_iff.mp p.property))]
    simp [Matrix.one_apply, Subtype.ext_iff]
  -- Matrix-vector multiplication in this coordinate is the dot product with its row.
  change (G.submatrix Subtype.val Subtype.val) (LeadingIdx.last i a) ⬝ᵥ v = _
  rw [hrow]
  exact congrFun (Matrix.one_mulVec v) (LeadingIdx.last i a)

private def homOfBlockUnitriangular
    {A₁ A₂ : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA₁ : A₁.BlockTriangular Sigma.fst)
    (hdiag₁ : ∀ i a₁ a₂, A₁ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (hA₂ : A₂.BlockTriangular Sigma.fst)
    (hdiag₂ : ∀ i a₁ a₂, A₂ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (G : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S)
    (hG : G.BlockUnitriangular Sigma.fst) (hgauge : G.map τ * A₁ = A₂ * G) :
    MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁ ⟶
      MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂ :=
  let M₁ := MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁
  let M₂ := MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂
  let H (k : Fin (n + 1)) := (homEquivMatrix (M := M₁.step k) (N := M₂.step k)
    (Pi.basisFun S (LeadingIdx α k)) (Pi.basisFun S (LeadingIdx α k)))
  let stepMap (k : Fin (n + 1)) : M₁.step k ⟶ M₂.step k :=
    (H k).symm
      ⟨G.submatrix Subtype.val Subtype.val, by
        rw [MarkedFilteredModule.ofBlockTriangular_step_systemMatrix,
          MarkedFilteredModule.ofBlockTriangular_step_systemMatrix]
        have hdn : ∀ ⦃i j : Σ r : Fin n, α r⦄, j.fst ≤ i.fst → i.fst.val < k.val →
            j.fst.val < k.val := fun _ _ hji hi ↦ lt_of_le_of_lt hji hi
        have h₁ := hA₁.toSquareBlockProp_mul hdn (G.map τ)
        have h₂ := hG.blockTriangular.toSquareBlockProp_mul hdn A₂
        rw [hgauge] at h₁
        simpa only [Matrix.toBlock_def, Matrix.submatrix_map] using h₁.symm.trans h₂⟩
  let hstep (k : Fin (n + 1)) (v : LeadingIdx α k → S) :
      (stepMap k).hom.f v = (G.submatrix Subtype.val Subtype.val) *ᵥ v := by
    have hh := homEquivMatrix_apply (Pi.basisFun S _) (Pi.basisFun S _) (stepMap k)
    have he := (H k).apply_symm_apply
    have hmat : LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
        (stepMap k).hom.f.hom = G.submatrix Subtype.val Subtype.val :=
      hh.symm.trans (congrArg Subtype.val (he _))
    exact (LinearMap.toMatrix'_mulVec (stepMap k).hom.f.hom v).symm.trans
      (congrArg (fun A ↦ A *ᵥ v) hmat)
  { stepMap
    comm_incl := fun i ↦ hom_ext <| ModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
      -- Write the inclusion square as a composition of the underlying module morphisms.
      change (stepMap i.succ).hom.f ((M₁.incl i).hom.f v) =
        (M₂.incl i).hom.f ((stepMap i.castSucc).hom.f v)
      refine (hstep i.succ _).trans ?_
      rw [hstep i.castSucc v, MarkedFilteredModule.ofBlockTriangular_incl P b hA₁ hdiag₁ i v,
        MarkedFilteredModule.ofBlockTriangular_incl P b hA₂ hdiag₂ i]
      exact leading_mulVec_extend_old hG i v
    comm_proj := fun i ↦ hom_ext <| ModuleCat.hom_ext <| LinearMap.ext fun v ↦
      (b i).equivFun.injective <| funext fun a ↦ by
        let v' : LeadingIdx α i.succ → S := v
        have h1 := congrArg (fun w : LeadingIdx α i.succ → S ↦
          (b i).repr ((M₂.proj i).hom.f w) a) (hstep i.succ v')
        -- The projection square is evaluated in the coordinates of the last block.
        change (b i).repr ((M₂.proj i).hom.f ((stepMap i.succ).hom.f v')) a =
          (b i).repr ((M₁.proj i).hom.f v') a
        rw [h1, MarkedFilteredModule.ofBlockTriangular_proj_apply P b hA₂ hdiag₂ i
          ((G.submatrix Subtype.val Subtype.val) *ᵥ v') a,
          MarkedFilteredModule.ofBlockTriangular_proj_apply P b hA₁ hdiag₁ i v' a]
        exact leading_mulVec_last hG i v' a }

/-- Two block upper triangular models are isomorphic as marked filtered modules precisely when
there is a block upper unitriangular gauge matrix intertwining them. -/
theorem MarkedFilteredModule.nonempty_iso_ofBlockTriangular_iff
    {A₁ A₂ : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA₁ : A₁.BlockTriangular Sigma.fst)
    (hdiag₁ : ∀ i a₁ a₂, A₁ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (hA₂ : A₂.BlockTriangular Sigma.fst)
    (hdiag₂ : ∀ i a₁ a₂, A₂ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂) :
    Nonempty (MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁ ≅
        MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂) ↔
      ∃ G : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S,
        G.BlockUnitriangular Sigma.fst ∧ G.map τ * A₁ = A₂ * G :=
  ⟨fun ⟨e⟩ ↦ ⟨_, blockUnitriangular_of_leading_comm P b hA₁ hdiag₁ hA₂ hdiag₂ e.hom⟩,
   fun ⟨G, hG, hgauge⟩ ↦ Groupoid.isIsomorphic_iff_nonempty_hom.mpr
     ⟨homOfBlockUnitriangular P b hA₁ hdiag₁ hA₂ hdiag₂ G hG hgauge⟩⟩

omit [∀ i, Fintype (α i)] [PreservesFiniteLimits (ModuleCat.extendScalars τ)] in
private lemma compatibleLeadingBasis_proj_repr (M : MarkedFilteredModule P)
    (e : ∀ k : Fin (n + 1), Module.Basis (LeadingIdx α k) S (M.step k).carrier)
    (hincl : ∀ (i : Fin n) (p : LeadingIdx α i.castSucc),
      (M.incl i).hom.f (e i.castSucc p) = e i.succ (LeadingIdx.old i p))
    (hproj : ∀ (i : Fin n) (a : α i),
      (M.proj i).hom.f (e i.succ (LeadingIdx.last i a)) = b i a)
    (i : Fin n) (a : α i) (p : LeadingIdx α i.succ) :
    (b i).repr ((M.proj i).hom.f (e i.succ p)) a =
      (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix (LeadingIdx.last i) id
        a p := by
  by_cases hp : p.val.fst.val < i.val
  · have hz : (M.proj i).hom.f (e i.succ p) = 0 := by
      have hi := hincl i ⟨p.val, hp⟩
      rw [show LeadingIdx.old i ⟨p.val, hp⟩ = p from Subtype.ext rfl] at hi
      rw [← hi]
      exact congrArg (fun f ↦ f.hom.f.hom (e i.castSucc ⟨p.val, hp⟩)) (M.incl_proj i)
    have hne : LeadingIdx.last i a ≠ p := fun heq ↦
      ne_of_lt hp (congrArg (fun x ↦ x.val.fst.val) heq.symm)
    simp [hz, hne]
  · obtain ⟨⟨j, c⟩, hj⟩ := p
    have hij : j = i := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hj) (not_lt.mp hp))
    subst j
    -- The equal-slope index lies in the final block, hence is the image of `c` under `last`.
    have he : (⟨⟨i, c⟩, hj⟩ : LeadingIdx α i.succ) = LeadingIdx.last i c := Subtype.ext rfl
    rw [he, hproj i c]
    simp [Matrix.one_apply, (b i).repr_self, Finsupp.single_apply,
      (LeadingIdx.last i).injective.eq_iff]

private def isoOfCompatibleLeadingBases
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (M : MarkedFilteredModule P)
    (e : ∀ k : Fin (n + 1), Module.Basis (LeadingIdx α k) S (M.step k).carrier)
    (hmat : ∀ (k : Fin (n + 1)) (q p : LeadingIdx α k),
      ((M.step k).systemMatrix (e k)).val q p = A q.val p.val)
    (hincl : ∀ (i : Fin n) (p : LeadingIdx α i.castSucc),
      (M.incl i).hom.f (e i.castSucc p) = e i.succ ⟨p.val, Nat.lt_succ_of_lt p.property⟩)
    (hproj : ∀ (i : Fin n) (a : α i),
      (M.proj i).hom.f (e i.succ ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩) = b i a) :
    MarkedFilteredModule.ofBlockTriangular P b A hA hdiag ≅ M := by
  let M₀ := MarkedFilteredModule.ofBlockTriangular P b A hA hdiag
  let isoStep (k : Fin (n + 1)) : M₀.step k ≅ M.step k :=
    isoMk ((Pi.basisFun S (LeadingIdx α k)).equiv (e k) (Equiv.refl _)).toModuleIso <|
      (map_comp_linearization_hom_iff_toMatrix (Pi.basisFun S _) (e k) _).mpr <| by
        have hm : LinearMap.toMatrix (Pi.basisFun S (LeadingIdx α k)) (e k)
            ((Pi.basisFun S (LeadingIdx α k)).equiv (e k) (Equiv.refl _)).toLinearMap = 1 :=
          LinearMap.toMatrix_basis_equiv (e k) (Pi.basisFun S _)
        -- The underlying map of the step isomorphism is the linear basis equivalence.
        change (LinearMap.toMatrix (Pi.basisFun S (LeadingIdx α k)) (e k)
            ((Pi.basisFun S (LeadingIdx α k)).equiv (e k) (Equiv.refl _)).toLinearMap).map τ * _ =
          _ * LinearMap.toMatrix (Pi.basisFun S (LeadingIdx α k)) (e k)
            ((Pi.basisFun S (LeadingIdx α k)).equiv (e k) (Equiv.refl _)).toLinearMap
        rw [hm, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one,
          MarkedFilteredModule.ofBlockTriangular_step_systemMatrix]
        ext q p; exact (hmat k q p).symm
  have hiso_apply (k : Fin (n + 1)) (v : LeadingIdx α k → S) :
      (isoStep k).hom.hom.f v = (Pi.basisFun S (LeadingIdx α k)).equiv (e k) (Equiv.refl _) v :=
    congrArg (fun φ : ModuleCat.of S (LeadingIdx α k → S) ⟶ (M.step k).carrier ↦ φ v)
      (isoMk_hom_hom_f (M := M₀.step k) (N := M.step k) _ _)
  refine MarkedFilteredModule.isoMk isoStep (fun i ↦ hom_ext <| ModuleCat.hom_ext <|
      (Pi.basisFun S (LeadingIdx α i.castSucc)).ext fun p ↦ by
    let w : LeadingIdx α i.succ → S := (M₀.incl i).hom.f (Pi.basisFun S _ p)
    have h1 := hiso_apply i.succ w
    have h2 := congrArg (M.incl i).hom.f (hiso_apply i.castSucc (Pi.basisFun S _ p))
    -- Evaluate the composite of the step isomorphism and inclusion on the basis vector.
    change (isoStep i.succ).hom.hom.f w =
      (M.incl i).hom.f ((isoStep i.castSucc).hom.hom.f (Pi.basisFun S _ p))
    rw [h1, h2, Module.Basis.equiv_apply, Equiv.refl_apply, hincl i p]
    have hw : w = Pi.basisFun S (LeadingIdx α i.succ) ⟨p.val, Nat.lt_succ_of_lt p.property⟩ := by
      dsimp only [w, M₀]
      rw [MarkedFilteredModule.ofBlockTriangular_incl, Pi.basisFun_apply, Pi.basisFun_apply]
      exact Function.ExtendByZero.linearMap_single S (LeadingIdx.old i).injective p (1 : S)
    rw [hw, Module.Basis.equiv_apply, Equiv.refl_apply])
    (fun i ↦ hom_ext <| ModuleCat.hom_ext <| (Pi.basisFun S (LeadingIdx α i.succ)).ext fun p ↦ by
      -- Evaluate the composites of the projection square on a basis vector.
      change (M.proj i).hom.f ((isoStep i.succ).hom.hom.f (Pi.basisFun S _ p)) =
        (M₀.proj i).hom.f (Pi.basisFun S _ p)
      rw [hiso_apply i.succ, Module.Basis.equiv_apply, Equiv.refl_apply]
      apply (b i).repr.injective
      ext a
      rw [compatibleLeadingBasis_proj_repr P b M e hincl hproj,
        MarkedFilteredModule.ofBlockTriangular_proj_apply]
      simp [Matrix.one_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]
      -- The basis coordinate is evaluation at the last-block embedding.
      rfl)

private def extendLeadingBasis (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective S (P i).carrier]
    (ePrev : Module.Basis (LeadingIdx α i.castSucc) S (M.step i.castSucc).carrier) :
    Module.Basis (LeadingIdx α i.succ) S (M.step i.succ).carrier :=
  ((ePrev.prod (b i)).map (M.stepCarrierIsoProd i).toLinearEquiv.symm).reindex
    (leadingSumEquiv i)

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
private lemma extendLeadingBasis_incl (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective S (P i).carrier]
    (ePrev : Module.Basis (LeadingIdx α i.castSucc) S (M.step i.castSucc).carrier)
    (p : LeadingIdx α i.castSucc) :
    (M.incl i).hom.f (ePrev p) =
      extendLeadingBasis P b M i ePrev ⟨p.val, Nat.lt_succ_of_lt p.property⟩ := by
  have hsymm : (leadingSumEquiv i).symm ⟨p.val, Nat.lt_succ_of_lt p.property⟩ = Sum.inl p :=
    (leadingSumEquiv i).symm_apply_eq.mpr (Subtype.ext rfl).symm
  dsimp only [extendLeadingBasis]
  rw [Module.Basis.reindex_apply, hsymm, Module.Basis.map_apply, Module.Basis.prod_apply]
  -- The left basis vector has coordinates `(ePrev p, 0)` in the split step.
  change (M.incl i).hom.f (ePrev p) = (M.stepCarrierIsoProd i).inv (ePrev p, 0)
  rw [MarkedFilteredModule.stepCarrierIsoProd_inv_apply]
  let sec : (P i).carrier ⟶ (M.step i.succ).carrier :=
    ((M.shortExact i).splittingMapFrobeniusModuleCatForgetOfProjective (hp := inferInstance)).s
  change (M.incl i).hom.f (ePrev p) = (M.incl i).hom.f (ePrev p) + sec 0
  rw [map_zero, add_zero]

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
private lemma extendLeadingBasis_proj (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective S (P i).carrier]
    (ePrev : Module.Basis (LeadingIdx α i.castSucc) S (M.step i.castSucc).carrier) (a : α i) :
    (M.proj i).hom.f (extendLeadingBasis P b M i ePrev ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩) =
      b i a := by
  have hsymm : (leadingSumEquiv i).symm ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩ = Sum.inr a := by
    exact (leadingSumEquiv i).symm_apply_eq.mpr (Subtype.ext rfl).symm
  dsimp only [extendLeadingBasis]
  rw [Module.Basis.reindex_apply, hsymm, Module.Basis.map_apply, Module.Basis.prod_apply]
  -- The right basis vector has coordinates `(0, b i a)` in the split step.
  change (M.proj i).hom.f ((M.stepCarrierIsoProd i).inv (0, b i a)) = b i a
  rw [← MarkedFilteredModule.stepCarrierIsoProd_hom_apply_snd, ← ConcreteCategory.comp_apply,
    Iso.inv_hom_id, ConcreteCategory.id_apply]

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
private lemma exists_compatible_leadingBases (M : MarkedFilteredModule P) :
    ∃ (e : ∀ k : Fin (n + 1), Module.Basis (LeadingIdx α k) S (M.step k).carrier),
      (∀ (i : Fin n) (p : LeadingIdx α i.castSucc),
        (M.incl i).hom.f (e i.castSucc p) = e i.succ ⟨p.val, Nat.lt_succ_of_lt p.property⟩) ∧
      (∀ (i : Fin n) (a : α i),
        (M.proj i).hom.f (e i.succ ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩) = b i a) := by
  have : ∀ i, Module.Projective S (P i).carrier := fun i ↦ Module.Projective.of_basis (b i)
  have := M.subsingleton_step_zero
  have : IsEmpty (LeadingIdx α 0) := ⟨fun p ↦ Nat.not_lt_zero _ p.property⟩
  let e : ∀ k : Fin (n + 1), Module.Basis (LeadingIdx α k) S (M.step k).carrier :=
    Fin.induction (Module.Basis.empty _) (fun i ePrev ↦ extendLeadingBasis P b M i ePrev)
  refine ⟨e, fun i p ↦ ?_, fun i a ↦ ?_⟩
  · dsimp only [e]
    rw [Fin.induction_succ]
    exact extendLeadingBasis_incl P b M i _ p
  · dsimp only [e]
    rw [Fin.induction_succ]
    exact extendLeadingBasis_proj P b M i _ a

omit [PreservesFiniteLimits (ModuleCat.extendScalars τ)] in
private lemma blockTriangular_of_compatible_leadingBases (M : MarkedFilteredModule P)
    (e : ∀ k : Fin (n + 1), Module.Basis (LeadingIdx α k) S (M.step k).carrier)
    (hincl : ∀ (i : Fin n) (p : LeadingIdx α i.castSucc),
      (M.incl i).hom.f (e i.castSucc p) = e i.succ ⟨p.val, Nat.lt_succ_of_lt p.property⟩)
    (hproj : ∀ (i : Fin n) (a : α i),
      (M.proj i).hom.f (e i.succ ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩) = b i a) :
    let A := ((M.step (Fin.last n)).systemMatrix
      ((e (Fin.last n)).reindex (leadingEquivLast α))).val
    (∀ (k : Fin (n + 1)) (q p : LeadingIdx α k),
      ((M.step k).systemMatrix (e k)).val q p = A q.val p.val) ∧
      A.BlockTriangular Sigma.fst ∧
      ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂ := by
  intro A
  have hstep_mat : ∀ (k : Fin (n + 1)) (q p : LeadingIdx α k),
      ((M.step k).systemMatrix (e k)).val q p = A q.val p.val := fun k ↦ by
    induction k using Fin.reverseInduction with
    | last =>
      intro q p
      exact (systemMatrix_reindex_apply (e (Fin.last n)) (leadingEquivLast α) q.val p.val).symm
    | cast i ih =>
      intro q p
      exact (systemMatrix_apply_eq_of_map_basis (e i.castSucc) (e i.succ) (M.incl i)
        (LeadingIdx.old i) (hincl i) q p).trans (ih (LeadingIdx.old i q) (LeadingIdx.old i p))
  have hproj_comm (i : Fin n) :
      let J := (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix
        (LeadingIdx.last i) id
      (((M.step i.succ).systemMatrix (e i.succ)).val).submatrix (LeadingIdx.last i) id =
        ((P i).systemMatrix (b i)).val * J := by
    intro J
    have hm : LinearMap.toMatrix (e i.succ) (b i) (M.proj i).hom.f.hom = J := by
      ext a p
      rw [LinearMap.toMatrix_apply]
      exact compatibleLeadingBasis_proj_repr P b M e hincl hproj i a p
    have hmap : J.map τ = J := Matrix.map_submatrix_one τ _ _
    have hcomm := (map_comp_linearization_hom_iff_toMatrix (e i.succ) (b i) (M.proj i).hom.f).mp
      (map_hom_f_comp_linearization_hom (M.proj i))
    rw [hm, hmap] at hcomm
    rw [selector_mul] at hcomm
    exact hcomm
  refine ⟨hstep_mat, ?_, ?_⟩
  · intro q p hpq
    let p' : LeadingIdx α q.fst.succ := ⟨p, Nat.lt_succ_of_lt hpq⟩
    have hnot : p' ∉ Set.range (LeadingIdx.last q.fst) := fun ⟨a, ha⟩ ↦
      ne_of_lt hpq (congrArg (fun x ↦ x.val.fst) ha).symm
    exact (hstep_mat q.fst.succ (LeadingIdx.last q.fst q.snd) p').symm.trans <|
      (congrFun (congrFun (hproj_comm q.fst) q.snd) p').trans
        (Matrix.mul_submatrix_one_apply_eq_zero _ _ hnot)
  · intro i a₁ a₂
    have h := congrArg (fun B : Matrix (α i) (LeadingIdx α i.succ) S ↦
      B.submatrix id (LeadingIdx.last i)) (hproj_comm i)
    simp only [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp,
      ← Matrix.mul_submatrix_id_left, Matrix.submatrix_one_embedding, Matrix.mul_one] at h
    exact (hstep_mat i.succ (LeadingIdx.last i a₁) (LeadingIdx.last i a₂)).symm.trans
      (congrFun (congrFun h a₁) a₂)

/-- Every marked filtered module with finite free graded pieces and chosen finite bases is
isomorphic to a block upper triangular model. -/
theorem MarkedFilteredModule.exists_iso_ofBlockTriangular (M : MarkedFilteredModule P) :
    ∃ (A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S) (hA : A.BlockTriangular Sigma.fst)
      (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂),
      Nonempty (MarkedFilteredModule.ofBlockTriangular P b A hA hdiag ≅ M) := by
  obtain ⟨e, hincl, hproj⟩ := exists_compatible_leadingBases P b M
  obtain ⟨hstep_mat, hA, hdiag⟩ := blockTriangular_of_compatible_leadingBases P b M e hincl hproj
  exact ⟨_, hA, hdiag, ⟨isoOfCompatibleLeadingBases P b hA hdiag M e hstep_mat hincl hproj⟩⟩

end BlockMatrix

end TauCeti.FrobeniusModuleCat
