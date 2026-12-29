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
public import TauCeti.LinearAlgebra.Matrix.Block.Leading
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.CategoryTheory.Exact.KernelCokernelPair
public import TauCeti.Order.Fin.Basic

/-!
# Block-matrix models for marked filtered Frobenius modules

Fix a commutative ring `S` with shift `τ` and a finite basis `b i` indexed by `α i` for each
graded piece `P i`. A block upper triangular matrix over `Σ i, α i` with diagonal blocks given
by the system matrices of `P i` defines a marked filtered module
(`MarkedFilteredModule.ofBlockTriangular`). Two such models are isomorphic exactly when they
are related by block upper unitriangular gauge equivalence
(`MarkedFilteredModule.nonempty_iso_ofBlockTriangular_iff`). The correspondence on individual
morphisms is `MarkedFilteredModule.homEquivGauge`.

If scalar extension along `τ` preserves finite limits, every marked filtered module with
graded tuple `P` is isomorphic to such a model
(`MarkedFilteredModule.exists_iso_ofBlockTriangular`).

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

/-- Restriction to the last block, followed by interpreting its coordinates in the given basis. -/
abbrev MarkedFilteredModule.lastBlockLinearMap (i : Fin n) :
    (LeadingIdx α i.succ → S) →ₗ[S] (P i).carrier :=
  (b i).equivFun.symm.toLinearMap.comp (LinearMap.funLeft S S (LeadingIdx.last i))

open MarkedFilteredModule (lastBlockLinearMap)

omit [∀ i, DecidableEq (α i)] in
private theorem incl_comp_lastBlockLinearMap (i : Fin n) :
    (ModuleCat.ofHom (Function.ExtendByZero.linearMap S S (LeadingIdx.castSucc i)) :
      ModuleCat.of S (LeadingIdx α i.castSucc → S) ⟶ ModuleCat.of S (LeadingIdx α i.succ → S)) ≫
      ModuleCat.ofHom (lastBlockLinearMap P b i) = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext fun v ↦ (b i).equivFun.injective <| by
    -- In basis coordinates the projection of an extended vector is its last block.
    change (b i).equivFun ((b i).equivFun.symm _) = (b i).equivFun 0
    rw [LinearEquiv.apply_symm_apply, map_zero]
    funext a
    exact (LeadingIdx.extendByZero_castSucc_apply i v (LeadingIdx.last i a)).trans
      (dite_eq_right (lt_irrefl _))

omit [∀ i, DecidableEq (α i)] in
private theorem shortExact_lastBlock (i : Fin n) :
    (ShortComplex.mk (ModuleCat.ofHom (Function.ExtendByZero.linearMap S S (LeadingIdx.castSucc i)))
      (ModuleCat.ofHom (lastBlockLinearMap P b i))
      (incl_comp_lastBlockLinearMap P b i)).ShortExact := by
  let rMap : ModuleCat.of S (LeadingIdx α i.succ → S) ⟶
      ModuleCat.of S (LeadingIdx α i.castSucc → S) :=
    ModuleCat.ofHom (LinearMap.funLeft S S (LeadingIdx.castSucc i))
  let sMap : (P i).carrier ⟶ ModuleCat.of S (LeadingIdx α i.succ → S) :=
    ModuleCat.ofHom ((Function.ExtendByZero.linearMap S S (LeadingIdx.last i)).comp
      (b i).equivFun.toLinearMap)
  exact ShortComplex.Splitting.shortExact
    { r := rMap, s := sMap
      f_r := ModuleCat.hom_ext <| LinearMap.ext fun v ↦
        Function.ExtendByZero.funLeft_linearMap S (LeadingIdx.castSucc i).injective v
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
        exact LeadingIdx.extendByZero_castSucc_add_extendByZero_last i _ p }

/-- The system with coordinates in a leading block of a block triangular matrix. -/
abbrev MarkedFilteredModule.leadingStep (G : blockTriangularGroup S (@Sigma.fst (Fin n) α))
    (k : Fin (n + 1)) : FrobeniusModuleCat τ :=
  ofSystemMatrix τ (P := ModuleCat.of S (LeadingIdx α k → S))
    (Pi.basisFun S (LeadingIdx α k))
    (leadingBlock (fun j : Fin n ↦ j.val < k.val)
      (Fin.isLowerSet_iff_exists_eq_setOf_val_lt.mpr ⟨_, rfl⟩) G)

open MarkedFilteredModule (leadingStep)

private theorem leadingStep_incl_comm (A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S)
    (hA : A.BlockTriangular Sigma.fst) (G : blockTriangularGroup S (@Sigma.fst (Fin n) α))
    (hG : (G.val : Matrix _ _ S) = A) (i : Fin n) :
    let f := ModuleCat.ofHom (Function.ExtendByZero.linearMap S S (LeadingIdx.castSucc i))
    (ModuleCat.extendScalars τ).map f ≫ (leadingStep (τ := τ) G i.succ).linearization.hom =
      (leadingStep (τ := τ) G i.castSucc).linearization.hom ≫ f := by
  intro f
  apply (map_comp_linearization_hom_iff_toMatrix (M := leadingStep G i.castSucc)
    (N := leadingStep G i.succ) (Pi.basisFun S _) (Pi.basisFun S _) f).mpr
  rw [systemMatrix_ofSystemMatrix, systemMatrix_ofSystemMatrix, coe_leadingBlock,
    coe_leadingBlock, hG]
  -- Both leading steps have function spaces as carriers in these bases.
  change (LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
      (Function.ExtendByZero.linearMap S S (LeadingIdx.castSucc i))).map τ *
      A.submatrix Subtype.val Subtype.val =
    A.submatrix Subtype.val Subtype.val *
      LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
        (Function.ExtendByZero.linearMap S S (LeadingIdx.castSucc i))
  simp only [Function.ExtendByZero.toMatrix_linearMap, Matrix.map_submatrix_one]
  exact (hA.submatrix_mul_inclusion_castSucc i).symm

private theorem leadingStep_proj_comm (A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S)
    (hA : A.BlockTriangular Sigma.fst) (G : blockTriangularGroup S (@Sigma.fst (Fin n) α))
    (hG : (G.val : Matrix _ _ S) = A) (i : Fin n)
    (hdiag : ∀ a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂) :
    (ModuleCat.extendScalars τ).map (ModuleCat.ofHom (lastBlockLinearMap P b i)) ≫
        (P i).linearization.hom =
      (leadingStep (τ := τ) G i.succ).linearization.hom ≫
        ModuleCat.ofHom (lastBlockLinearMap P b i) := by
  refine (map_comp_linearization_hom_iff_systemMatrix_submatrix
    (M := leadingStep G i.succ) (N := P i) (Pi.basisFun S _) (b i)
    (ModuleCat.ofHom (lastBlockLinearMap P b i)) (LeadingIdx.last i) ?_).mpr ?_
  · intro a p
    -- The leading step is presented in the standard basis of the coordinate module.
    change (b i).repr (lastBlockLinearMap P b i (Pi.basisFun S _ p)) a = _
    dsimp only [lastBlockLinearMap]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
  · rw [systemMatrix_ofSystemMatrix, coe_leadingBlock, hG]
    exact hA.submatrix_last_eq_mul_submatrix_one i _ hdiag

private theorem leadingStep_shortExact (G : blockTriangularGroup S (@Sigma.fst (Fin n) α))
    (i : Fin n) (f : leadingStep (τ := τ) G i.castSucc ⟶ leadingStep (τ := τ) G i.succ)
    (g : leadingStep (τ := τ) G i.succ ⟶ P i) (hfg : f ≫ g = 0)
    (hf : f.hom.f = ModuleCat.ofHom (Function.ExtendByZero.linearMap S S (LeadingIdx.castSucc i)))
    (hg : g.hom.f = ModuleCat.ofHom (lastBlockLinearMap P b i)) :
    (ShortComplex.mk f g hfg).ShortExact := by
  apply CategoryTheory.ShortComplex.ShortExact.of_map (forget τ)
  let L := ShortComplex.mk
    (ModuleCat.ofHom (Function.ExtendByZero.linearMap S S (LeadingIdx.castSucc i)))
    (ModuleCat.ofHom (lastBlockLinearMap P b i)) (incl_comp_lastBlockLinearMap P b i)
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := L)
    (S₂ := (ShortComplex.mk f g hfg).map (forget τ)) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_)
    (shortExact_lastBlock P b i)
  · -- Unfold the mapped complex to identify its first arrow with the coordinate inclusion.
    change 𝟙 _ ≫ (forget τ).map f = L.f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, forget_map, hf]
  · -- Unfold the mapped complex to identify its second arrow with the last-block projection.
    change 𝟙 _ ≫ (forget τ).map g = L.g ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, forget_map, hg]

/-- Construct a marked filtered module with graded tuple `P` from a block upper triangular matrix
whose diagonal blocks are the system matrices of `P i` in the bases `b i`. -/
-- Exposed so that `(ofBlockTriangular ...).step k` is definitionally `ofSystemMatrix ...`.
@[expose] def MarkedFilteredModule.ofBlockTriangular
    (A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S) (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂) :
    MarkedFilteredModule P :=
  let hu := hA.isUnit_iff_forall_isUnit_blockDiag'.mpr fun i ↦ by
    rw [show A.blockDiag' i = ((P i).systemMatrix (b i)).val from Matrix.ext (hdiag i)]
    exact ((P i).systemMatrix (b i)).isUnit
  let G : blockTriangularGroup S (@Sigma.fst (Fin n) α) :=
    ⟨hu.unit, mem_blockTriangularGroup_iff.mpr hA⟩
  let inclHom (i : Fin n) := homMk
    (ModuleCat.ofHom (Function.ExtendByZero.linearMap S S (LeadingIdx.castSucc i)))
    (by exact leadingStep_incl_comm A hA G hu.unit_spec i)
  let projHom (i : Fin n) := homMk (ModuleCat.ofHom (lastBlockLinearMap P b i))
    (by exact leadingStep_proj_comm P b A hA G hu.unit_spec i (hdiag i))
  let inclProjPf (i : Fin n) : inclHom i ≫ projHom i = 0 :=
    FrobeniusModuleCat.hom_ext <| by
      rw [comp_hom_f, zero_hom_f, homMk_hom_f, homMk_hom_f]
      exact incl_comp_lastBlockLinearMap P b i
  { step := leadingStep G, incl := inclHom, proj := projHom, incl_proj := inclProjPf
    isZero_zero := (forget τ).isZero_of_isZero_obj <|
      ModuleCat.isZero_iff_subsingleton.mpr <|
        have : IsEmpty (LeadingIdx α 0) := ⟨fun p ↦ Nat.not_lt_zero _ p.property⟩
        inferInstanceAs (Subsingleton (LeadingIdx α 0 → S))
    shortExact := fun i ↦ by
      exact leadingStep_shortExact P b G i (inclHom i) (projHom i) (inclProjPf i)
        (homMk_hom_f _ _) (homMk_hom_f _ _) }

/-- Each filtration step is the coordinate module on the leading blocks. -/
@[simp] theorem MarkedFilteredModule.ofBlockTriangular_step_carrier
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (k : Fin (n + 1)) :
    ((MarkedFilteredModule.ofBlockTriangular P b A hA hdiag).step k).carrier =
      ModuleCat.of S (LeadingIdx α k → S) := (rfl)

/-- The step-`k` system matrix is the corresponding leading submatrix. -/
@[simp] theorem MarkedFilteredModule.ofBlockTriangular_step_systemMatrix
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (k : Fin (n + 1)) :
    (((MarkedFilteredModule.ofBlockTriangular P b A hA hdiag).step k).systemMatrix
      (Pi.basisFun S (LeadingIdx α k))).val = A.submatrix Subtype.val Subtype.val := by
  dsimp only [MarkedFilteredModule.ofBlockTriangular, leadingStep]
  rw [systemMatrix_ofSystemMatrix, coe_leadingBlock, Matrix.toBlock_def, IsUnit.unit_spec]

/-- The filtration inclusion extends the vector of earlier coordinates by zero. -/
theorem MarkedFilteredModule.ofBlockTriangular_incl_hom_f
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (i : Fin n) :
    ((MarkedFilteredModule.ofBlockTriangular P b A hA hdiag).incl i).hom.f =
      ModuleCat.ofHom (Function.ExtendByZero.linearMap S S (LeadingIdx.castSucc i)) :=
  homMk_hom_f _ _

/-- The inclusion keeps the earlier coordinates and vanishes on the new block. -/
@[simp] theorem MarkedFilteredModule.ofBlockTriangular_incl_apply
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (i : Fin n) (v : LeadingIdx α i.castSucc → S) (p : LeadingIdx α i.succ) :
    ((MarkedFilteredModule.ofBlockTriangular P b A hA hdiag).incl i).hom.f v p =
      if h : p.val.fst.val < i.val then v ⟨p.val, h⟩ else 0 := by
  rw [MarkedFilteredModule.ofBlockTriangular_incl_hom_f]
  exact LeadingIdx.extendByZero_castSucc_apply i v p

/-- The filtration projection reads the last block in the given basis. -/
theorem MarkedFilteredModule.ofBlockTriangular_proj_hom_f
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (i : Fin n) :
    ((ofBlockTriangular P b A hA hdiag).proj i).hom.f =
      ModuleCat.ofHom (lastBlockLinearMap P b i) :=
  homMk_hom_f _ _

/-- The projection interprets the last block as coordinates in the given basis. -/
@[simp↓] theorem MarkedFilteredModule.ofBlockTriangular_proj_apply
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (i : Fin n) (v : LeadingIdx α i.succ → S) :
    ((ofBlockTriangular P b A hA hdiag).proj i).hom.f v =
      (b i).equivFun.symm (fun a ↦ v (LeadingIdx.last i a)) := by
  calc
    _ = (ModuleCat.ofHom (lastBlockLinearMap P b i)) v :=
      congrArg (fun f : ModuleCat.of S (LeadingIdx α i.succ → S) ⟶ (P i).carrier ↦ f v)
        (ofBlockTriangular_proj_hom_f P b hA hdiag i)
    _ = _ := by
      rw [ModuleCat.ofHom_apply, lastBlockLinearMap, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      exact congrArg (b i).equivFun.symm (funext fun _ ↦ LinearMap.funLeft_apply ..)

/-- The coordinates of the projected vector are its last-block entries. -/
theorem MarkedFilteredModule.repr_ofBlockTriangular_proj_apply
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (i : Fin n) (v : LeadingIdx α i.succ → S) (a : α i) :
    (b i).repr (((MarkedFilteredModule.ofBlockTriangular P b A hA hdiag).proj i).hom.f v) a =
      v (LeadingIdx.last i a) := by
  rw [ofBlockTriangular_proj_apply, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- The filtration inclusion transports a vector supported on a single coordinate to the
same coordinate in the next leading block. -/
@[simp] theorem MarkedFilteredModule.ofBlockTriangular_incl_single
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (i : Fin n) (p : LeadingIdx α i.castSucc) (c : S) :
    ((ofBlockTriangular P b A hA hdiag).incl i).hom.f (Pi.single p c) =
      Pi.single (LeadingIdx.castSucc i p) c := by
  rw [ofBlockTriangular_incl_hom_f]
  exact Function.ExtendByZero.linearMap_single S (LeadingIdx.castSucc i).injective p c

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
        (e.stepMap i.succ).hom.f.hom q (LeadingIdx.castSucc i p) =
      if hq : q.val.fst.val < i.val then
        LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
          (e.stepMap i.castSucc).hom.f.hom ⟨q.val, hq⟩ p
      else 0 := by
  have hc := congrArg (fun φ ↦
    φ.hom.f (Pi.basisFun S (LeadingIdx α i.castSucc) p) q) (e.comm_incl i)
  let f₁ : (LeadingIdx α i.succ → S) →ₗ[S] (LeadingIdx α i.succ → S) := (e.stepMap i.succ).hom.f.hom
  let f₀ : (LeadingIdx α i.castSucc → S) →ₗ[S] (LeadingIdx α i.castSucc → S) :=
    (e.stepMap i.castSucc).hom.f.hom
  let w : LeadingIdx α i.castSucc → S := f₀ (Pi.basisFun S _ p)
  -- Evaluate the inclusion square using the linear maps of the two consecutive steps.
  change f₁ (((MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁).incl i).hom.f
      (Pi.basisFun S _ p)) q =
    ((MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂).incl i).hom.f w q at hc
  rw [Pi.basisFun_apply, MarkedFilteredModule.ofBlockTriangular_incl_single,
    MarkedFilteredModule.ofBlockTriangular_incl_apply P b hA₂ hdiag₂ i w q] at hc
  -- Keep the underlying linear maps named while reading their matrix entries.
  change LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) f₁ q _ =
    if hq : q.val.fst.val < i.val then
      LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) f₀ ⟨q.val, hq⟩ p else 0
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
  rw [Pi.basisFun_apply]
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
      (LeadingIdx.lastEquivSigma α).symm (LeadingIdx.lastEquivSigma α).symm
    (∀ (k : Fin (n + 1)) (q p : LeadingIdx α k),
      LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
        (e.stepMap k).hom.f.hom q p = G q.val p.val) := by
  intro G
  let C (k : Fin (n + 1)) : Matrix (LeadingIdx α k) (LeadingIdx α k) S :=
    LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) (e.stepMap k).hom.f.hom
  refine LeadingIdx.eq_of_compatible C G ?_ ?_
  · intro q p
    simp only [G, C, Matrix.submatrix_apply, LeadingIdx.lastEquivSigma_symm_apply]
  · intro i q p
    have hc := toMatrix_stepMap_comm_incl_entry P b hA₁ hdiag₁ hA₂ hdiag₂ e i
      (LeadingIdx.castSucc i q) p
    have hq : (LeadingIdx.castSucc i q).val.fst.val < i.val := q.property
    rw [dite_eq_left hq] at hc
    exact hc.symm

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
      (LeadingIdx.lastEquivSigma α).symm (LeadingIdx.lastEquivSigma α).symm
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
    rw [MarkedFilteredModule.repr_ofBlockTriangular_proj_apply,
      MarkedFilteredModule.repr_ofBlockTriangular_proj_apply] at hc
    refine (hstep i.succ (LeadingIdx.last i a) j).symm.trans ?_
    -- The leading-step matrix uses the underlying linear map `f`.
    change LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) f _ _ = _
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, hc]
    simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, Subtype.ext_iff, j]
  have hh := (homEquivMatrix (Pi.basisFun S _) (Pi.basisFun S _)
    (e.stepMap (Fin.last n))).property
  simp only [MarkedFilteredModule.ofBlockTriangular_step_systemMatrix] at hh
  let l := (LeadingIdx.lastEquivSigma α).symm
  have hr := congrArg (fun M ↦ M.submatrix l l) hh
  rw [← Matrix.submatrix_mul_equiv _ _ _ l, ← Matrix.submatrix_mul_equiv _ _ _ l] at hr
  have he := homEquivMatrix_apply (Pi.basisFun S _) (Pi.basisFun S _) (e.stepMap (Fin.last n))
  -- The system matrices use the concrete function-space carriers of the final steps.
  rw [he] at hr
  have hl : Subtype.val ∘ ⇑l = id := funext fun p ↦ by
    simp only [l, Function.comp_apply, LeadingIdx.lastEquivSigma_symm_apply, id_eq]
  simp only [Matrix.submatrix_map, Matrix.submatrix_submatrix, hl, Matrix.submatrix_id_id] at hr
  exact hr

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
        let p := fun i : Σ r : Fin n, α r ↦ i.fst.val < k.val
        have h : (G.map τ).toBlock p p * A₁.toBlock p p = A₂.toBlock p p * G.toBlock p p := by
          rw [← hA₁.toSquareBlockProp_mul hdn, ← hG.blockTriangular.toSquareBlockProp_mul hdn,
            hgauge]
        simpa only [Matrix.toBlock_def, Matrix.submatrix_map, p] using h⟩
  let hstep (k : Fin (n + 1)) (v : LeadingIdx α k → S) :
      (stepMap k).hom.f v = (G.submatrix Subtype.val Subtype.val) *ᵥ v := by
    -- Expose the linear map underlying the ModuleCat coercion before evaluating the inverse.
    change (stepMap k).hom.f.hom v = _
    dsimp only [stepMap, H]
    rw [homEquivMatrix_symm_apply_hom_f_hom (M := M₁.step k) (N := M₂.step k)
      (Pi.basisFun S _) (Pi.basisFun S _)]
    -- Use the standard bases on the coordinate function spaces of the two steps.
    change Matrix.toLin (Pi.basisFun S (LeadingIdx α k)) (Pi.basisFun S (LeadingIdx α k))
      (G.submatrix Subtype.val Subtype.val) v = _
    rw [Matrix.toLin_eq_toLin']
    exact Matrix.mulVecLin_apply _ _
  { stepMap
    comm_incl := fun i ↦ hom_ext <| ModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
      -- Write the inclusion square as a composition of the underlying module morphisms.
      change (stepMap i.succ).hom.f ((M₁.incl i).hom.f v) =
        (M₂.incl i).hom.f ((stepMap i.castSucc).hom.f v)
      refine (hstep i.succ _).trans ?_
      rw [hstep i.castSucc v, MarkedFilteredModule.ofBlockTriangular_incl_hom_f P b hA₁ hdiag₁ i,
        MarkedFilteredModule.ofBlockTriangular_incl_hom_f P b hA₂ hdiag₂ i]
      exact hG.blockTriangular.submatrix_mulVec_extendByZero_castSucc i v
    comm_proj := fun i ↦ hom_ext <| ModuleCat.hom_ext <| LinearMap.ext fun v ↦
      (b i).equivFun.injective <| funext fun a ↦ by
        let v' : LeadingIdx α i.succ → S := v
        have h1 := congrArg (fun w : LeadingIdx α i.succ → S ↦
          (b i).repr ((M₂.proj i).hom.f w) a) (hstep i.succ v')
        -- The projection square is evaluated in the coordinates of the last block.
        change (b i).repr ((M₂.proj i).hom.f ((stepMap i.succ).hom.f v')) a =
          (b i).repr ((M₁.proj i).hom.f v') a
        rw [h1, MarkedFilteredModule.repr_ofBlockTriangular_proj_apply P b hA₂ hdiag₂ i
          ((G.submatrix Subtype.val Subtype.val) *ᵥ v') a,
          MarkedFilteredModule.repr_ofBlockTriangular_proj_apply P b hA₁ hdiag₁ i v' a]
        exact hG.submatrix_mulVec_last i v' a }

namespace MarkedFilteredModule

section Gauge

variable {A₁ A₂ A₃ : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA₁ : A₁.BlockTriangular Sigma.fst)
    (hdiag₁ : ∀ i a₁ a₂, A₁ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (hA₂ : A₂.BlockTriangular Sigma.fst)
    (hdiag₂ : ∀ i a₁ a₂, A₂ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (hA₃ : A₃.BlockTriangular Sigma.fst)
    (hdiag₃ : ∀ i a₁ a₂, A₃ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)

/-- Marked morphisms correspond to intertwining block upper unitriangular matrices. -/
def homEquivGauge :
    (ofBlockTriangular P b A₁ hA₁ hdiag₁ ⟶ ofBlockTriangular P b A₂ hA₂ hdiag₂) ≃
      {G : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S //
        G.BlockUnitriangular Sigma.fst ∧ G.map τ * A₁ = A₂ * G} where
  toFun e :=
    ⟨(homEquivMatrix (Pi.basisFun S _) (Pi.basisFun S _) (e.stepMap (Fin.last n))).val.submatrix
      (LeadingIdx.lastEquivSigma α).symm (LeadingIdx.lastEquivSigma α).symm,
      by
        rw [homEquivMatrix_apply (Pi.basisFun S _) (Pi.basisFun S _) (e.stepMap (Fin.last n))]
        exact blockUnitriangular_of_leading_comm P b hA₁ hdiag₁ hA₂ hdiag₂ e⟩
  invFun G := homOfBlockUnitriangular P b hA₁ hdiag₁ hA₂ hdiag₂ G.val G.prop.1 G.prop.2
  left_inv e := by
    apply hom_ext
    intro k
    apply (homEquivMatrix (Pi.basisFun S _) (Pi.basisFun S _)).injective
    apply Subtype.ext
    dsimp only [homOfBlockUnitriangular]
    rw [Equiv.apply_symm_apply, Subtype.coe_mk,
      homEquivMatrix_apply (Pi.basisFun S _) (Pi.basisFun S _) (e.stepMap (Fin.last n)),
      homEquivMatrix_apply (Pi.basisFun S _) (Pi.basisFun S _) (e.stepMap k)]
    exact Matrix.ext fun q p ↦ (toMatrix_stepMap_eq_leading P b hA₁ hdiag₁ hA₂ hdiag₂ e k q p).symm
  right_inv G := by
    apply Subtype.ext
    dsimp only [homOfBlockUnitriangular]
    rw [Equiv.apply_symm_apply]
    ext q p
    simp only [Matrix.submatrix_apply, LeadingIdx.lastEquivSigma_symm_apply]

/-- The gauge matrix of a marked morphism is the final-step matrix reindexed to the block
indices. -/
theorem homEquivGauge_apply
    (e : ofBlockTriangular P b A₁ hA₁ hdiag₁ ⟶ ofBlockTriangular P b A₂ hA₂ hdiag₂) :
    (homEquivGauge P b hA₁ hdiag₁ hA₂ hdiag₂ e).val =
      Matrix.submatrix
        (LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) (e.stepMap (Fin.last n)).hom.f.hom)
        (LeadingIdx.lastEquivSigma α).symm (LeadingIdx.lastEquivSigma α).symm := by
  exact congrArg
    (fun m ↦ m.submatrix (LeadingIdx.lastEquivSigma α).symm (LeadingIdx.lastEquivSigma α).symm)
    (homEquivMatrix_apply (Pi.basisFun S _) (Pi.basisFun S _) (e.stepMap (Fin.last n)))

/-- An entry of the gauge matrix is the corresponding entry in the final-step matrix. -/
@[simp] theorem homEquivGauge_apply_entry
    (e : ofBlockTriangular P b A₁ hA₁ hdiag₁ ⟶ ofBlockTriangular P b A₂ hA₂ hdiag₂)
    (q p : Σ i : Fin n, α i) :
    (homEquivGauge P b hA₁ hdiag₁ hA₂ hdiag₂ e).val q p =
      LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) (e.stepMap (Fin.last n)).hom.f.hom
        ((LeadingIdx.lastEquivSigma α).symm q) ((LeadingIdx.lastEquivSigma α).symm p) := by
  rw [homEquivGauge_apply, Matrix.submatrix_apply]

/-- Every step of a marked morphism has the corresponding leading submatrix. -/
theorem toMatrix_stepMap_eq_homEquivGauge
    (e : ofBlockTriangular P b A₁ hA₁ hdiag₁ ⟶ ofBlockTriangular P b A₂ hA₂ hdiag₂)
    (k : Fin (n + 1)) :
    LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) (e.stepMap k).hom.f.hom =
      (homEquivGauge P b hA₁ hdiag₁ hA₂ hdiag₂ e).val.submatrix Subtype.val Subtype.val := by
  rw [homEquivGauge_apply]
  exact Matrix.ext (toMatrix_stepMap_eq_leading P b hA₁ hdiag₁ hA₂ hdiag₂ e k)

/-- The morphism reconstructed from a gauge acts at each step by its leading submatrix. -/
@[simp] theorem toMatrix'_stepMap_homEquivGauge_symm
    (G : {G : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S //
      G.BlockUnitriangular Sigma.fst ∧ G.map τ * A₁ = A₂ * G}) (k : Fin (n + 1)) :
    LinearMap.toMatrix'
        (((homEquivGauge P b hA₁ hdiag₁ hA₂ hdiag₂).symm G).stepMap k).hom.f.hom =
      G.val.submatrix Subtype.val Subtype.val := by
  simpa only [Equiv.apply_symm_apply, LinearMap.toMatrix_eq_toMatrix'] using
    toMatrix_stepMap_eq_homEquivGauge P b hA₁ hdiag₁ hA₂ hdiag₂
      ((homEquivGauge P b hA₁ hdiag₁ hA₂ hdiag₂).symm G) k

/-- The identity gauge is the identity matrix. -/
@[simp] theorem homEquivGauge_id :
    (homEquivGauge P b hA₁ hdiag₁ hA₁ hdiag₁ (𝟙 _)).val = 1 := by
  dsimp only [homEquivGauge, Equiv.coe_fn_mk]
  rw [id_stepMap]
  rw [homEquivMatrix_id (M := (ofBlockTriangular P b A₁ hA₁ hdiag₁).step (Fin.last n))
    (Pi.basisFun S _)]
  exact Matrix.submatrix_one_equiv _

/-- Composition multiplies gauge matrices in column-vector order. -/
theorem homEquivGauge_comp
    (e : ofBlockTriangular P b A₁ hA₁ hdiag₁ ⟶ ofBlockTriangular P b A₂ hA₂ hdiag₂)
    (f : ofBlockTriangular P b A₂ hA₂ hdiag₂ ⟶ ofBlockTriangular P b A₃ hA₃ hdiag₃) :
    (homEquivGauge P b hA₁ hdiag₁ hA₃ hdiag₃ (e ≫ f)).val =
      (homEquivGauge P b hA₂ hdiag₂ hA₃ hdiag₃ f).val *
        (homEquivGauge P b hA₁ hdiag₁ hA₂ hdiag₂ e).val := by
  dsimp only [homEquivGauge, Equiv.coe_fn_mk]
  rw [comp_stepMap]
  rw [homEquivMatrix_comp (Pi.basisFun S _) (Pi.basisFun S _) (Pi.basisFun S _)
    (e.stepMap (Fin.last n)) (f.stepMap (Fin.last n)),
    ← Matrix.submatrix_mul_equiv _ _ _ (LeadingIdx.lastEquivSigma α).symm]

end Gauge

end MarkedFilteredModule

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
  by
    let E := MarkedFilteredModule.homEquivGauge P b hA₁ hdiag₁ hA₂ hdiag₂
    constructor
    · rintro ⟨e⟩
      exact ⟨_, (E e.hom).property⟩
    · rintro ⟨G, hG, hcomm⟩
      let g := E.symm ⟨G, hG, hcomm⟩
      have hi (k : Fin (n + 1)) : IsIso (g.stepMap k) := by
        have hu : IsUnit (LinearMap.toMatrix' (g.stepMap k).hom.f.hom) := by
          unfold g E
          rw [MarkedFilteredModule.toMatrix'_stepMap_homEquivGauge_symm]
          exact (Matrix.isUnit_iff_isUnit_det _).mpr
            (hG.submatrix Subtype.val_injective).isUnit_det
        have : IsIso ((forget τ).map (g.stepMap k)) :=
          (ConcreteCategory.isIso_iff_bijective _).mpr
            ((Module.End.isUnit_iff _).mp (LinearMap.isUnit_toMatrix'_iff.mp hu))
        exact isIso_of_reflects_iso _ (forget τ)
      exact ⟨MarkedFilteredModule.isoMk (fun k ↦ asIso (g.stepMap k)) g.comm_incl g.comm_proj⟩

omit [∀ i, Fintype (α i)] in
private lemma compatibleLeadingBasis_proj_repr (M : MarkedFilteredModule P)
    (e : ∀ k : Fin (n + 1), Module.Basis (LeadingIdx α k) S (M.step k).carrier)
    (hincl : ∀ (i : Fin n) (p : LeadingIdx α i.castSucc),
      (M.incl i).hom.f (e i.castSucc p) = e i.succ (LeadingIdx.castSucc i p))
    (hproj : ∀ (i : Fin n) (a : α i),
      (M.proj i).hom.f (e i.succ (LeadingIdx.last i a)) = b i a)
    (i : Fin n) (a : α i) (p : LeadingIdx α i.succ) :
    (b i).repr ((M.proj i).hom.f (e i.succ p)) a =
      (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix (LeadingIdx.last i) id
        a p := by
  by_cases hp : p.val.fst.val < i.val
  · have hz : (M.proj i).hom.f (e i.succ p) = 0 := by
      have hi := hincl i ⟨p.val, hp⟩
      have hold : LeadingIdx.castSucc i ⟨p.val, hp⟩ = p := by
        apply Subtype.ext
        simp
      rw [hold] at hi
      rw [← hi]
      exact M.proj_apply_incl i (e i.castSucc ⟨p.val, hp⟩)
    have hne : LeadingIdx.last i a ≠ p := fun heq ↦
      ne_of_lt hp (congrArg (fun x ↦ x.val.fst.val) heq.symm)
    simp [hz, hne]
  · obtain ⟨c, rfl⟩ := LeadingIdx.eq_last_of_not_lt i p hp
    rw [hproj i c]
    simp [Matrix.one_apply, (b i).repr_self, Finsupp.single_apply,
      (LeadingIdx.last i).injective.eq_iff]

/-- Compatible leading bases whose step matrices come from one block upper triangular matrix
identify the block-matrix model with the marked filtered module. -/
def MarkedFilteredModule.isoOfCompatibleLeadingBases
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (M : MarkedFilteredModule P)
    (e : ∀ k : Fin (n + 1), Module.Basis (LeadingIdx α k) S (M.step k).carrier)
    (hmat : ∀ (k : Fin (n + 1)) (q p : LeadingIdx α k),
      ((M.step k).systemMatrix (e k)).val q p = A q.val p.val)
    (hincl : ∀ (i : Fin n) (p : LeadingIdx α i.castSucc),
      (M.incl i).hom.f (e i.castSucc p) = e i.succ (LeadingIdx.castSucc i p))
    (hproj : ∀ (i : Fin n) (a : α i),
      (M.proj i).hom.f (e i.succ (LeadingIdx.last i a)) = b i a) :
    MarkedFilteredModule.ofBlockTriangular P b A hA hdiag ≅ M := by
  let M₀ := MarkedFilteredModule.ofBlockTriangular P b A hA hdiag
  have hstepMatrix (k : Fin (n + 1)) :
      ((M₀.step k).systemMatrix (Pi.basisFun S (LeadingIdx α k))).val =
        ((M.step k).systemMatrix (e k)).val := by
    rw [MarkedFilteredModule.ofBlockTriangular_step_systemMatrix]
    exact Matrix.ext fun q p ↦ (hmat k q p).symm
  let isoStep (k : Fin (n + 1)) : M₀.step k ≅ M.step k :=
    isoOfSystemMatrixEq (Pi.basisFun S (LeadingIdx α k)) (e k) (hstepMatrix k)
  have hiso_apply (k : Fin (n + 1)) (v : LeadingIdx α k → S) :
      (isoStep k).hom.hom.f v =
        (Pi.basisFun S (LeadingIdx α k)).equiv (e k) (Equiv.refl _) v := by
    have h := isoOfSystemMatrixEq_hom_hom_f (M := M₀.step k)
      (Pi.basisFun S (LeadingIdx α k)) (e k) (hstepMatrix k)
    exact congrArg (fun f : (M₀.step k).carrier ⟶ (M.step k).carrier ↦ f v) h
  refine MarkedFilteredModule.isoMk isoStep
    (fun i ↦ FrobeniusModuleCat.hom_ext <| ModuleCat.hom_ext <|
      (Pi.basisFun S (LeadingIdx α i.castSucc)).ext fun p ↦ by
      let w : LeadingIdx α i.succ → S := (M₀.incl i).hom.f (Pi.basisFun S _ p)
      have h1 := hiso_apply i.succ w
      have h2 := congrArg (M.incl i).hom.f (hiso_apply i.castSucc (Pi.basisFun S _ p))
      -- Evaluate the composite of the step isomorphism and inclusion on the basis vector.
      change (isoStep i.succ).hom.hom.f w =
        (M.incl i).hom.f ((isoStep i.castSucc).hom.hom.f (Pi.basisFun S _ p))
      rw [h1, h2, Module.Basis.equiv_apply, Equiv.refl_apply, hincl i p]
      have hw : w = Pi.basisFun S (LeadingIdx α i.succ) (LeadingIdx.castSucc i p) := by
        dsimp only [w, M₀]
        rw [Pi.basisFun_apply, Pi.basisFun_apply]
        exact MarkedFilteredModule.ofBlockTriangular_incl_single P b hA hdiag i p 1
      rw [hw, Module.Basis.equiv_apply, Equiv.refl_apply])
    (fun i ↦ FrobeniusModuleCat.hom_ext <| ModuleCat.hom_ext <|
      (Pi.basisFun S (LeadingIdx α i.succ)).ext fun p ↦ by
        -- Evaluate the composites of the projection square on a basis vector.
        change (M.proj i).hom.f ((isoStep i.succ).hom.hom.f (Pi.basisFun S _ p)) =
          (M₀.proj i).hom.f (Pi.basisFun S _ p)
        rw [hiso_apply i.succ, Module.Basis.equiv_apply, Equiv.refl_apply]
        apply (b i).repr.injective
        ext a
        rw [compatibleLeadingBasis_proj_repr P b M e hincl hproj,
          MarkedFilteredModule.repr_ofBlockTriangular_proj_apply]
        simp only [Matrix.submatrix_apply, Matrix.one_apply, Pi.basisFun_apply,
          Pi.single_apply, id_eq, eq_comm])

/-- The realization associated to compatible leading bases sends a coordinate basis vector
at each step to the corresponding vector of the chosen basis. -/
@[simp↓] theorem MarkedFilteredModule.isoOfCompatibleLeadingBases_hom_stepMap_apply_single
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (M : MarkedFilteredModule P)
    (e : ∀ k : Fin (n + 1), Module.Basis (LeadingIdx α k) S (M.step k).carrier)
    (hmat : ∀ (k : Fin (n + 1)) (q p : LeadingIdx α k),
      ((M.step k).systemMatrix (e k)).val q p = A q.val p.val)
    (hincl : ∀ (i : Fin n) (p : LeadingIdx α i.castSucc),
      (M.incl i).hom.f (e i.castSucc p) = e i.succ (LeadingIdx.castSucc i p))
    (hproj : ∀ (i : Fin n) (a : α i),
      (M.proj i).hom.f (e i.succ (LeadingIdx.last i a)) = b i a)
    (k : Fin (n + 1)) (p : LeadingIdx α k) :
    ((M.isoOfCompatibleLeadingBases P b hA hdiag e hmat hincl hproj).hom.stepMap k).hom.f
        (Pi.single p 1) =
      e k p := by
  simp only [MarkedFilteredModule.isoOfCompatibleLeadingBases,
    MarkedFilteredModule.isoMk_hom_stepMap]
  rw [isoOfSystemMatrixEq_hom_hom_f
    (M := (MarkedFilteredModule.ofBlockTriangular P b A hA hdiag).step k)
    (Pi.basisFun S (LeadingIdx α k)) (e k)]
  rw [← Pi.basisFun_apply]
  exact Module.Basis.equiv_apply _ _ _ _

variable [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} τ)]

private def extendLeadingBasis (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective S (P i).carrier]
    (ePrev : Module.Basis (LeadingIdx α i.castSucc) S (M.step i.castSucc).carrier) :
    Module.Basis (LeadingIdx α i.succ) S (M.step i.succ).carrier :=
  ((ePrev.prod (b i)).map (M.stepCarrierIsoProd i).toLinearEquiv.symm).reindex
    (LeadingIdx.sumEquiv i)

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
private lemma extendLeadingBasis_incl (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective S (P i).carrier]
    (ePrev : Module.Basis (LeadingIdx α i.castSucc) S (M.step i.castSucc).carrier)
    (p : LeadingIdx α i.castSucc) :
    (M.incl i).hom.f (ePrev p) =
      extendLeadingBasis P b M i ePrev (LeadingIdx.castSucc i p) := by
  simp only [extendLeadingBasis, Module.Basis.reindex_apply,
    LeadingIdx.sumEquiv_symm_apply_castSucc, Module.Basis.map_apply, Module.Basis.prod_apply,
    Sum.elim_inl, Function.comp_apply,
    LinearMap.inl_apply]
  rw [Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply, Iso.symm_hom,
    M.stepCarrierIsoProd_inv_apply, map_zero, add_zero]

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
private lemma extendLeadingBasis_proj (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective S (P i).carrier]
    (ePrev : Module.Basis (LeadingIdx α i.castSucc) S (M.step i.castSucc).carrier) (a : α i) :
    (M.proj i).hom.f (extendLeadingBasis P b M i ePrev (LeadingIdx.last i a)) =
      b i a := by
  simp only [extendLeadingBasis, Module.Basis.reindex_apply, LeadingIdx.sumEquiv_symm_apply_last,
    Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
    LinearMap.inr_apply]
  -- The inverse linear equivalence evaluates as the underlying inverse morphism.
  change (M.proj i).hom.f ((M.stepCarrierIsoProd i).inv (0, b i a)) = _
  rw [M.stepCarrierIsoProd_inv_apply, map_zero, zero_add, M.proj_apply_stepCarrierSection]

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
/-- If scalar extension along `τ` preserves finite limits, a marked filtered module with
bases on the graded pieces admits leading bases compatible with the filtration inclusions
and projections. -/
theorem MarkedFilteredModule.exists_compatible_leadingBases (M : MarkedFilteredModule P) :
    ∃ (e : ∀ k : Fin (n + 1), Module.Basis (LeadingIdx α k) S (M.step k).carrier),
      (∀ (i : Fin n) (p : LeadingIdx α i.castSucc),
        (M.incl i).hom.f (e i.castSucc p) = e i.succ (LeadingIdx.castSucc i p)) ∧
      (∀ (i : Fin n) (a : α i),
        (M.proj i).hom.f (e i.succ (LeadingIdx.last i a)) = b i a) := by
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
/-- Compatible leading bases determine a block upper triangular matrix whose leading submatrices
are the step matrices and whose diagonal blocks are the matrices of the marked graded pieces. -/
theorem MarkedFilteredModule.blockTriangular_of_compatible_leadingBases (M : MarkedFilteredModule P)
    (e : ∀ k : Fin (n + 1), Module.Basis (LeadingIdx α k) S (M.step k).carrier)
    (hincl : ∀ (i : Fin n) (p : LeadingIdx α i.castSucc),
      (M.incl i).hom.f (e i.castSucc p) = e i.succ (LeadingIdx.castSucc i p))
    (hproj : ∀ (i : Fin n) (a : α i),
      (M.proj i).hom.f (e i.succ (LeadingIdx.last i a)) = b i a) :
    let A := ((M.step (Fin.last n)).systemMatrix
      ((e (Fin.last n)).reindex (LeadingIdx.lastEquivSigma α))).val
    (∀ (k : Fin (n + 1)) (q p : LeadingIdx α k),
      ((M.step k).systemMatrix (e k)).val q p = A q.val p.val) ∧
      A.BlockTriangular Sigma.fst ∧
      ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂ := by
  intro A
  let C (k : Fin (n + 1)) : Matrix (LeadingIdx α k) (LeadingIdx α k) S :=
    ((M.step k).systemMatrix (e k)).val
  have hstep_mat := LeadingIdx.eq_of_compatible C A
    (fun q p ↦ by
      simpa only [LeadingIdx.lastEquivSigma_symm_apply] using
        (systemMatrix_reindex_apply (e (Fin.last n))
          (LeadingIdx.lastEquivSigma α) q.val p.val).symm)
    (fun i q p ↦ systemMatrix_apply_eq_of_map_basis (e i.castSucc) (e i.succ) (M.incl i)
      (LeadingIdx.castSucc i) (hincl i) q p)
  have hproj_comm (i : Fin n) :
      (((M.step i.succ).systemMatrix (e i.succ)).val).submatrix (LeadingIdx.last i) id =
        ((P i).systemMatrix (b i)).val *
          (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix
            (LeadingIdx.last i) id := by
    exact (map_comp_linearization_hom_iff_systemMatrix_submatrix
      (e i.succ) (b i) (M.proj i).hom.f (LeadingIdx.last i)
      (compatibleLeadingBasis_proj_repr P b M e hincl hproj i)).mp
        (map_hom_f_comp_linearization_hom (M.proj i))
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

/-- If scalar extension along `τ` preserves finite limits, every marked filtered module
with finite free graded pieces and chosen finite bases is isomorphic to a block upper triangular
model. -/
theorem MarkedFilteredModule.exists_iso_ofBlockTriangular (M : MarkedFilteredModule P) :
    ∃ (A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S) (hA : A.BlockTriangular Sigma.fst)
      (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂),
      Nonempty (MarkedFilteredModule.ofBlockTriangular P b A hA hdiag ≅ M) := by
  obtain ⟨e, hincl, hproj⟩ := MarkedFilteredModule.exists_compatible_leadingBases P b M
  obtain ⟨hstep_mat, hA, hdiag⟩ := M.blockTriangular_of_compatible_leadingBases P b e hincl hproj
  exact ⟨_, hA, hdiag, ⟨M.isoOfCompatibleLeadingBases P b hA hdiag e hstep_mat hincl hproj⟩⟩

end BlockMatrix

end TauCeti.FrobeniusModuleCat
