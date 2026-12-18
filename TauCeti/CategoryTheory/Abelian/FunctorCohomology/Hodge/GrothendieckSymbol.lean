/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.AffineSpace
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle
public import TauCeti.CategoryTheory.Subfunctor.Basic
import TauCeti.Algebra.Category.Grp.Adjunctions
import TauCeti.LinearAlgebra.Matrix.Determinant.DotProductMinor
import TauCeti.RingTheory.Ideal.Maps

/-!
# Grothendieck's symbol `[dT/T]` in Hodge cohomology

Let `k` be a commutative ring and `d` a natural number. Write `𝔸^d` for affine `d`-space as a
functor on `k`-algebras and `𝔸^d ∖ 0` for its subfunctor of unimodular vectors
(`TauCeti.CommAlgCat.unimodular`). Grothendieck's symbol is the class
```
  [dT/T] ∈ H^d_Hdg(𝔸^d, 𝔸^d ∖ 0)
```
of the cocycle `(v, l_1, …, l_d) ↦ det(l_1, …, l_d) · dT_1 ∧ ⋯ ∧ dT_d` on points `v` of `𝔸^d`
with values in square-zero extensions `A ⊕ A^ι` and witnesses `l_j` with `l_j(v) = 1`. A point
has a witness exactly when it is unimodular, so `CategoryTheory.Witnessed.cocycleClass` turns
this cocycle into a class relative to `𝔸^d ∖ 0`. The witnesses are taken among `d`-tuples in
`A ⊕ A^ι`, and only their components in `A` enter the relation and the cocycle.

## Main definitions

* `TauCeti.CommAlgCat.HodgePair.symbolRel d`: the witness relation `l(v) = 1` between `d`-tuples
  `v` and `l` in the square-zero extensions, read on the components in the base algebra.
* `TauCeti.CommAlgCat.HodgePair.symbolCochain d`: the cochain
  `(v, l_1, …, l_d) ↦ det(l_1, …, l_d) · (v_1)_ι ∧ ⋯ ∧ (v_d)_ι`.
* `TauCeti.CommAlgCat.HodgePair.symbolCocycle d`: the induced map on the cokernel of the
  witnessed boundary `CategoryTheory.Witnessed.boundary`.
* `TauCeti.CommAlgCat.HodgePair.symbolClass d`: the symbol `[dT/T]`, a class in the Hodge
  cohomology (`CategoryTheory.Functor.HodgeCohomology`) of `ℤ[𝔸^d] / ℤ[𝔸^d ∖ 0]` in degree `d`.

## Main results

* `TauCeti.CommAlgCat.HodgePair.exists_symbolRel`: every unimodular point has a witness.
* `TauCeti.CommAlgCat.HodgePair.symbolCochain_app_freeMk`: the value of the cochain on a generator.
* `TauCeti.CommAlgCat.HodgePair.boundary_comp_symbolCochain`: the cochain is a cocycle, by the
  vanishing of the alternating sum of maximal minors
  (`Matrix.sum_neg_one_pow_mul_det_submatrix_succAbove_id_eq_zero_of_dotProduct_eq_one`).
* `TauCeti.CommAlgCat.HodgePair.toExt_symbolClass`,
  `TauCeti.CommAlgCat.HodgePair.symbolClass_def`: the symbol is the cocycle class of
  `symbolCocycle d`, transported along the identification
  `CategoryTheory.Subfunctor.whiskerLeftCokernelFreeIso` of `ℤ[𝔸^d] / ℤ[𝔸^d ∖ 0]` restricted to
  Hodge pairs with the relative chains of the restricted subfunctor.

## References

* R. Hartshorne, *Residues and Duality*, Lecture Notes in Math. 20, Springer, 1966, III.9
  (Grothendieck's residue symbol). The cocycle presentation here follows [ShortProof].
* [ShortProof]: Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean`, declarations `New.Variety.jouanolouRel`,
  `New.Variety.exists_jouanolouRel_of_unimodular`, `New.Variety.detCochain`,
  `New.Variety.detCocycle`, `New.Variety.volumeForm`, `New.Variety.symbolClass`; generalized from
  fields to commutative rings, with the witnesses taken in the square-zero extensions.
-/

public section

open CategoryTheory Limits MonoidalCategory Abelian TauCeti.Abelian TauCeti.FunctorOfPoints
open TrivSqZeroExt

universe t u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k]

/-- Affine `d`-space evaluated on the square-zero extensions `A ⊕ A^ι` of Hodge pairs. -/
local notation "𝔸ₕ" d:max =>
  sqZeroExt ⋙ opOp (_root_.CommAlgCat _) ⋙ affineSpaceFunctor _ (Fin d)

/-- The witness relation of Grothendieck's symbol: pairs `(v, l)` of `d`-tuples in `A ⊕ A^ι`
whose components in `A` satisfy `l(v) = ∑ j, l_j v_j = 1`. -/
def symbolRel (d : ℕ) : Subfunctor ((𝔸ₕ d) ⊗ (𝔸ₕ d) : HodgePair.{u} k ⥤ Type u) where
  obj X := {p | (fun j ↦ (p.2 j).fst) ⬝ᵥ (fun j ↦ (p.1 j).fst) = 1}
  map {X Y} f p hp := by
    -- `(𝔸ₕ d ⊗ 𝔸ₕ d).map f` is `(sqZeroExt.map f).hom` on each coordinate by definition, but the
    -- tensor of type-valued functors and `affineSpaceFunctor` expose no lemma rewriting to it.
    change (fun j ↦ ((sqZeroExt.map f).hom (p.2 j)).fst) ⬝ᵥ
      (fun j ↦ ((sqZeroExt.map f).hom (p.1 j)).fst) = 1
    refine Eq.trans ?_ ((congrArg f.alg.hom hp).trans (map_one _))
    simp only [dotProduct, map_sum, map_mul]
    exact Finset.sum_congr rfl fun j _ ↦
      congrArg₂ (· * ·) (AlgHom.fst_trivSqZeroExtMapAlgHom f.alg.hom f.mod (p.2 j))
        (AlgHom.fst_trivSqZeroExtMapAlgHom f.alg.hom f.mod (p.1 j))

/-- Membership in `symbolRel d`. -/
@[simp]
lemma mem_symbolRel_iff {d : ℕ} {X : HodgePair.{u} k} {p : ((𝔸ₕ d) ⊗ (𝔸ₕ d)).obj X} :
    p ∈ (symbolRel d).obj X ↔ (fun j ↦ (p.2 j).fst) ⬝ᵥ (fun j ↦ (p.1 j).fst) = 1 :=
  Iff.rfl

/-- Every unimodular `d`-tuple `v` in `A ⊕ A^ι` has a witness for `symbolRel d`: the components of
`v` in `A` generate the unit ideal, so some `l ∈ A^d` has `l(v) = 1`. -/
lemma exists_symbolRel (d : ℕ) (X : HodgePair.{u} k) (v : (𝔸ₕ d).obj X)
    (hv : v ∈ ((unimodular k (Fin d)).whiskerLeft sqZeroExt).obj X) :
    ∃ l : (𝔸ₕ d).obj X, (v, l) ∈ (symbolRel d).obj X := by
  have h_top := Ideal.span_range_comp_eq_top (fstHom k X.baseAlg (X.Index → X.baseAlg)).toRingHom
    ((mem_unimodular_iff k).mp ((Subfunctor.mem_whiskerLeft_obj_iff _ _ _).mp hv))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (h_top.ge Submodule.mem_top)
  exact ⟨fun j ↦ inl (c j), mem_symbolRel_iff.mpr (by simp only [dotProduct, fst_inl]; exact hc)⟩

/-- The value of the cochain of Grothendieck's symbol on a generator `(v, l_1, …, l_d)`. -/
private noncomputable def symbolCochainFun (d : ℕ) (X : HodgePair.{u} k)
    (t : (Witnessed.functor (symbolRel (k := k) d) d).obj X) :
    ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg) :=
  Matrix.det (fun i j ↦ (t.val.2 i j).fst) •
    ExteriorAlgebra.ιMulti X.baseAlg d (fun j ↦ (t.val.1 j).snd)

/-- The cochain of Grothendieck's symbol: a point `v` with `d` witnesses `l_1, …, l_d` goes to
`det(l_1, …, l_d) · (v_1)_ι ∧ ⋯ ∧ (v_d)_ι ∈ ⋀_A A^ι`, the determinant taken on the components in
`A` and the exterior product on the components in `A^ι`. -/
noncomputable def symbolCochain (d : ℕ) :
    Witnessed.functor (symbolRel (k := k) d) d ⋙ AddCommGrpCat.free ⟶ exteriorAddCommGrp where
  app X := AddCommGrpCat.freeDesc (symbolCochainFun d X)
  naturality X Y f := AddCommGrpCat.freeDesc_naturality
    (F := Witnessed.functor (symbolRel d) d) (H := exteriorAddCommGrp) (symbolCochainFun d) f
    fun t ↦ by
    rw [symbolCochainFun, symbolCochainFun, exteriorAddCommGrp_map_apply,
      ExteriorAlgebra.semilinearMap_smul, ExteriorAlgebra.semilinearMap_ιMulti]
    refine congrArg₂ (· • ·) ((congrArg Matrix.det ?_).trans (AlgHom.map_det _ _).symm)
      (congrArg _ (funext fun j ↦ ?_))
    · ext i j
      exact AlgHom.fst_trivSqZeroExtMapAlgHom f.alg.hom f.mod _
    · exact AlgHom.snd_trivSqZeroExtMapAlgHom f.alg.hom f.mod _

/-- The value of `symbolCochain d` on a generator. -/
lemma symbolCochain_app_freeMk (d : ℕ) {X : HodgePair.{u} k}
    (t : (Witnessed.functor (symbolRel (k := k) d) d).obj X) :
    (symbolCochain d).app X (AddCommGrpCat.freeMk t) =
      (Matrix.det (fun i j ↦ (t.val.2 i j).fst) •
        ExteriorAlgebra.ιMulti X.baseAlg d (fun j ↦ (t.val.1 j).snd) :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) := by
  dsimp only [symbolCochain]
  exact AddCommGrpCat.freeDesc_apply _ t

/-- The cochain of Grothendieck's symbol is a cocycle: the alternating sum of the maximal minors
of a `(d + 1) × d` matrix whose rows all take the value `1` on a vector vanishes. -/
lemma boundary_comp_symbolCochain (d : ℕ) :
    Witnessed.boundary (symbolRel (k := k) d) d ≫ symbolCochain d = 0 := by
  refine AddCommGrpCat.free_natTrans_ext fun X t ↦ ?_
  have h := Matrix.sum_neg_one_pow_mul_det_submatrix_succAbove_id_eq_zero_of_dotProduct_eq_one
    (fun i j ↦ (t.val.2 i j).fst) (fun j ↦ (t.val.1 j).fst) fun i ↦ t.property i
  have h' : ∑ j : Fin (d + 1), ((-1 : ℤ) ^ (j : ℕ) •
      (Matrix.submatrix (fun i l ↦ (t.val.2 i l).fst) j.succAbove id).det) = 0 := by
    simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using h
  rw [NatTrans.comp_app, AddCommGrpCat.freeMk_eq_of, AddCommGrpCat.free_comp_apply,
    Witnessed.boundary_app_of]
  refine (map_sum ((symbolCochain d).app X).hom _ _).trans ?_
  have e (j : Fin (d + 1)) : ((symbolCochain d).app X).hom ((-1 : ℤ) ^ (j : ℕ) •
      (FreeAddCommGroup.of ((Witnessed.reindex _ j.succAbove).app X t) :
        (Witnessed.functor (symbolRel d) d ⋙ AddCommGrpCat.free).obj X)) =
      ((-1 : ℤ) ^ (j : ℕ) • (Matrix.submatrix (fun i l ↦ (t.val.2 i l).fst) j.succAbove id).det) •
        (ExteriorAlgebra.ιMulti X.baseAlg d (fun l ↦ (t.val.1 l).snd) :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) := by
    refine (map_zsmul ((symbolCochain d).app X).hom _ _).trans
      ((congrArg _ ?_).trans (smul_assoc (_ : ℤ) (_ : X.baseAlg)
        (_ : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))).symm)
    refine (congrArg _ (AddCommGrpCat.freeMk_eq_of _)).symm.trans
      ((symbolCochain_app_freeMk d _).trans ?_)
    simp only [Witnessed.reindex_app_fst, Witnessed.reindex_app_snd]
    rfl
  have hz : ∑ j : Fin (d + 1), ((-1 : ℤ) ^ (j : ℕ) •
      (Matrix.submatrix (fun i l ↦ (t.val.2 i l).fst) j.succAbove id).det) •
        (ExteriorAlgebra.ιMulti X.baseAlg d (fun l ↦ (t.val.1 l).snd) :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) = 0 := by
    rw [← Finset.sum_smul, h', zero_smul]
  exact (Finset.sum_congr rfl fun j _ ↦ e j).trans hz

/-- The cocycle of Grothendieck's symbol, on the cokernel of the witnessed boundary in degree
`d`. -/
noncomputable def symbolCocycle (d : ℕ) :
    cokernel (Witnessed.boundary (symbolRel (k := k) d) d) ⟶ exteriorAddCommGrp :=
  cokernel.desc _ (symbolCochain d) (boundary_comp_symbolCochain d)

/-- `symbolCocycle d` is induced by `symbolCochain d`. -/
@[reassoc (attr := simp)]
lemma cokernel_π_symbolCocycle (d : ℕ) :
    cokernel.π _ ≫ symbolCocycle (k := k) d = symbolCochain d :=
  cokernel.π_desc _ _ _

variable [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

/-- Grothendieck's symbol `[dT/T] ∈ H^d_Hdg(𝔸^d, 𝔸^d ∖ 0)`: the class of the cocycle
`(v, l_1, …, l_d) ↦ det(l_1, …, l_d) · dT_1 ∧ ⋯ ∧ dT_d` relative to the unimodular vectors. -/
noncomputable def symbolClass (d : ℕ) :
    (cokernel (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin d)).ι
      AddCommGrpCat.free)).HodgeCohomology.{t} d :=
  (ExtWithAction.toExt _).symm ((Ext.mk₀
    ((unimodular.{u, 0, u} k (Fin d)).whiskerLeftCokernelFreeIso sqZeroExt).hom).comp
    (Witnessed.cocycleClass (exists_symbolRel d) exteriorAddCommGrp d (symbolCocycle d))
    (zero_add d))

/-- Grothendieck's symbol is the cocycle class of `symbolCocycle d`
(`CategoryTheory.Witnessed.cocycleClass`), transported along
`CategoryTheory.Subfunctor.whiskerLeftCokernelFreeIso`. -/
lemma toExt_symbolClass (d : ℕ) :
    ExtWithAction.toExt _ (symbolClass.{t} (k := k) d) =
      (Ext.mk₀ ((unimodular.{u, 0, u} k (Fin d)).whiskerLeftCokernelFreeIso sqZeroExt).hom).comp
        (Witnessed.cocycleClass (exists_symbolRel d) exteriorAddCommGrp d (symbolCocycle d))
        (zero_add d) :=
  AddEquiv.apply_symm_apply _ _

/-- `symbolClass d` is the preimage under `ExtWithAction.toExt` of the transported cocycle class
of `symbolCocycle d`. -/
lemma symbolClass_def (d : ℕ) :
    symbolClass.{t} (k := k) d = (ExtWithAction.toExt _).symm ((Ext.mk₀
      ((unimodular.{u, 0, u} k (Fin d)).whiskerLeftCokernelFreeIso sqZeroExt).hom).comp
      (Witnessed.cocycleClass (exists_symbolRel d) exteriorAddCommGrp d (symbolCocycle d))
      (zero_add d)) :=
  (AddEquiv.eq_symm_apply _).2 (toExt_symbolClass d)

end TauCeti.CommAlgCat.HodgePair
