/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.CrossProduct
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.GrothendieckSymbol.DegreeOne
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.RelativeProduct
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.UniversalPoints
import TauCeti.LinearAlgebra.ExteriorAlgebra.IotaMulti
import TauCeti.LinearAlgebra.Matrix.Determinant.DotProductMinor

/-!
# Multiplicativity of Grothendieck's symbol

Over a `ℚ`-algebra `k`, Grothendieck's symbol is multiplicative: on `𝔸^d × 𝔸^1`, relative to the
pairs `(v, x)` with `v` or `x` unimodular, the cross product of `[dT/T]` in dimensions `d` and `1`
is the pull-back of `[dT/T]` in dimension `d + 1` along `(v, x) ↦ (v, x)`.

The proof writes `[dT/T]` in dimension `1` as the image `δ(ω)` of `ω = dT/T` under a connecting
map (`TauCeti.CommAlgCat.HodgePair.exists_toExt_symbolClass_one`) and moves `δ` past the class in
dimension `d`, at the cost of the sign `(-1)^d`. The witnesses `snocRel d` for the pairs `(v, x)`
are the vectors `l` of length `d + 1` with `l(v, x) = 1` such that `x` is a unit or the last entry
of `l` is `0`. On them, `[dT/T] ⊗ [x]` lifts to the cochain `det(init l) · dT_v ⊗ [x]`, whose
boundary is computed by the Laplace expansion of `det l` along its last column. After `ω` and the
wedge product, the boundary is `(-1)^d` times the cocycle `det(l) · dT_(v, x)` of `[dT/T]` in
dimension `d + 1`, and the signs cancel.

## Main statements

* `CategoryTheory.Witnessed.externalProduct_cocycleClass_extClass_comp`: the external product of
  a cocycle class of degree `n` with a class `δ(ω)` is `(-1)^n` times the class moved past `δ`.
* `TauCeti.CommAlgCat.HodgePair.snocCocycle_comp_exteriorMulPairing`: after `ω` and the wedge
  product, the connecting cocycle on `snocRel d` is `(-1)^d` times the symbol cocycle in
  dimension `d + 1`.
* `TauCeti.CommAlgCat.HodgePair.splitRelative_comp_externalProduct_cocycleClass`: the statement on
  square-zero extensions of Hodge pairs.
* `TauCeti.CommAlgCat.HodgePair.hodgeCohomologyPullback_hodgeCohomologyCross_symbolClass`:
  multiplicativity of Grothendieck's symbol in Hodge cohomology.

## References

* Adapted from `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean` of
  `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, declarations
  `New.Variety.symbolClass_succ`, `New.Variety.snocRel`, `New.Variety.snocRel.split`,
  `New.Variety.snocRel.detTensor`, `New.Variety.snocRel.detTensor_boundary_apply`; generalized
  from fields of characteristic zero to `ℚ`-algebras.
* [ShortProof]: grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
  Anthropic, PBC), file `grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean`, from which the
  file above descends.
-/

public section

open CategoryTheory Limits MonoidalCategory Abelian TauCeti.Abelian TauCeti.FunctorOfPoints
open TrivSqZeroExt

universe t w v u

namespace CategoryTheory.Witnessed

variable {C : Type u} [Category.{v} C] {V L : C ⥤ Type w} {R : Subfunctor (V ⊗ L)}
  {U : Subfunctor V} [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

local notation "T" => objectwiseTensor C

/-- The external product of a cocycle class of degree `n` with the image `δ(ω)` of a map
`ω : S.X₁ ⟶ G` under the connecting map of a short exact sequence `S` is, up to the sign
`(-1)^n`, the class `x ⊗ S.X₃` followed by the connecting class of `F ⊗ S` and by `F ⊗ ω`
paired by `μ`. -/
lemma externalProduct_cocycleClass_extClass_comp
    (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A)
    {F G K : C ⥤ AddCommGrpCat.{w}} [G.HasFlatValues] {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) [S.X₁.HasFlatValues] [S.X₃.HasFlatValues]
    (μ : ((T).obj F).obj G ⟶ K) {n m : ℕ} (y : cokernel (boundary R n) ⟶ F) (ω : S.X₁ ⟶ G)
    (h : n + 1 = m) :
    Ext.externalProduct μ (cocycleClass hU F n y) (hS.extClass.comp (Ext.mk₀ ω) (add_zero 1)) h =
      (-1 : ℤ) ^ n • ((cocycleClass hU F n y).mapExactFunctor ((T).flip.obj S.X₃)).comp
        ((objectwiseTensor.shortExact_map_obj hS F).extClass.comp
          (Ext.mk₀ (((T).obj F).map ω ≫ μ)) (add_zero 1)) h := by
  subst h
  let Sf : ShortComplex ((C ⥤ AddCommGrpCat.{w}) ⥤ (C ⥤ AddCommGrpCat.{w})) :=
    ShortComplex.mk ((T).flip.map S.f) ((T).flip.map S.g) (by rw [← Functor.map_comp, S.zero,
      Functor.map_zero])
  have hSf (K' : C ⥤ AddCommGrpCat.{w}) : (Sf.map ((evaluation _ _).obj K')).ShortExact :=
    objectwiseTensor.shortExact_map_obj hS K'
  have hsign := extClass_sign_comm_cocycleClass Sf hSf hU F n y
  have h1 := Ext.externalProduct_comp_mk₀_left_right (𝟙 F) ω μ (cocycleClass hU F n y)
    hS.extClass (n := n + 1) rfl
  rw [Ext.comp_mk₀_id, Functor.map_id, NatTrans.id_app, Category.id_comp] at h1
  rw [h1, Ext.externalProduct_def, Ext.mapExactFunctor_extClass]
  have h' : (hSf _).extClass.comp ((cocycleClass hU F n y).mapExactFunctor Sf.X₁)
      (add_comm 1 n) = (-1 : ℤ) ^ n • ((cocycleClass hU F n y).mapExactFunctor Sf.X₃).comp
        (hSf F).extClass rfl := by
    rw [hsign, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_zsmul]
  -- `S.map ((T).obj M)` is `Sf` evaluated at `M` by definition.
  refine (congrArg (fun e ↦ Ext.comp e (Ext.mk₀ (((T).obj F).map ω ≫ μ)) (add_zero (n + 1)))
    h').trans ?_
  rw [Ext.zsmul_comp, Ext.comp_assoc_of_third_deg_zero]

end CategoryTheory.Witnessed

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k]

/-- Affine `d`-space evaluated on the square-zero extensions `A ⊕ A^ι` of Hodge pairs. -/
local notation "𝔸ₕ" d:max =>
  sqZeroExt ⋙ opOp (_root_.CommAlgCat _) ⋙ affineSpaceFunctor _ (Fin d)

set_option hygiene false in
/-- Affine `d`-space on commutative `k`-algebras. -/
local notation "𝔸" d:max =>
  opOp (_root_.CommAlgCat.{u} k) ⋙ affineSpaceFunctor.{u, 0, u} k (Fin d)

/-- The dot product of `l` with `v` followed by `a` splits off the last entry. -/
lemma dotProduct_fst_snoc {A M : Type*} [CommRing A] {d : ℕ}
    (l : Fin (d + 1) → TrivSqZeroExt A M) (v : Fin d → TrivSqZeroExt A M)
    (a : TrivSqZeroExt A M) :
    (fun j ↦ (l j).fst) ⬝ᵥ (fun j ↦ (Fin.snoc (α := fun _ ↦ TrivSqZeroExt A M) v a j).fst) =
      (fun j ↦ (Fin.init l j).fst) ⬝ᵥ (fun j ↦ (v j).fst) + (l (Fin.last d)).fst * a.fst := by
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]

/-- The witness relation for points `(v, x)` of `𝔸^d × 𝔸^1`: a witness is a `(d + 1)`-tuple `l`
in `A ⊕ A^ι` whose components in `A` satisfy `l(v, x) = 1`, and whose last component in `A` is
`0` unless `x` is unimodular. -/
def snocRel (d : ℕ) :
    Subfunctor ((sqZeroExt ⋙ ((𝔸 d) ⊗ (𝔸 1))) ⊗ (𝔸ₕ(d + 1)) : HodgePair.{u} k ⥤ Type u) where
  obj X := {p | (fun j ↦ (p.2 j).fst) ⬝ᵥ (fun j ↦ (Fin.snoc (α := fun _ ↦
      TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) p.1.1 (p.1.2 0) j).fst) = 1 ∧
    (p.1.2 ∈ ((unimodular k (Fin 1)).whiskerLeft sqZeroExt).obj X ∨ (p.2 (Fin.last d)).fst = 0)}
  map {X Y} f p hp := by
    let g := (sqZeroExt.map f).hom
    have hfst (z : TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) : (g z).fst = f.alg.hom z.fst :=
      AlgHom.fst_trivSqZeroExtMapAlgHom f.alg.hom f.mod z
    have key (v : Fin d → sqZeroExt.obj X) (a : sqZeroExt.obj X) (l : Fin (d + 1) → sqZeroExt.obj X)
        (h : (fun j ↦ fst (l j)) ⬝ᵥ (fun j ↦ fst (Fin.snoc (α := fun _ ↦ sqZeroExt.obj X) v a j)) =
          1) :
        (fun j ↦ fst (g (l j))) ⬝ᵥ
          (fun j ↦ fst (Fin.snoc (α := fun _ ↦ sqZeroExt.obj Y) (g ∘ v) (g a) j)) = 1 :=
      calc _ = (fun j ↦ f.alg.hom (fst (l j))) ⬝ᵥ
            (fun j ↦ f.alg.hom (fst (Fin.snoc (α := fun _ ↦ sqZeroExt.obj X) v a j))) :=
          congrArg₂ _ (funext fun j ↦ hfst _) (funext fun j ↦
            (congrArg fst (congrFun (Fin.comp_snoc g v a) j)).symm.trans (hfst _))
        _ = f.alg.hom ((fun j ↦ fst (l j)) ⬝ᵥ
            (fun j ↦ fst (Fin.snoc (α := fun _ ↦ sqZeroExt.obj X) v a j))) := by
          simp only [dotProduct, map_sum, map_mul]
        _ = 1 := by rw [h, map_one]
    -- `(… ⊗ …).map f` is `g` on each coordinate by definition, but the tensor of type-valued
    -- functors and `affineSpaceFunctor` expose no lemma rewriting to it.
    exact ⟨key p.1.1 (p.1.2 0) p.2 hp.1,
      hp.2.imp (fun h ↦ ((unimodular k (Fin 1)).whiskerLeft sqZeroExt).map f h)
        fun h ↦ (hfst _).trans ((congrArg f.alg.hom h).trans (map_zero _))⟩

/-- Membership in `snocRel d`. -/
@[simp]
lemma mem_snocRel_iff {d : ℕ} {X : HodgePair.{u} k}
    {p : ((sqZeroExt ⋙ ((𝔸 d) ⊗ (𝔸 1))) ⊗ (𝔸ₕ(d + 1))).obj X} :
    p ∈ (snocRel d).obj X ↔ (fun j ↦ (p.2 j).fst) ⬝ᵥ (fun j ↦ (Fin.snoc (α := fun _ ↦
      TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) p.1.1 (p.1.2 0) j).fst) = 1 ∧
      (p.1.2 ∈ ((unimodular k (Fin 1)).whiskerLeft sqZeroExt).obj X ∨
        (p.2 (Fin.last d)).fst = 0) :=
  Iff.rfl

set_option hygiene false in
/-- The pairs `(v, x)` of `𝔸^d × 𝔸^1` with `v` or `x` unimodular. -/
local notation "𝕌" d:max => Subfunctor.preimage (unimodular.{u, 0, u} k (Fin d))
    (CartesianMonoidalCategory.fst (𝔸 d) (𝔸 1)) ⊔
  Subfunctor.preimage (unimodular.{u, 0, u} k (Fin 1)) (CartesianMonoidalCategory.snd (𝔸 d) (𝔸 1))

/-- Every point `(v, x)` of `𝔸^d × 𝔸^1` with `v` or `x` unimodular has a witness for
`snocRel d`: a witness of `v` followed by `0` if `v` is unimodular, and a witness of the
unimodular `(d + 1)`-tuple `(v, x)` if `x` is. -/
lemma exists_snocRel (d : ℕ) (X : HodgePair.{u} k) (p : (sqZeroExt ⋙ ((𝔸 d) ⊗ (𝔸 1))).obj X)
    (hp : p ∈ ((𝕌 d).whiskerLeft sqZeroExt).obj X) :
    ∃ l : (𝔸ₕ(d + 1)).obj X, (p, l) ∈ (snocRel d).obj X := by
  rcases (Subfunctor.mem_whiskerLeft_obj_iff _ _ _).1 hp with hv | hx
  · -- `hv` says that the first component `p.1` of `p` is unimodular.
    obtain ⟨l, hl⟩ := exists_symbolRel d X p.1 ((Subfunctor.mem_whiskerLeft_obj_iff _ _ _).mpr hv)
    let l' := Fin.snoc (α := fun _ ↦ TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) l 0
    have h_last : l' (Fin.last d) = 0 :=
      Fin.snoc_last (α := fun _ ↦ TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) (p := l) _
    refine ⟨l', (dotProduct_fst_snoc (A := X.baseAlg) (M := X.Index → X.baseAlg) l' p.1
      (p.2 0)).trans ?_, Or.inr ((congrArg fst h_last).trans fst_zero)⟩
    have h_init : Fin.init l' = l :=
      Fin.init_snoc (α := fun _ ↦ TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) _ _
    rw [h_last, fst_zero, zero_mul, add_zero, h_init]
    exact mem_symbolRel_iff.1 hl
  · have hx' : p.2 ∈ ((unimodular k (Fin 1)).whiskerLeft sqZeroExt).obj X :=
      -- `hx` says that the second component `p.2` of `p` is unimodular.
      (Subfunctor.mem_whiskerLeft_obj_iff _ _ _).mpr hx
    have hu := unimodular_preimage_fst_sup_unimodular_preimage_snd_le_preimage_snoc (k := k) d
      (sqZeroExt.obj X) (Or.inr hx)
    have hu' : Fin.snoc (α := fun _ ↦ sqZeroExt.obj X) p.1 (p.2 0) ∈
        (unimodular k (Fin (d + 1))).obj (sqZeroExt.obj X) :=
      (congrArg (· ∈ (unimodular k (Fin (d + 1))).obj (sqZeroExt.obj X))
        (affineSpaceSnoc_app_apply k d (sqZeroExt.obj X) p)).mp hu
    obtain ⟨l, hl⟩ := exists_symbolRel (d + 1) X _
      ((Subfunctor.mem_whiskerLeft_obj_iff _ _ _).mpr hu')
    exact ⟨l, mem_symbolRel_iff.1 hl, Or.inl hx'⟩

variable {d m : ℕ} {X : HodgePair.{u} k}

/-- A point `(v, x)` with `m` witnesses for `snocRel d` and `x` not unimodular: the last component
of every witness vanishes, and dropping it gives `m` witnesses of `v` for `symbolRel d`. -/
def dropLast (t : (Witnessed.functor (snocRel (k := k) d) m).obj X)
    (hx : t.val.1.2 ∉ ((unimodular k (Fin 1)).whiskerLeft sqZeroExt).obj X) :
    (Witnessed.functor (symbolRel (k := k) d) m).obj X :=
  ⟨(t.val.1.1, fun i ↦ Fin.init (t.val.2 i)), fun i ↦ by
    have h := (dotProduct_fst_snoc (A := X.baseAlg) (M := X.Index → X.baseAlg) (t.val.2 i)
      t.val.1.1 (t.val.1.2 0)).symm.trans (t.property i).1
    rw [(t.property i).2.resolve_left hx, zero_mul, add_zero] at h
    exact mem_symbolRel_iff.2 h⟩

set_option hygiene false in
/-- The unimodular points of `𝔸^1` on square-zero extensions. -/
local notation "𝕌₁" => Subfunctor.whiskerLeft sqZeroExt (unimodular.{u, 0, u} k (Fin 1))

/-- The projection `ℤ[𝔸^1] ⟶ ℤ[𝔸^1] / ℤ[𝔸^1 ∖ 0]` on Hodge pairs. -/
local notation "π₁" => cokernel.π (Functor.whiskerRight (Subfunctor.ι 𝕌₁) AddCommGrpCat.free)

/-- The relative free functor `ℤ[𝔸^1] / ℤ[𝔸^1 ∖ 0]` on Hodge pairs. -/
local notation "𝒩₁" => cokernel (Functor.whiskerRight (Subfunctor.ι 𝕌₁) AddCommGrpCat.free)

open scoped Classical in
/-- The value of `snocSplit d m` on a point `((v, x), l)`. -/
private noncomputable def snocSplitFun (d m : ℕ) (X : HodgePair.{u} k)
    (t : (Witnessed.functor (snocRel (k := k) d) m).obj X) :
    (((objectwiseTensor _).obj (Witnessed.functor (symbolRel (k := k) d) m ⋙
      AddCommGrpCat.free)).obj 𝒩₁).obj X :=
  (if hx : t.val.1.2 ∈ (𝕌₁).obj X then 0 else AddCommGrpCat.freeMk (dropLast t hx)) ⊗ₜ[ℤ]
    (π₁).app X (AddCommGrpCat.freeMk t.val.1.2)

/-- In `ℤ[𝔸^1] / ℤ[𝔸^1 ∖ 0]`, mapping the class of `x` along `f` gives the class of `f x`. -/
lemma map_cokernel_π_freeMk {Y : HodgePair.{u} k} (f : X ⟶ Y) (x : (𝔸ₕ 1).obj X) :
    (𝒩₁).map f ((π₁).app X (AddCommGrpCat.freeMk x)) =
      (π₁).app Y (AddCommGrpCat.freeMk ((𝔸ₕ 1).map f x)) := by
  rw [← NatTrans.naturality_apply, Functor.comp_map, AddCommGrpCat.free_map_apply]

open scoped Classical in
/-- The comparison of witnessed chains splitting off the last coordinate: a point `(v, x)` of
`𝔸^d × 𝔸^1` with witnesses `l` goes to `[v, init l] ⊗ [x]`, where `init l` drops the last
component of each witness and `[x]` is the class of `x` in `ℤ[𝔸^1] / ℤ[𝔸^1 ∖ 0]`. If `x` is
unimodular, then `[x] = 0`, and the first factor is taken to be `0`. -/
noncomputable def snocSplit (d m : ℕ) :
    Witnessed.functor (snocRel (k := k) d) m ⋙ AddCommGrpCat.free ⟶
      ((objectwiseTensor _).flip.obj 𝒩₁).obj
        (Witnessed.functor (symbolRel (k := k) d) m ⋙ AddCommGrpCat.free) where
  app X := AddCommGrpCat.freeDesc (snocSplitFun d m X)
  naturality X Y f := AddCommGrpCat.freeDesc_naturality (F := Witnessed.functor (snocRel d) m)
    (snocSplitFun d m) f fun t ↦ by
      rw [snocSplitFun, snocSplitFun, objectwiseTensor.obj_obj_map_tmul, map_cokernel_π_freeMk]
      by_cases hY : ((Witnessed.functor (snocRel d) m).map f t).val.1.2 ∈ (𝕌₁).obj Y
      · -- `x` maps into the unimodular points, where its class vanishes.
        have hY' : (𝔸ₕ 1).map f t.val.1.2 ∈ (𝕌₁).obj Y := hY
        rw [Subfunctor.cokernel_π_free_app_freeMk_of_mem _ hY,
          Subfunctor.cokernel_π_free_app_freeMk_of_mem _ hY', TensorProduct.tmul_zero,
          TensorProduct.tmul_zero]
      have hX : t.val.1.2 ∉ (𝕌₁).obj X := fun h ↦ hY ((𝕌₁).map f h)
      rw [dite_eq_right hY, dite_eq_right hX, Functor.comp_map, AddCommGrpCat.free_map_apply]
      -- Dropping the last component of the witnesses commutes with `f`.
      rfl

open scoped Classical in
/-- The value of `snocSplit d m` on a generator `((v, x), l)`. -/
lemma snocSplit_app_freeMk (t : (Witnessed.functor (snocRel (k := k) d) m).obj X) :
    (snocSplit d m).app X (AddCommGrpCat.freeMk t) =
      ((if hx : t.val.1.2 ∈ (𝕌₁).obj X then 0 else AddCommGrpCat.freeMk (dropLast t hx)) ⊗ₜ[ℤ]
          (π₁).app X (AddCommGrpCat.freeMk t.val.1.2) :
        (((objectwiseTensor _).obj (Witnessed.functor (symbolRel (k := k) d) m ⋙
          AddCommGrpCat.free)).obj 𝒩₁).obj X) :=
  AddCommGrpCat.freeDesc_apply _ t

open scoped Classical in
/-- `snocSplit` commutes with reindexing the witnesses. -/
lemma whiskerRight_reindex_comp_snocSplit {m n : ℕ} (g : Fin m → Fin n) :
    Functor.whiskerRight (Witnessed.reindex (snocRel (k := k) d) g) AddCommGrpCat.free ≫
        snocSplit d m =
      snocSplit d n ≫ ((objectwiseTensor _).flip.obj 𝒩₁).map
        (Functor.whiskerRight (Witnessed.reindex (symbolRel (k := k) d) g) AddCommGrpCat.free) := by
  refine AddCommGrpCat.free_natTrans_ext fun X t ↦ ?_
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, Functor.whiskerRight_app,
    AddCommGrpCat.free_map_apply, snocSplit_app_freeMk, snocSplit_app_freeMk,
    Functor.flip_obj_map, objectwiseTensor.map_app_app_tmul]
  simp only [Witnessed.reindex_app_fst]
  by_cases hx : t.val.1.2 ∈ (𝕌₁).obj X
  · simp only [hx, ↓reduceDIte, map_zero]
    -- The two zeros differ only in how their types are written.
    rfl
  · simp only [hx, ↓reduceDIte, Functor.whiskerRight_app]
    rw [AddCommGrpCat.free_map_apply]
    -- Both sides are the generator of the reindexed point with the last components dropped.
    refine congrArg (fun a ↦ AddCommGrpCat.freeMk a ⊗ₜ[ℤ] _) (Subtype.ext (Prod.ext ?_ ?_))
    -- `dropLast` keeps the point and drops the last component of each witness.
    · exact (congrArg Prod.fst (Witnessed.reindex_app_fst (snocRel d) g X t)).trans
        (Witnessed.reindex_app_fst (symbolRel d) g X (dropLast t hx)).symm
    · exact funext fun i ↦ (congrArg Fin.init (Witnessed.reindex_app_snd (snocRel d) g X t i)).trans
        (Witnessed.reindex_app_snd (symbolRel d) g X (dropLast t hx) i).symm

set_option hygiene false in
/-- The pairs `(v, x)` of `𝔸^d × 𝔸^1` on square-zero extensions with `v` or `x` unimodular. -/
local notation "𝕌'" d:max => Subfunctor.whiskerLeft sqZeroExt (𝕌 d)

set_option hygiene false in
/-- The unimodular points of `𝔸^d` on square-zero extensions. -/
local notation "𝕌ₕ" d:max => Subfunctor.whiskerLeft sqZeroExt (unimodular.{u, 0, u} k (Fin d))

variable (d) in
/-- The map `ℤ[𝔸^d × 𝔸^1] / ℤ[𝕌] ⟶ (ℤ[𝔸^d] / ℤ[𝔸^d ∖ 0]) ⊗ (ℤ[𝔸^1] / ℤ[𝔸^1 ∖ 0])` on square-zero
extensions, sending `[(v, x)]` to `[v] ⊗ [x]`, where `𝕌` is the set of pairs with `v` or `x`
unimodular. -/
noncomputable def splitRelative :
    cokernel (Functor.whiskerRight (𝕌' d).ι AddCommGrpCat.free) ⟶
      ((objectwiseTensor _).flip.obj 𝒩₁).obj
        (cokernel (Functor.whiskerRight (𝕌ₕ d).ι AddCommGrpCat.free)) :=
  Subfunctor.relFreeToTensor (𝕌ₕ d) (𝕌₁)
    (Functor.whiskerLeft sqZeroExt (CartesianMonoidalCategory.fst (𝔸 d) (𝔸 1)))
    (Functor.whiskerLeft sqZeroExt (CartesianMonoidalCategory.snd (𝔸 d) (𝔸 1)))
    fun X p hp ↦ by
      simp only [Subfunctor.whiskerLeft_obj, Subfunctor.max_obj, Subfunctor.preimage_obj,
        Set.mem_union, Set.mem_preimage, Functor.whiskerLeft_app] at hp ⊢
      exact hp

variable (d) in
/-- On points without witnesses, `snocSplit d 0` is `splitRelative d`. -/
lemma cokernel_π_splitRelative_comp_fromRelative :
    cokernel.π (Functor.whiskerRight (𝕌' d).ι AddCommGrpCat.free) ≫ splitRelative d ≫
        ((objectwiseTensor _).flip.obj 𝒩₁).map (Witnessed.fromRelative (exists_symbolRel d)) =
      Functor.whiskerRight (Witnessed.functorZeroIso (snocRel (k := k) d)).inv
          AddCommGrpCat.free ≫ snocSplit d 0 ≫ ((objectwiseTensor _).flip.obj 𝒩₁).map
        (cokernel.π (Witnessed.boundary (symbolRel (k := k) d) 0)) := by
  refine AddCommGrpCat.free_natTrans_ext fun X p ↦ ?_
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, splitRelative]
  erw [Subfunctor.relFreeToTensor_app_freeMk]
  rw [Functor.flip_obj_map, objectwiseTensor.map_app_app_tmul,
    ← NatTrans.comp_app_apply, Witnessed.cokernel_π_fromRelative, NatTrans.comp_app_apply,
    Functor.whiskerRight_app, AddCommGrpCat.free_map_apply, NatTrans.comp_app_apply,
    NatTrans.comp_app_apply, Functor.whiskerRight_app, AddCommGrpCat.free_map_apply,
    snocSplit_app_freeMk, Functor.flip_obj_map, objectwiseTensor.map_app_app_tmul]
  set t := (Witnessed.functorZeroIso (snocRel (k := k) d)).inv.app X p
  have h₁ : t.val.1 = p := Witnessed.functorZeroIso_inv_app_fst _ _ _
  -- The second projection of `p` is `p.2`.
  have h₂ : (Functor.whiskerLeft sqZeroExt (CartesianMonoidalCategory.snd (𝔸 d) (𝔸 1))).app X p =
      t.val.1.2 := by
    rw [h₁]
    -- `CartesianMonoidalCategory.snd` of a pair of functors to types is `Prod.snd`.
    rfl
  rw [h₂]
  by_cases hx : t.val.1.2 ∈ (𝕌₁).obj X
  · rw [Subfunctor.cokernel_π_free_app_freeMk_of_mem _ hx, TensorProduct.tmul_zero,
      TensorProduct.tmul_zero]
  · rw [dite_eq_right hx]
    refine congrArg (fun a ↦ (cokernel.π (Witnessed.boundary (symbolRel (k := k) d) 0)).app X
      (AddCommGrpCat.freeMk a) ⊗ₜ[ℤ] _) (Subtype.ext (Prod.ext ?_ (funext fun i ↦ i.elim0)))
    rw [Witnessed.functorZeroIso_inv_app_fst, ← h₁]
    -- Both are the first projection of `p`, and `dropLast` keeps it.
    rfl

/-- The value of `snocLift d` on a point `((v, x), l)`. -/
private noncomputable def snocLiftFun (d : ℕ) (X : HodgePair.{u} k)
    (t : (Witnessed.functor (snocRel (k := k) d) d).obj X) :
    (((objectwiseTensor _).obj exteriorAddCommGrp).obj ((𝔸ₕ 1) ⋙ AddCommGrpCat.free)).obj X :=
  (Matrix.det (fun i j ↦ (Fin.init (t.val.2 i) j).fst) •
    ExteriorAlgebra.ιMulti X.baseAlg d (fun j ↦ (t.val.1.1 j).snd) :
      ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) ⊗ₜ[ℤ] AddCommGrpCat.freeMk t.val.1.2

variable (d) in
/-- The cochain on points `(v, x)` of `𝔸^d × 𝔸^1` with `d` witnesses `l` for `snocRel d` sending
`((v, x), l)` to `det(init l) · (v_1)_ι ∧ ⋯ ∧ (v_d)_ι ⊗ [x]`, where `init l` drops the last
component of each witness. It lifts the cocycle of `[dT/T] ⊗ [x]` along `ℤ[𝔸^1] ⟶ ℤ[𝔸^1] / ℤ[U]`. -/
noncomputable def snocLift :
    Witnessed.functor (snocRel (k := k) d) d ⋙ AddCommGrpCat.free ⟶
      ((objectwiseTensor _).obj exteriorAddCommGrp).obj ((𝔸ₕ 1) ⋙ AddCommGrpCat.free) where
  app X := AddCommGrpCat.freeDesc (snocLiftFun d X)
  naturality X Y f := AddCommGrpCat.freeDesc_naturality (F := Witnessed.functor (snocRel d) d)
    (snocLiftFun d) f fun t ↦ by
      rw [snocLiftFun, snocLiftFun]
      refine Eq.trans ?_ (objectwiseTensor.obj_obj_map_tmul exteriorAddCommGrp
        ((𝔸ₕ 1) ⋙ AddCommGrpCat.free) f _ _).symm
      -- The second factor maps `x` along `f`, as the map of witnessed points does.
      refine congrArg₂ (· ⊗ₜ[ℤ] ·) ?_
        (by rw [Functor.comp_map, AddCommGrpCat.free_map_apply]; rfl)
      rw [exteriorAddCommGrp_map_apply, ExteriorAlgebra.semilinearMap_smul,
        ExteriorAlgebra.semilinearMap_ιMulti]
      refine congrArg₂ (· • ·) ((congrArg Matrix.det ?_).trans (AlgHom.map_det _ _).symm)
        (congrArg _ (funext fun j ↦ ?_))
      · ext i j
        exact AlgHom.fst_trivSqZeroExtMapAlgHom f.alg.hom f.mod _
      · exact AlgHom.snd_trivSqZeroExtMapAlgHom f.alg.hom f.mod _

/-- The value of `snocLift d` on a generator. -/
lemma snocLift_app_freeMk (t : (Witnessed.functor (snocRel (k := k) d) d).obj X) :
    (snocLift d).app X (AddCommGrpCat.freeMk t) =
      ((Matrix.det (fun i j ↦ (Fin.init (t.val.2 i) j).fst) •
        ExteriorAlgebra.ιMulti X.baseAlg d (fun j ↦ (t.val.1.1 j).snd) :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) ⊗ₜ[ℤ] AddCommGrpCat.freeMk t.val.1.2 :
        (((objectwiseTensor _).obj exteriorAddCommGrp).obj ((𝔸ₕ 1) ⋙ AddCommGrpCat.free)).obj X) :=
  AddCommGrpCat.freeDesc_apply _ t

/-- The boundary of `snocLift d` at a point `((v, x), l)` with `d + 1` witnesses is
`(-1)^d x_A det(l) · (v_1)_ι ∧ ⋯ ∧ (v_d)_ι ⊗ [x]`: expanding `det(l)` along its last column, whose
cofactors are the determinants of `init l` without one row, and using `l(v, x) = 1`. -/
lemma snocLift_boundary_app_freeMk
    (t : (Witnessed.functor (snocRel (k := k) d) (d + 1)).obj X) :
    (Witnessed.boundary (snocRel d) d ≫ snocLift d).app X (AddCommGrpCat.freeMk t) =
      ((((-1) ^ d * ((t.val.1.2 0).fst * Matrix.det fun i j ↦ (t.val.2 i j).fst)) •
          ExteriorAlgebra.ιMulti X.baseAlg d (fun j ↦ (t.val.1.1 j).snd) :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) ⊗ₜ[ℤ] AddCommGrpCat.freeMk t.val.1.2 :
        (((objectwiseTensor _).obj exteriorAddCommGrp).obj
          ((𝔸ₕ 1) ⋙ AddCommGrpCat.free)).obj X) := by
  let L : Matrix (Fin (d + 1)) (Fin (d + 1)) X.baseAlg := fun i j ↦ (t.val.2 i j).fst
  let f : Fin (d + 1) → X.baseAlg := fun j ↦ (Fin.snoc (α := fun _ ↦
    TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) t.val.1.1 (t.val.1.2 0) j).fst
  have hlap := Matrix.sum_neg_one_pow_mul_det_submatrix_succAbove_of_dotProduct_eq_one L f
    (Fin.last d) fun j ↦ (t.property j).1
  have hf : f (Fin.last d) = (t.val.1.2 0).fst :=
    congrArg fst (Fin.snoc_last (α := fun _ ↦ TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) _ _)
  have hs : ∑ j : Fin (d + 1), (-1 : ℤ) ^ (j : ℕ) • (L.submatrix j.succAbove Fin.castSucc).det =
      (-1) ^ d * ((t.val.1.2 0).fst * L.det) := by
    rw [← hf, ← hlap, Fin.succAbove_last, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.val_last, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc,
      ← pow_add,
      show d + ((j : ℕ) + d) = (j : ℕ) + 2 * d by ring, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
  rw [NatTrans.comp_app_apply, AddCommGrpCat.freeMk_eq_of, Witnessed.boundary_app_of]
  refine (map_sum ((snocLift d).app X).hom _ _).trans ?_
  have hterm (j : Fin (d + 1)) : ((snocLift d).app X).hom ((-1 : ℤ) ^ (j : ℕ) •
      FreeAddCommGroup.of ((Witnessed.reindex (snocRel d) j.succAbove).app X t)) =
      ((-1 : ℤ) ^ (j : ℕ) • (L.submatrix j.succAbove Fin.castSucc).det) •
        (ExteriorAlgebra.ιMulti X.baseAlg d (fun j ↦ (t.val.1.1 j).snd) :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) ⊗ₜ[ℤ]
        AddCommGrpCat.freeMk t.val.1.2 := by
    refine (map_zsmul ((snocLift d).app X).hom _ _).trans ((congrArg ((-1 : ℤ) ^ (j : ℕ) • ·)
      ((congrArg _ (AddCommGrpCat.freeMk_eq_of _)).symm.trans (snocLift_app_freeMk _))).trans ?_)
    simp only [Witnessed.reindex_app_fst, Witnessed.reindex_app_snd]
    rw [TensorProduct.smul_tmul', smul_assoc]
    -- The minors of `init l` are the submatrices of `l` without the last column.
    rfl
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  refine (TensorProduct.sum_tmul _ _ _).symm.trans (congrArg (· ⊗ₜ[ℤ] _) ?_)
  rw [← Finset.sum_smul, hs]

variable (d) in
/-- The cocycle `[dT/T] ⊗ [x]` on points `(v, x)` with `d` witnesses for `snocRel d`, the image of
`symbolCocycle d` along `snocSplit`. -/
noncomputable def snocSplitCocycle :
    cokernel (Witnessed.boundary (snocRel (k := k) d) d) ⟶
      ((objectwiseTensor _).flip.obj 𝒩₁).obj exteriorAddCommGrp :=
  Witnessed.cokernelMap ((objectwiseTensor _).flip.obj 𝒩₁) (snocSplit d)
    whiskerRight_reindex_comp_snocSplit d ≫
    ((objectwiseTensor _).flip.obj 𝒩₁).map (symbolCocycle d)

variable (d) in
/-- `snocLift d` lifts `snocSplitCocycle d` along `⋀ ⊗ ℤ[𝔸^1] ⟶ ⋀ ⊗ (ℤ[𝔸^1] / ℤ[𝔸^1 ∖ 0])`. -/
lemma cokernel_π_snocSplitCocycle :
    cokernel.π (Witnessed.boundary (snocRel (k := k) d) d) ≫ snocSplitCocycle d =
      snocLift d ≫ ((objectwiseTensor _).obj exteriorAddCommGrp).map (π₁) := by
  rw [snocSplitCocycle, Witnessed.cokernel_π_cokernelMap_assoc, ← Functor.map_comp,
    cokernel_π_symbolCocycle]
  refine AddCommGrpCat.free_natTrans_ext fun X t ↦ ?_
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, snocSplit_app_freeMk, snocLift_app_freeMk,
    Functor.flip_obj_map, objectwiseTensor.map_app_app_tmul]
  refine Eq.trans ?_ (objectwiseTensor.obj_map_app_tmul exteriorAddCommGrp (π₁) X _ _).symm
  by_cases hx : t.val.1.2 ∈ (𝕌₁).obj X
  · rw [Subfunctor.cokernel_π_free_app_freeMk_of_mem _ hx, TensorProduct.tmul_zero]
    exact (TensorProduct.tmul_zero _ _).symm
  · rw [dite_eq_right hx, symbolCochain_app_freeMk]
    -- `dropLast t` has the point `v` and the witnesses `init l`.
    rfl

/-- The short exact sequence `0 → ⋀ ⊗ ℤ[𝔸^1 ∖ 0] → ⋀ ⊗ ℤ[𝔸^1] → ⋀ ⊗ (ℤ[𝔸^1] / ℤ[𝔸^1 ∖ 0]) → 0` on
Hodge pairs. -/
lemma shortExact_exterior_tensor_free :
    ((ShortComplex.mk (Functor.whiskerRight (Subfunctor.ι 𝕌₁) AddCommGrpCat.free) (π₁)
      (cokernel.condition _)).map
        ((objectwiseTensor (HodgePair.{u} k)).obj exteriorAddCommGrp)).ShortExact :=
  objectwiseTensor.shortExact_map_obj (𝕌₁).shortExact_free exteriorAddCommGrp

variable (d) in
/-- The cocycle on points with `d + 1` witnesses for `snocRel d` whose image in
`⋀ ⊗ ℤ[𝔸^1]` is the boundary of `snocLift d`. -/
noncomputable def snocCocycle :
    cokernel (Witnessed.boundary (snocRel (k := k) d) (d + 1)) ⟶
      ((objectwiseTensor _).obj exteriorAddCommGrp).obj ((𝕌₁).toFunctor ⋙ AddCommGrpCat.free) :=
  have hS := shortExact_exterior_tensor_free (k := k)
  have := hS.mono_f
  have h₁ : (Witnessed.boundary (snocRel (k := k) d) d ≫ snocLift d) ≫
      ((objectwiseTensor _).obj exteriorAddCommGrp).map (π₁) = 0 := by
    rw [Category.assoc, ← cokernel_π_snocSplitCocycle, cokernel.condition_assoc, zero_comp]
  cokernel.desc _ (hS.exact.lift _ h₁) <| hS.mono_f.right_cancellation _ _ <| by
    rw [Category.assoc, hS.exact.lift_f, ← Category.assoc, Witnessed.boundary_comp_boundary,
      zero_comp, zero_comp]

variable (d) in
/-- `snocCocycle d` followed by `⋀ ⊗ ℤ[𝔸^1 ∖ 0] ⟶ ⋀ ⊗ ℤ[𝔸^1]` is induced by the boundary of
`snocLift d`. -/
lemma cokernel_π_snocCocycle_comp :
    cokernel.π (Witnessed.boundary (snocRel (k := k) d) (d + 1)) ≫ snocCocycle d ≫
        ((objectwiseTensor _).obj exteriorAddCommGrp).map
          (Functor.whiskerRight (Subfunctor.ι 𝕌₁) AddCommGrpCat.free) =
      Witnessed.boundary (snocRel d) d ≫ snocLift d := by
  have := (shortExact_exterior_tensor_free (k := k)).mono_f
  rw [snocCocycle, cokernel.π_desc_assoc]
  exact (shortExact_exterior_tensor_free (k := k)).exact.lift_f _ _

/-- Let `ω : ℤ[𝔸^1 ∖ 0] ⟶ ⋀` send each unit `a + m` to some `w` with `a w = m`. Then
`snocCocycle d`, followed by `ω` on the second factor and the wedge product, sends a point
`((v, x), l)` with `d + 1` witnesses to `(-1)^d det(l) · ((v, x)_1)_ι ∧ ⋯ ∧ ((v, x)_{d+1})_ι`. -/
lemma snocCocycle_comp_app_freeMk
    {ω : (𝕌₁).toFunctor ⋙ AddCommGrpCat.free ⟶ exteriorAddCommGrp}
    (hω : ∀ (X : HodgePair.{u} k) (v : (𝕌₁).toFunctor.obj X),
      ∃ w : X.Index → X.baseAlg, (v.val 0).fst • w = (v.val 0).snd ∧
        ω.app X (AddCommGrpCat.freeMk v) =
          (ExteriorAlgebra.ι X.baseAlg w : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)))
    (t : (Witnessed.functor (snocRel (k := k) d) (d + 1)).obj X) :
    (cokernel.π (Witnessed.boundary (snocRel (k := k) d) (d + 1)) ≫ snocCocycle d ≫
        ((objectwiseTensor _).obj exteriorAddCommGrp).map ω ≫ exteriorMulPairing).app X
        (AddCommGrpCat.freeMk t) =
      (-1 : ℤ) ^ d • (Matrix.det (fun i j ↦ (t.val.2 i j).fst) •
        ExteriorAlgebra.ιMulti X.baseAlg (d + 1) (fun j ↦ (Fin.snoc (α := fun _ ↦
          TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) t.val.1.1 (t.val.1.2 0) j).snd) :
            ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) := by
  have : Mono (((objectwiseTensor _).obj exteriorAddCommGrp).map
      (Functor.whiskerRight (Subfunctor.ι 𝕌₁) AddCommGrpCat.free)) :=
    (shortExact_exterior_tensor_free (k := k)).mono_f
  have hinj : Function.Injective ((((objectwiseTensor _).obj exteriorAddCommGrp).map
      (Functor.whiskerRight (Subfunctor.ι 𝕌₁) AddCommGrpCat.free)).app X) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  set s := (cokernel.π (Witnessed.boundary (snocRel (k := k) d) (d + 1)) ≫ snocCocycle d).app X
    (AddCommGrpCat.freeMk t) with hs_def
  have hs : (((objectwiseTensor _).obj exteriorAddCommGrp).map
      (Functor.whiskerRight (Subfunctor.ι 𝕌₁) AddCommGrpCat.free)).app X s =
      (((-1) ^ d * ((t.val.1.2 0).fst * Matrix.det fun i j ↦ (t.val.2 i j).fst)) •
        ExteriorAlgebra.ιMulti X.baseAlg d (fun j ↦ (t.val.1.1 j).snd) :
          ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) ⊗ₜ[ℤ]
        AddCommGrpCat.freeMk t.val.1.2 := by
    rw [hs_def, ← NatTrans.comp_app_apply, Category.assoc, cokernel_π_snocCocycle_comp]
    exact snocLift_boundary_app_freeMk t
  rw [← Category.assoc, NatTrans.comp_app_apply, ← hs_def]
  by_cases hx : t.val.1.2 ∈ (𝕌₁).obj X
  · obtain ⟨w, hw, hωx⟩ := hω X ⟨t.val.1.2, hx⟩
    have hι : (Functor.whiskerRight (Subfunctor.ι 𝕌₁) AddCommGrpCat.free).app X
        (AddCommGrpCat.freeMk ⟨t.val.1.2, hx⟩) = AddCommGrpCat.freeMk t.val.1.2 := by
      rw [Functor.whiskerRight_app, AddCommGrpCat.free_map_apply]
      -- `Subfunctor.ι` sends `⟨x, hx⟩` to `x`.
      rfl
    have hs' := hinj (hs.trans ((congrArg (_ ⊗ₜ[ℤ] ·) hι).symm.trans
      (objectwiseTensor.obj_map_app_tmul exteriorAddCommGrp _ X _ _).symm))
    rw [hs', NatTrans.comp_app_apply]
    refine ((congrArg (exteriorMulPairing.app X) (objectwiseTensor.obj_map_app_tmul
      exteriorAddCommGrp ω X _ _)).trans (exteriorMulPairing_app_tmul X _ _)).trans ?_
    have hw' : (t.val.1.2 0).fst • w = (t.val.1.2 0).snd := hw
    have hsnoc : (fun j ↦ (Fin.snoc (α := fun _ ↦ TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg))
        t.val.1.1 (t.val.1.2 0) j).snd) =
          Fin.snoc (fun j ↦ (t.val.1.1 j).snd) (t.val.1.2 0).snd :=
      Fin.comp_snoc (fun z : TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg) ↦ z.snd) _ _
    rw [hωx, hsnoc, ExteriorAlgebra.ιMulti_snoc, ← hw', map_smul,
      ← Int.cast_smul_eq_zsmul X.baseAlg,
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  · -- The last column of `l` vanishes, and with it `det l` and both sides.
    have hdet : Matrix.det (fun i j ↦ (t.val.2 i j).fst) = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero (Fin.last d) fun i ↦ (t.property i).2.resolve_left hx
    have hs0 : s = 0 := hinj (hs.trans (by
      rw [hdet, mul_zero, mul_zero, zero_smul, TensorProduct.zero_tmul, map_zero]
      -- The two zeros differ only in how their types are written.
      rfl))
    rw [hs0, map_zero, hdet, zero_smul, smul_zero]
    -- The two zeros differ only in how their types are written.
    rfl

variable (d) in
/-- A witness `l` of `snocRel d` at `((v, x), l)` is a witness of `symbolRel (d + 1)` at the
point `(v, x)` of `𝔸^(d + 1)`. -/
lemma snoc_mem_symbolRel (X : HodgePair.{u} k) (e : (sqZeroExt ⋙ (𝔸 d ⊗ 𝔸 1)).obj X)
    (l : (𝔸ₕ(d + 1)).obj X) (h : (e, l) ∈ (snocRel d).obj X) :
    ((Functor.whiskerLeft sqZeroExt (affineSpaceSnoc k d)).app X e,
      (𝟙 (𝔸ₕ(d + 1)) : _ ⟶ _).app X l) ∈ (symbolRel (d + 1)).obj X := by
  refine mem_symbolRel_iff.2 (Eq.trans ?_ (mem_snocRel_iff.1 h).1)
  exact congrArg (fun w : Fin (d + 1) → TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg) ↦
      (fun j ↦ (l j).fst) ⬝ᵥ fun j ↦ (w j).fst)
    (affineSpaceSnoc_app_apply k d (sqZeroExt.obj X) e)

variable (d) in
/-- The comparison of witnessed points from `snocRel d` to `symbolRel (d + 1)`: a point `(v, x)`
goes to `(v, x)` as a point of `𝔸^(d + 1)`, and the witnesses are kept. -/
noncomputable def snocToSymbol (m : ℕ) :
    Witnessed.functor (snocRel (k := k) d) m ⟶
      𝟭 _ ⋙ Witnessed.functor (symbolRel (k := k) (d + 1)) m :=
  Functor.witnessedComparison (𝟭 _) (symbolRel (d + 1)) (snocRel d)
    (Functor.whiskerLeft sqZeroExt (affineSpaceSnoc k d)) (𝟙 _)
    (snoc_mem_symbolRel d) m

variable (d) in
/-- `snocToSymbol d` commutes with reindexing the witnesses. -/
lemma whiskerRight_reindex_comp_snocToSymbol {m n : ℕ} (g : Fin m → Fin n) :
    Functor.whiskerRight (Witnessed.reindex (snocRel (k := k) d) g) AddCommGrpCat.free ≫
        Functor.whiskerRight (snocToSymbol d m) AddCommGrpCat.free =
      Functor.whiskerRight (snocToSymbol d n) AddCommGrpCat.free ≫
        (𝟭 _).map (Functor.whiskerRight (Witnessed.reindex (symbolRel (k := k) (d + 1)) g)
          AddCommGrpCat.free) :=
  Functor.witnessedComparison_reindex (𝟭 _) (symbolRel (d + 1)) (snocRel d)
    (Functor.whiskerLeft sqZeroExt (affineSpaceSnoc k d)) (𝟙 _)
    (snoc_mem_symbolRel d) g

variable (d) in
/-- The pairs with `v` or `x` unimodular map to unimodular points of `𝔸^(d + 1)`. -/
lemma le_preimage_whiskerLeft_affineSpaceSnoc :
    𝕌' d ≤ (𝕌ₕ (d + 1)).preimage (Functor.whiskerLeft sqZeroExt (affineSpaceSnoc k d)) :=
  fun X _ hp ↦ (Subfunctor.mem_whiskerLeft_obj_iff _ _ _).2
    (unimodular_preimage_fst_sup_unimodular_preimage_snd_le_preimage_snoc k d (sqZeroExt.obj X)
      ((Subfunctor.mem_whiskerLeft_obj_iff _ _ _).1 hp))

variable (d) in
/-- On points without witnesses, `snocToSymbol d 0` is the map of relative chains induced by
`(v, x) ↦ (v, x)`. -/
lemma cokernel_π_relativeFreeMap_snoc_comp_fromRelative :
    cokernel.π (Functor.whiskerRight (𝕌' d).ι AddCommGrpCat.free) ≫
        (𝕌' d).relativeFreeMap (𝕌ₕ (d + 1)) (Functor.whiskerLeft sqZeroExt (affineSpaceSnoc k d))
          (le_preimage_whiskerLeft_affineSpaceSnoc d) ≫
        (𝟭 _).map (Witnessed.fromRelative (exists_symbolRel (d + 1))) =
      Functor.whiskerRight (Witnessed.functorZeroIso (snocRel (k := k) d)).inv
          AddCommGrpCat.free ≫ Functor.whiskerRight (snocToSymbol d 0) AddCommGrpCat.free ≫
        (𝟭 _).map (cokernel.π (Witnessed.boundary (symbolRel (k := k) (d + 1)) 0)) := by
  simp only [Functor.id_map, Subfunctor.π_comp_relativeFreeMap_assoc,
    Witnessed.cokernel_π_fromRelative, ← Functor.whiskerRight_comp_assoc]
  refine congrArg (Functor.whiskerRight · AddCommGrpCat.free ≫ _)
    (NatTrans.ext (funext fun D ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
  rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply, snocToSymbol]
  exact Subtype.ext (Prod.ext (by
    rw [Functor.witnessedComparison_app_val_fst, Witnessed.functorZeroIso_inv_app_fst,
      Witnessed.functorZeroIso_inv_app_fst]) (funext fun i ↦ i.elim0))

variable (d) in
/-- After multiplying by `ω`, the connecting cocycle `snocCocycle d` is `(-1)^d` times the
Grothendieck symbol cocycle in dimension `d + 1`, pulled back along `snocToSymbol d`. -/
lemma snocCocycle_comp_exteriorMulPairing
    {ω : (𝕌₁).toFunctor ⋙ AddCommGrpCat.free ⟶ exteriorAddCommGrp}
    (hω : ∀ (X : HodgePair.{u} k) (v : (𝕌₁).toFunctor.obj X),
      ∃ w : X.Index → X.baseAlg, (v.val 0).fst • w = (v.val 0).snd ∧
        ω.app X (AddCommGrpCat.freeMk v) =
          (ExteriorAlgebra.ι X.baseAlg w : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))) :
    snocCocycle d ≫ ((objectwiseTensor _).obj exteriorAddCommGrp).map ω ≫ exteriorMulPairing =
      (-1 : ℤ) ^ d • (Witnessed.cokernelMap (𝟭 _)
        (fun m ↦ Functor.whiskerRight (snocToSymbol d m) AddCommGrpCat.free)
        (whiskerRight_reindex_comp_snocToSymbol d) (d + 1) ≫
          (𝟭 _).map (symbolCocycle (d + 1))) := by
  refine (cancel_epi (cokernel.π (Witnessed.boundary (snocRel (k := k) d) (d + 1)))).1 ?_
  rw [Preadditive.comp_zsmul, Witnessed.cokernel_π_cokernelMap_assoc, Functor.id_map,
    Functor.id_map, cokernel_π_symbolCocycle]
  refine AddCommGrpCat.free_natTrans_ext fun X t ↦ ?_
  have key : (Functor.whiskerRight (snocToSymbol d (d + 1)) AddCommGrpCat.free ≫
      symbolCochain (d + 1)).app X (AddCommGrpCat.freeMk t) =
        (Matrix.det (fun i j ↦ (t.val.2 i j).fst) •
          ExteriorAlgebra.ιMulti X.baseAlg (d + 1) (fun j ↦ (Fin.snoc (α := fun _ ↦
            TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg)) t.val.1.1 (t.val.1.2 0) j).snd) :
              ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) := by
    rw [NatTrans.comp_app_apply, AddCommGrpCat.freeMk_eq_of,
      AddCommGrpCat.whiskerRight_free_app_of, ← AddCommGrpCat.freeMk_eq_of,
      symbolCochain_app_freeMk, snocToSymbol, Functor.witnessedComparison_app_val_fst]
    simp only [Functor.witnessedComparison_app_val_snd, NatTrans.id_app, types_id_apply]
    exact congrArg (fun w : Fin (d + 1) → TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg) ↦
        (Matrix.det (fun i j ↦ (t.val.2 i j).fst) • ExteriorAlgebra.ιMulti X.baseAlg (d + 1)
          (fun j ↦ (w j).snd) : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)))
      (affineSpaceSnoc_app_apply k d (sqZeroExt.obj X) t.val.1)
  rw [snocCocycle_comp_app_freeMk hω t, ← key]
  simp only [NatTrans.app_zsmul, AddCommGrpCat.hom_zsmul, smul_apply]
  -- `ConcreteCategory.hom` on `AddCommGrpCat` is `AddCommGrpCat.Hom.hom`.
  rfl

section Ext

variable [Algebra ℚ k] [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

variable (d) in
/-- On square-zero extensions, the external product of `[dT/T]` in dimension `d` with `δ(ω)`,
pulled back along `splitRelative d`, is `[dT/T]` in dimension `d + 1` pulled back along
`(v, x) ↦ (v, x)`. -/
theorem splitRelative_comp_externalProduct_cocycleClass
    {ω : (𝕌₁).toFunctor ⋙ AddCommGrpCat.free ⟶ exteriorAddCommGrp}
    (hω : ∀ (X : HodgePair.{u} k) (v : (𝕌₁).toFunctor.obj X),
      ∃ w : X.Index → X.baseAlg, (v.val 0).fst • w = (v.val 0).snd ∧
        ω.app X (AddCommGrpCat.freeMk v) =
          (ExteriorAlgebra.ι X.baseAlg w : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))) :
    (Ext.mk₀ (splitRelative d)).comp (Ext.externalProduct exteriorMulPairing
      (Witnessed.cocycleClass.{t} (exists_symbolRel d) exteriorAddCommGrp d (symbolCocycle d))
      ((𝕌₁).shortExact_free.extClass.comp (Ext.mk₀ ω) (add_zero 1)) rfl) (zero_add (d + 1)) =
      (Ext.mk₀ ((𝕌' d).relativeFreeMap (𝕌ₕ(d + 1))
        (Functor.whiskerLeft sqZeroExt (affineSpaceSnoc k d))
        (le_preimage_whiskerLeft_affineSpaceSnoc d))).comp
        (Witnessed.cocycleClass.{t} (exists_symbolRel (d + 1)) exteriorAddCommGrp (d + 1)
          (symbolCocycle (d + 1))) (zero_add (d + 1)) := by
  have hsplit := Witnessed.map_cocycleClass.{t} (exists_symbolRel (k := k) d)
    (exists_snocRel (k := k) d)
    ((objectwiseTensor _).flip.obj 𝒩₁) (𝟙 _) (snocSplit d)
    (cokernel_π_splitRelative_comp_fromRelative d) whiskerRight_reindex_comp_snocSplit
    (symbolCocycle d)
  rw [Ext.comp_mk₀_id, Category.comp_id, ← snocSplitCocycle] at hsplit
  have hsnoc := Witnessed.map_cocycleClass.{t} (exists_symbolRel (k := k) (d + 1))
    (exists_snocRel (k := k) d)
    (𝟭 _) (𝟙 _) (fun m ↦ Functor.whiskerRight (snocToSymbol d m) AddCommGrpCat.free)
    (cokernel_π_relativeFreeMap_snoc_comp_fromRelative d)
    (whiskerRight_reindex_comp_snocToSymbol d) (symbolCocycle (d + 1))
  rw [Ext.id_mapExactFunctor, Ext.comp_mk₀_id, Category.comp_id] at hsnoc
  have hext : (Witnessed.cocycleClass.{t} (exists_snocRel (k := k) d)
      (((objectwiseTensor _).flip.obj 𝒩₁).obj exteriorAddCommGrp) d (snocSplitCocycle d)).comp
        shortExact_exterior_tensor_free.extClass rfl =
      Witnessed.cocycleClass (exists_snocRel d) _ (d + 1) (snocCocycle d) :=
    Witnessed.cocycleClass_comp_extClass (exists_snocRel d) shortExact_exterior_tensor_free
      (snocSplitCocycle d) (snocLift d) (cokernel_π_snocSplitCocycle d) (snocCocycle d)
      (cokernel_π_snocCocycle_comp d)
  rw [Witnessed.externalProduct_cocycleClass_extClass_comp, Ext.comp_zsmul,
    ← Ext.comp_assoc_of_first_deg_zero, hsplit, ← Ext.comp_assoc_of_third_deg_zero, hext, hsnoc,
    Witnessed.cocycleClass_apply, Witnessed.cocycleClass_apply, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, snocCocycle_comp_exteriorMulPairing d hω, ← Ext.addEquiv₀_symm_apply,
    map_zsmul, Ext.addEquiv₀_symm_apply, Ext.comp_zsmul, smul_smul, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_zsmul]

/-- **Multiplicativity of Grothendieck's symbol.** Over a `ℚ`-algebra `k`, the cross product of
`[dT/T] ∈ H^d_Hdg(𝔸^d, 𝔸^d ∖ 0)` and `[dT/T] ∈ H^1_Hdg(𝔸^1, 𝔸^1 ∖ 0)`, pulled back to the pair
`(𝔸^d × 𝔸^1, 𝕌)` with `𝕌` the pairs `(v, x)` with `v` or `x` unimodular, is the pull-back of
`[dT/T] ∈ H^(d+1)_Hdg(𝔸^(d+1), 𝔸^(d+1) ∖ 0)` along `(v, x) ↦ (v, x)`. -/
theorem hodgeCohomologyPullback_hodgeCohomologyCross_symbolClass :
    NatTrans.hodgeCohomologyPullback (Subfunctor.relFreeToTensor
        (unimodular.{u, 0, u} k (Fin d)) (unimodular.{u, 0, u} k (Fin 1))
        (CartesianMonoidalCategory.fst (𝔸 d) (𝔸 1)) (CartesianMonoidalCategory.snd (𝔸 d) (𝔸 1))
        le_rfl) (d + 1)
        (Functor.hodgeCohomologyCross (symbolClass.{t} d) (symbolClass.{t} 1) rfl) =
      NatTrans.hodgeCohomologyPullback ((𝕌 d).relativeFreeMap (unimodular.{u, 0, u} k (Fin (d + 1)))
        (affineSpaceSnoc k d) (unimodular_preimage_fst_sup_unimodular_preimage_snd_le_preimage_snoc
          k d)) (d + 1) (symbolClass.{t} (d + 1)) := by
  obtain ⟨ω, hω, h₁⟩ := exists_toExt_symbolClass_one.{t} (k := k)
  apply (ExtWithAction.toExt _).injective
  rw [NatTrans.toExt_hodgeCohomologyPullback, Functor.toExt_hodgeCohomologyCross,
    toExt_symbolClass, h₁, NatTrans.toExt_hodgeCohomologyPullback, toExt_symbolClass,
    ← Ext.comp_assoc_of_first_deg_zero, Ext.mk₀_comp_mk₀,
    ← Ext.mk₀_comp_externalProduct (γ := ((𝕌 d).whiskerLeftCokernelFreeIso sqZeroExt).hom ≫
      splitRelative d) _ _ _ _ _ _ ((Category.assoc _ _ _).trans
        (Subfunctor.whiskerLeft_relFreeToTensor_comp sqZeroExt _ _ _ _ _ _)),
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_first_deg_zero,
    splitRelative_comp_externalProduct_cocycleClass d hω, ← Ext.comp_assoc_of_first_deg_zero,
    ← Ext.comp_assoc_of_first_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
    Subfunctor.whiskerLeft_relativeFreeMap_comp_whiskerLeftCokernelFreeIso_hom sqZeroExt _ _ _ _
      (le_preimage_whiskerLeft_affineSpaceSnoc d)]

end Ext

end TauCeti.CommAlgCat.HodgePair
