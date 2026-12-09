/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.CochainComplex.DirectSum
public import TauCeti.Algebra.Homology.DG.Module.Right.SingleObj
public import TauCeti.Algebra.Module.GradedModule.GradedObject
public import TauCeti.CategoryTheory.DG.CochainComplex.HomotopyCategory

/-!
# Right DG modules are equivalent to DG modules over the one-object DG category

`TauCeti.DGRightModuleCat.singleObjFunctor` sends a right DG module over a DG algebra
`h : IsDGAlgebra 𝒜 d` to a DG functor `(DGSingleObj h)ᵒᵖ ⥤ C(R)`, and it is fully faithful.  This
file proves that it is essentially surjective, hence an equivalence of categories: a DG module
over the one-object DG category is the same thing as a right DG module over the algebra.

Given a DG functor `F`, write `X` for the complex `F(⋆)` of its unique object.  The right DG module
`TauCeti.DGRightModuleCat.ofDGFunctor F` has as underlying graded module the external direct sum
`⨁ p, X^p`, with its canonical internal grading, and as differential the differential of `X`
(`CochainComplex.directSumDifferential`).  A homogeneous element `a` of degree `n` of the
algebra acts on an element `x` of degree `p` by removing the Koszul sign of the signed right
action of `TauCeti.DGRightModuleCat.toDGFunctor`:

`x · a = (-1) ^ (n * p) • F(a)(x)`.

The DG functor laws of `F` give the right-module laws: preservation of identities gives
`x · 1 = x`, preservation of composition gives `x · (a * b) = (x · a) · b`, and commutation with
the differentials of the Hom complexes gives the right Leibniz rule.  The signs `(-1) ^ (n * p)`
then cancel against those of the signed action, so that the DG module of `ofDGFunctor F` is
isomorphic to `F` (`TauCeti.DGRightModuleCat.toDGFunctorOfDGFunctorIso`), with components the
identification of `X^p` with its copy in the direct sum.

## Main definitions

* `TauCeti.DGRightModuleCat.ofDGFunctor`: the right DG module of a DG module over the one-object
  DG category, with `TauCeti.DGRightModuleCat.ofDGFunctorIncl` the inclusions of the terms of the
  complex.
* `TauCeti.DGRightModuleCat.toDGFunctorOfDGFunctorIso`: its DG module is isomorphic to the
  original DG functor.

## Main results

* `TauCeti.DGRightModuleCat.op_smul_ofDGFunctorIncl`,
  `TauCeti.DGRightModuleCat.differential_ofDGFunctorIncl` and
  `TauCeti.DGRightModuleCat.mem_ofDGFunctor_grading_iff`: the action, differential and grading of
  `ofDGFunctor F` on the terms of the complex.
* `TauCeti.DGRightModuleCat.ofDGFunctorIncl_toDGFunctorOfDGFunctorIso_hom_v_apply`: the
  components of the isomorphism.
* `TauCeti.DGRightModuleCat.singleObjFunctor` is essentially surjective, hence an equivalence
  of categories (`Functor.IsEquivalence`).

## Implementation notes

The right action is assembled from the actions of homogeneous elements as a ring homomorphism
`Aᵐᵒᵖ →+* Module.End R (⨁ p, X^p)`.  The algebra, the ground ring and the modules share one
universe, as for `TauCeti.DGRightModuleCat.singleObjFunctor`.

## References

* B. Keller, *Deriving DG categories*, Sections 1 and 2.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.1.
-/

public section

open CategoryTheory MulOpposite CochainComplex.HomComplex DirectSum

namespace TauCeti

universe u

variable {R : Type u} {A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}

namespace DGRightModuleCat

variable (F : DGFunctor R (DGSingleObj h)ᵒᵖ (CochainComplex (ModuleCat.{u} R) ℤ))

/-! ### The action of the algebra on the complex of the unique object -/

/-- The complex of the unique object. -/
private abbrev cx : CochainComplex (ModuleCat.{u} R) ℤ :=
  F.toEnrichedFunctor.obj (Opposite.op (DGSingleObj.star h))

/-- The action of a homogeneous element of degree `n`: the image under `F` of the corresponding
morphism of the one-object DG category. -/
private noncomputable def action (n : ℤ) : 𝒜 n →ₗ[R] Cochain (cx F) (cx F) n :=
  F.toEnrichedFunctor.dgMap n (X := Opposite.op (DGSingleObj.star h))
      (Y := Opposite.op (DGSingleObj.star h)) ∘ₗ
    (DGSingleObj.dgHomEquiv (DGSingleObj.star h) (DGSingleObj.star h) n).symm.toLinearMap

private theorem action_apply {n : ℤ} (a : 𝒜 n) :
    action F n a = F.toEnrichedFunctor.dgMap n
      ((DGSingleObj.dgHomEquiv (DGSingleObj.star h) (DGSingleObj.star h) n).symm a) :=
  (rfl)

private theorem action_dgHomEquiv {n : ℤ}
    (f : DGHom R n (Opposite.op (DGSingleObj.star h)) (Opposite.op (DGSingleObj.star h))) :
    action F n (DGSingleObj.dgHomEquiv (DGSingleObj.star h) (DGSingleObj.star h) n f) =
      F.toEnrichedFunctor.dgMap n f := by
  rw [action_apply, LinearEquiv.symm_apply_apply]

/-- The unit acts as the identity. -/
private theorem action_one (e : 𝒜 0) (he : (e : A) = 1) :
    action F 0 e = Cochain.ofHom (𝟙 (cx F)) := by
  have hid : (DGSingleObj.dgHomEquiv (DGSingleObj.star h) (DGSingleObj.star h) 0).symm e =
      dgId R (Opposite.op (DGSingleObj.star h)) := by
    apply (DGSingleObj.dgHomEquiv (DGSingleObj.star h) (DGSingleObj.star h) 0).injective
    apply Subtype.ext
    rw [LinearEquiv.apply_symm_apply, he, dgId_op]
    exact (DGSingleObj.dgHomEquiv_dgId _).symm
  rw [action_apply, hid, EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex]

/-- The action of `d a` is the differential of the action of `a`. -/
private theorem action_d {n : ℤ} (a : 𝒜 n) (a' : 𝒜 (n + 1)) (ha : (a' : A) = d a) :
    action F (n + 1) a' = δ n (n + 1) (action F n a) := by
  have hd : (DGSingleObj.dgHomEquiv (DGSingleObj.star h) (DGSingleObj.star h) (n + 1)).symm a' =
      dgDifferential (C := (DGSingleObj h)ᵒᵖ) R n
        ((DGSingleObj.dgHomEquiv (DGSingleObj.star h) (DGSingleObj.star h) n).symm a) := by
    apply (DGSingleObj.dgHomEquiv (DGSingleObj.star h) (DGSingleObj.star h) (n + 1)).injective
    apply Subtype.ext
    rw [LinearEquiv.apply_symm_apply, ha]
    -- The differential of the opposite DG category is that of the original one.
    refine Eq.trans ?_ (DGSingleObj.dgHomEquiv_dgDifferential n _).symm
    rw [LinearEquiv.apply_symm_apply]
  rw [action_apply, action_apply, hd, EnrichedFunctor.dgMap_dgDifferential,
    dgDifferential_linearHomComplex]

/-- The action of a product is the composite of the actions, first that of `a` and then that of
`b`, up to the Koszul sign `(-1) ^ (p * q)`. -/
private theorem action_mul {p q n : ℤ} (a : 𝒜 p) (b : 𝒜 q) (c : 𝒜 n) (hc : (c : A) = a * b)
    (hpq : p + q = n) :
    action F n c = (p * q).negOnePow • (action F p a).comp (action F q b) hpq := by
  have hcomp : (DGSingleObj.dgHomEquiv (DGSingleObj.star h) (DGSingleObj.star h) n).symm c =
      dgComp (C := (DGSingleObj h)ᵒᵖ) R
        ((DGSingleObj.dgHomEquiv (DGSingleObj.star h) (DGSingleObj.star h) p).symm a)
        ((DGSingleObj.dgHomEquiv (DGSingleObj.star h) (DGSingleObj.star h) q).symm b) hpq := by
    apply (DGSingleObj.dgHomEquiv (DGSingleObj.star h) (DGSingleObj.star h) n).injective
    apply Subtype.ext
    -- The sign of the opposite composition cancels the sign of composition in the algebra.
    rw [LinearEquiv.apply_symm_apply, dgComp_op, map_zsmul_unit, Units.smul_def,
      Submodule.coe_smul_of_tower, DGSingleObj.dgHomEquiv_dgComp]
    simp only [hc, mul_comm q p, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul,
      LinearEquiv.apply_symm_apply]
  rw [action_apply, action_apply, action_apply, hcomp, EnrichedFunctor.dgMap_dgComp,
    dgComp_linearHomComplex]

/-! ### The total module -/

/-- The external direct sum of the terms of the complex of the unique object. -/
private abbrev Total : Type u := (cx F).directSumModule

/-- The action of a homogeneous element `a` of degree `n` on the total module: on an element `x`
of degree `p` it is `(-1) ^ (n * p) • F(a)(x)`. -/
private noncomputable def actHom (n : ℤ) : 𝒜 n →ₗ[R] Module.End R (Total F) where
  toFun a := DirectSum.toModule R ℤ _ fun p ↦
    (n * p).negOnePow • (lof R ℤ (fun q ↦ (cx F).X q) (p + n) ∘ₗ
      ((action F n a).v p (p + n) rfl).hom)
  map_add' a b := by
    ext p x : 2
    simp [Cochain.add_v, smul_add]
  map_smul' r a := by
    ext p x : 2
    simp [Cochain.smul_v, smul_comm r]

private theorem actHom_lof {n p q : ℤ} (hpq : p + n = q) (a : 𝒜 n) (x : (cx F).X p) :
    actHom F n a (lof R ℤ (fun q ↦ (cx F).X q) p x) =
      (n * p).negOnePow • lof R ℤ (fun q ↦ (cx F).X q) q (((action F n a).v p q hpq).hom x) := by
  subst hpq
  simp [actHom]

/-- The action of an arbitrary element, summing the actions of its homogeneous components. -/
private noncomputable def actAll : A →ₗ[R] Module.End R (Total F) :=
  DirectSum.toModule R ℤ _ (actHom F) ∘ₗ (decomposeLinearEquiv 𝒜).toLinearMap

private theorem actAll_of_mem {n : ℤ} {a : A} (ha : a ∈ 𝒜 n) :
    actAll F a = actHom F n ⟨a, ha⟩ := by
  rw [actAll, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply,
    decompose_of_mem 𝒜 ha, ← lof_eq_of R, toModule_lof]

private theorem actAll_lof {n p q : ℤ} (hpq : p + n = q) {a : A} (ha : a ∈ 𝒜 n)
    (x : (cx F).X p) :
    actAll F a (lof R ℤ (fun q ↦ (cx F).X q) p x) =
      (n * p).negOnePow •
        lof R ℤ (fun q ↦ (cx F).X q) q (((action F n ⟨a, ha⟩).v p q hpq).hom x) := by
  rw [actAll_of_mem F ha, actHom_lof F hpq]

/-- The unit acts as the identity. -/
private theorem actAll_one : actAll F 1 = 1 := by
  ext p x : 2
  rw [LinearMap.comp_apply, actAll_lof F (add_zero p) (SetLike.one_mem_graded 𝒜),
    action_one F _ rfl]
  simp

/-- The action is anti-multiplicative: acting by `b * a` is acting by `b` and then by `a`. -/
private theorem actAll_mul (a b : A) : actAll F (b * a) = actAll F a * actAll F b := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a a' ha ha' => rw [mul_add, map_add, ha, ha', map_add, add_mul]
  | @homogeneous m a =>
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add b b' hb hb' => rw [add_mul, map_add, hb, hb', map_add, mul_add]
    | @homogeneous n b =>
      ext r x : 2
      have hba := SetLike.mul_mem_graded b.property a.property
      -- The Koszul sign of `action_mul` makes up the difference of the two signs of the action.
      have hsign : ((n + m) * r).negOnePow * (n * m).negOnePow =
          (n * r).negOnePow * (m * (r + n)).negOnePow := by
        rw [← Int.negOnePow_add, ← Int.negOnePow_add]
        ring_nf
      rw [LinearMap.comp_apply, LinearMap.comp_apply, mul_apply_eq_comp, actAll_lof F rfl hba,
        actAll_lof F rfl b.property, map_zsmul_unit, actAll_lof F (add_assoc r n m) a.property,
        action_mul F b a ⟨_, hba⟩ rfl rfl]
      simp [Cochain.comp_v _ _ rfl r (r + n) (r + (n + m)) rfl (add_assoc r n m), smul_smul,
        hsign]

/-- The right action, as a ring homomorphism from the opposite algebra. -/
private noncomputable def actRingHom : Aᵐᵒᵖ →+* Module.End R (Total F) where
  toFun a := actAll F a.unop
  map_one' := actAll_one F
  map_mul' a b := actAll_mul F a.unop b.unop
  map_zero' := map_zero _
  map_add' a b := map_add (actAll F) a.unop b.unop

/-- The right action of the algebra on the total module. -/
private noncomputable abbrev totalModuleOp : Module Aᵐᵒᵖ (Total F) :=
  Module.compHom _ (actRingHom F)

attribute [local instance] totalModuleOp

private theorem op_smul_eq (a : A) (x : Total F) : op a • x = actAll F a x :=
  (rfl)

private theorem op_smul_lof {n p q : ℤ} (hpq : p + n = q) (a : 𝒜 n) (x : (cx F).X p) :
    op (a : A) • lof R ℤ (fun q ↦ (cx F).X q) p x =
      (n * p).negOnePow • lof R ℤ (fun q ↦ (cx F).X q) q (((action F n a).v p q hpq).hom x) :=
  actAll_lof F hpq a.property x

private instance : IsScalarTower R Aᵐᵒᵖ (Total F) where
  smul_assoc r a x := LinearMap.congr_fun (map_smul (actAll F) r a.unop) x

/-- The grading of the total module by the copies of the terms of the complex. -/
private noncomputable abbrev totalGrading : ℤ → Submodule R (Total F) :=
  (InternalGrading.ofGradedObject R (cx F).X).piece

private instance :
    SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece (totalGrading F) where
  smul_mem {n p} a x ha hx := by
    rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece] at ha
    obtain ⟨y, rfl⟩ := (InternalGrading.mem_ofGradedObject_piece_iff R _).1 hx
    rw [← op_unop a, op_smul_eq, actAll_lof F (q := n +ᵥ p) (by rw [vadd_eq_add, add_comm]) ha]
    exact zsmul_mem (InternalGrading.lof_mem_ofGradedObject_piece R _ _ _) _

/-- The sign by which the Leibniz rule of `ofDGFunctor F` differs from the commutation of `F`
with the differentials, on the term `F(d a)(x)`. -/
private theorem negOnePow_mul_negOnePow_add_one_mul (n q : ℤ) :
    (q.negOnePow : ℤ) * ((n + 1) * q).negOnePow = (n * q).negOnePow := by
  rw [← Units.val_mul, ← Int.negOnePow_add]
  exact congrArg Units.val ((Int.negOnePow_eq_iff _ _).2 ⟨q, by ring⟩)

/-- The sign by which the Leibniz rule of `ofDGFunctor F` differs from the commutation of `F`
with the differentials, on the term `F(a)(d x)`. -/
private theorem negOnePow_mul_negOnePow_add_one_mul_negOnePow_add_one (n q : ℤ) :
    (q.negOnePow : ℤ) * (((n + 1) * q).negOnePow * (n + 1).negOnePow) =
      -(n * (q + 1)).negOnePow := by
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_neg, ← Int.negOnePow_add,
    ← Int.negOnePow_add, ← Int.negOnePow_succ]
  exact congrArg Units.val ((Int.negOnePow_eq_iff _ _).2 ⟨q, by ring⟩)

private theorem isDGRightModule_total :
    IsDGRightModule h (totalGrading F) (cx F).directSumDifferential where
  isHomogeneous := LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
    obtain ⟨y, rfl⟩ := (InternalGrading.mem_ofGradedObject_piece_iff R _).1 hx
    rw [CochainComplex.directSumDifferential_lof]
    exact InternalGrading.lof_mem_ofGradedObject_piece R _ _ _
  sq_zero := (cx F).directSumDifferential_sq
  leibniz {q x} hx a := by
    obtain ⟨y, rfl⟩ := (InternalGrading.mem_ofGradedObject_piece_iff R _).1 hx
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add a b ha hb =>
      rw [MulOpposite.op_add, add_smul, map_add, ha, hb, map_add, MulOpposite.op_add, add_smul,
        add_smul, smul_add]
      abel
    | @homogeneous n a =>
      have hda : d a ∈ 𝒜 (n + 1) := h.map_mem a.property
      rw [CochainComplex.directSumDifferential_lof, op_smul_lof F rfl, map_zsmul_unit,
        CochainComplex.directSumDifferential_lof, op_smul_lof F (add_right_comm q 1 n),
        op_smul_lof (a := ⟨d a, hda⟩) F (add_assoc q n 1).symm, action_d F a ⟨d a, hda⟩ rfl,
        δ_v n (n + 1) rfl _ q (q + n + 1) (add_assoc q n 1).symm (q + n) (q + 1) (by omega) rfl]
      simp only [Units.smul_def, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_zsmul,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_add, map_zsmul,
        smul_add, smul_smul, negOnePow_mul_negOnePow_add_one_mul,
        negOnePow_mul_negOnePow_add_one_mul_negOnePow_add_one, neg_smul]
      abel

/-! ### The right DG module and its DG module -/

/-- The **right DG module of a DG module over the one-object DG category**.  For a DG functor `F`
whose unique object goes to the complex `X`, the underlying graded module is the external direct
sum `⨁ p, X^p` and the differential is that of `X`; a homogeneous element `a` of degree `n` acts on
an element `x` of degree `p` by `(-1) ^ (n * p) • F(a)(x)`. -/
noncomputable def ofDGFunctor : DGRightModuleCat.{u, u, u} h :=
  DGRightModuleCat.of (isDGRightModule_total F)

/-- The inclusion of the term `X^p` of the complex `X` of the unique object into the underlying
module `⨁ p, X^p` of `ofDGFunctor F`. -/
noncomputable def ofDGFunctorIncl (p : ℤ) :
    (F.toEnrichedFunctor.obj (Opposite.op (DGSingleObj.star h))).X p →ₗ[R] ofDGFunctor F :=
  lof R ℤ (fun q ↦ (cx F).X q) p

/-- The inclusion of `X^p` into `ofDGFunctor F` is injective. -/
theorem ofDGFunctorIncl_injective (p : ℤ) : Function.Injective (ofDGFunctorIncl F p) :=
  DirectSum.of_injective (β := fun q ↦ (cx F).X q) p

/-- A homogeneous element `a` of degree `n` acts on the copy of `x ∈ X^p` in `ofDGFunctor F` by
`(-1) ^ (n * p) • F(a)(x)`. -/
theorem op_smul_ofDGFunctorIncl {n p q : ℤ} (hpq : p + n = q) (a : 𝒜 n)
    (x : (F.toEnrichedFunctor.obj (Opposite.op (DGSingleObj.star h))).X p) :
    op (a : A) • ofDGFunctorIncl F p x =
      (n * p).negOnePow • ofDGFunctorIncl F q
        (((F.toEnrichedFunctor.dgMap n (X := Opposite.op (DGSingleObj.star h))
          (Y := Opposite.op (DGSingleObj.star h))
          ((DGSingleObj.dgHomEquiv (DGSingleObj.star h) (DGSingleObj.star h) n).symm a)).v
            p q hpq).hom x) :=
  op_smul_lof F hpq a x

/-- The differential of `ofDGFunctor F` is the differential of the complex of the unique object
on each of its terms. -/
@[simp]
theorem differential_ofDGFunctorIncl (p : ℤ)
    (x : (F.toEnrichedFunctor.obj (Opposite.op (DGSingleObj.star h))).X p) :
    (ofDGFunctor F).differential (ofDGFunctorIncl F p x) =
      ofDGFunctorIncl F (p + 1)
        (((F.toEnrichedFunctor.obj (Opposite.op (DGSingleObj.star h))).d p (p + 1)).hom x) :=
  (cx F).directSumDifferential_lof p x

/-- The elements of degree `p` of `ofDGFunctor F` are those of the copy of `X^p`. -/
theorem mem_ofDGFunctor_grading_iff {p : ℤ} {y : ofDGFunctor F} :
    y ∈ (ofDGFunctor F).grading p ↔ ∃ x, ofDGFunctorIncl F p x = y :=
  InternalGrading.mem_ofGradedObject_piece_iff R _

/-- The identification of the degree-`p` term of the underlying complex of `ofDGFunctor F`, the
copy of `X^p` in the direct sum, with `X^p`. -/
private noncomputable def componentEquiv (p : ℤ) :
    (ofDGFunctor F).toCochainComplex.X p ≃ₗ[R] (cx F).X p :=
  (gradedCochainComplexXEquiv p).trans
    ((LinearEquiv.ofEq _ _ (InternalGrading.ofGradedObject_piece R (cx F).X p)).trans
      (InternalGrading.gradedObjectPieceEquiv R (cx F).X p).symm)

private theorem ofDGFunctorIncl_componentEquiv (p : ℤ)
    (x : (ofDGFunctor F).toCochainComplex.X p) :
    ofDGFunctorIncl F p (componentEquiv F p x) = gradedCochainComplexXEquiv p x := by
  -- `ofDGFunctorIncl` is the direct-sum inclusion, which is the inclusion of the copy of `X^p`.
  exact (InternalGrading.gradedObjectPieceEquiv_apply R (cx F).X p _).symm.trans
    ((congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _)).trans
      (LinearEquiv.coe_ofEq_apply _ _))

/-- The degreewise identification of the underlying complex of `ofDGFunctor F` with the complex
of the unique object. -/
private noncomputable def complexIso : (ofDGFunctor F).toCochainComplex ≅ cx F :=
  HomologicalComplex.Hom.isoOfComponents (fun p ↦ (componentEquiv F p).toModuleIso) (by
    rintro p _ rfl
    ext x
    apply ofDGFunctorIncl_injective F (p + 1)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
      ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
    rw [← differential_ofDGFunctorIncl, ofDGFunctorIncl_componentEquiv,
      ofDGFunctorIncl_componentEquiv, gradedCochainComplexXEquiv_d])

private theorem ofDGFunctorIncl_complexIso_hom_f (p : ℤ)
    (x : (ofDGFunctor F).toCochainComplex.X p) :
    ofDGFunctorIncl F p (((complexIso F).hom.f p).hom x) = gradedCochainComplexXEquiv p x :=
  ofDGFunctorIncl_componentEquiv F p x

/-- The identification of complexes intertwines the action of `F` with the signed right action of
`ofDGFunctor F`. -/
private theorem complexIso_hom_f_naturality {n : ℤ}
    (f : DGHom R n (Opposite.op (DGSingleObj.star h)) (Opposite.op (DGSingleObj.star h)))
    (p q : ℤ) (hpq : p + n = q) :
    (((ofDGFunctor F).toDGFunctor.toEnrichedFunctor.dgMap n f).v p q hpq) ≫
        (complexIso F).hom.f q =
      (complexIso F).hom.f p ≫ ((F.toEnrichedFunctor.dgMap n f).v p q hpq) := by
  ext x
  apply ofDGFunctorIncl_injective F q
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ofDGFunctorIncl_complexIso_hom_f, toDGFunctor_dgMap_v_apply,
    ← ofDGFunctorIncl_complexIso_hom_f, op_smul_ofDGFunctorIncl F hpq, LinearEquiv.symm_apply_apply,
    smul_smul, Int.units_mul_self, one_smul]

/-- `complexIso_hom_f_naturality`, with the identification of complexes written as a closed
degree-zero morphism, as in the naturality condition of `DGFunctor.isoOfComponents`. -/
private theorem complexIso_hom_naturality {n : ℤ}
    (f : DGHom R n (Opposite.op (DGSingleObj.star h)) (Opposite.op (DGSingleObj.star h)))
    (p q : ℤ) (hpq : p + n = q) :
    (((ofDGFunctor F).toDGFunctor.toEnrichedFunctor.dgMap n f).v p q hpq) ≫
        (dgClosedHom R ((cochainComplexToDGClosed R (ModuleCat.{u} R)).map (complexIso F).hom) :
          Cochain (ofDGFunctor F).toCochainComplex (cx F) 0).v q q (add_zero q) =
      (dgClosedHom R ((cochainComplexToDGClosed R (ModuleCat.{u} R)).map (complexIso F).hom) :
          Cochain (ofDGFunctor F).toCochainComplex (cx F) 0).v p p (add_zero p) ≫
        ((F.toEnrichedFunctor.dgMap n f).v p q hpq) := by
  rw [dgClosedHom_cochainComplexToDGClosed_map_v, dgClosedHom_cochainComplexToDGClosed_map_v]
  exact complexIso_hom_f_naturality F f p q hpq

/-- The naturality condition of `DGFunctor.isoOfComponents` for the identification of
complexes. -/
private theorem toDGFunctorOfDGFunctorIso_naturality {X Y : (DGSingleObj h)ᵒᵖ} (n : ℤ)
    (f : DGHom R n X Y) :
    dgComp R ((ofDGFunctor F).toDGFunctor.toEnrichedFunctor.dgMap n f)
        (dgClosedHom R ((cochainComplexToDGClosed R (ModuleCat.{u} R)).mapIso (complexIso F)).hom)
        (add_zero n) =
      dgComp R
        (dgClosedHom R ((cochainComplexToDGClosed R (ModuleCat.{u} R)).mapIso (complexIso F)).hom)
        (F.toEnrichedFunctor.dgMap n f) (zero_add n) := by
  obtain ⟨⟨⟩⟩ := X
  obtain ⟨⟨⟩⟩ := Y
  refine Cochain.ext _ _ fun p q hpq ↦ (dgComp_v R _ _ (add_zero n) p q q hpq (add_zero q)).trans
    (Eq.trans ?_ (dgComp_v R _ _ (zero_add n) p p q (add_zero p) hpq).symm)
  rw [mul_zero, zero_mul, Int.negOnePow_zero, one_smul, one_smul, Functor.mapIso_hom]
  exact complexIso_hom_naturality F f p q hpq

/-- The **DG module of `ofDGFunctor F` is `F`**, with components the identifications of the
homogeneous pieces of the direct sum with the terms of the complex of the unique object. -/
noncomputable def toDGFunctorOfDGFunctorIso : (ofDGFunctor F).toDGFunctor ≅ F :=
  DGFunctor.isoOfComponents (F := (ofDGFunctor F).toDGFunctor.toEnrichedFunctor)
    (G := F.toEnrichedFunctor)
    (fun _ ↦ (cochainComplexToDGClosed R (ModuleCat.{u} R)).mapIso (complexIso F))
    (toDGFunctorOfDGFunctorIso_naturality F)

private theorem dgApp_toDGFunctorOfDGFunctorIso_hom :
    DGNatTrans.dgApp (R := R) (toDGFunctorOfDGFunctorIso F).hom
        (Opposite.op (DGSingleObj.star h)) =
      dgClosedHom R ((cochainComplexToDGClosed R (ModuleCat.{u} R)).mapIso (complexIso F)).hom :=
  DGFunctor.dgApp_isoOfComponents_hom _ (toDGFunctorOfDGFunctorIso_naturality F) _

private theorem dgApp_toDGFunctorOfDGFunctorIso_hom_v (p : ℤ) :
    (DGNatTrans.dgApp (R := R) (toDGFunctorOfDGFunctorIso F).hom
        (Opposite.op (DGSingleObj.star h)) :
      Cochain (ofDGFunctor F).toCochainComplex (cx F) 0).v p p (add_zero p) =
        (complexIso F).hom.f p := by
  rw [dgApp_toDGFunctorOfDGFunctorIso_hom, Functor.mapIso_hom]
  exact dgClosedHom_cochainComplexToDGClosed_map_v R _ p

/-- The component of `toDGFunctorOfDGFunctorIso F` in degree `p` sends the copy in
`ofDGFunctor F` of an element of `X^p` to that element. -/
theorem ofDGFunctorIncl_toDGFunctorOfDGFunctorIso_hom_v_apply (p : ℤ)
    (y : (ofDGFunctor F).toCochainComplex.X p) :
    ofDGFunctorIncl F p
        (((DGNatTrans.dgApp (R := R) (toDGFunctorOfDGFunctorIso F).hom
            (Opposite.op (DGSingleObj.star h)) :
          Cochain (ofDGFunctor F).toCochainComplex
            (F.toEnrichedFunctor.obj (Opposite.op (DGSingleObj.star h))) 0).v p p
              (add_zero p)).hom y) =
      gradedCochainComplexXEquiv p y := by
  rw [dgApp_toDGFunctorOfDGFunctorIso_hom_v, ofDGFunctorIncl_complexIso_hom_f]

/-- **Every DG module over the one-object DG category comes from a right DG module.** -/
instance : (singleObjFunctor (h := h)).EssSurj where
  mem_essImage F :=
    ⟨ofDGFunctor F, ⟨eqToIso (singleObjFunctor_obj _) ≪≫ toDGFunctorOfDGFunctorIso F⟩⟩

/-- **Right DG modules over a DG algebra are equivalent to DG modules over its one-object DG
category.** -/
instance : (singleObjFunctor (h := h)).IsEquivalence where

end DGRightModuleCat

end TauCeti
