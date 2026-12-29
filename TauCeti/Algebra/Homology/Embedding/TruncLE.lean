/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.Embedding.Boundary
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Good truncation of complexes

Let `e : c.Embedding c'` be an embedding of complex shapes with `e.IsTruncLE`, and let `K` be a
homological complex of shape `c'`.  Mathlib's canonical truncation `K.truncLE' e` agrees with the
restriction `K.restriction e` away from the boundary of `e`, and has the cycles of `K` at the
boundary; the comparison `K.truncLE'ToRestriction e` is a monomorphism in each degree.

This file describes that comparison in each degree and proves the universal property it implies:
a morphism `φ : A ⟶ K.restriction e` factors through `K.truncLE' e` as soon as each boundary
component of `φ` is killed by the differential of `K`.

For the embedding `ComplexShape.embeddingDownNat : n ↦ -n` of chain complexes indexed by `ℕ` into
cochain complexes indexed by `ℤ`, the truncation `K.truncLE' embeddingDownNat` is the good
truncation `τ_{≥ 0} K` in homological grading: its degree `n > 0` is `K^{-n}`, its degree `0` is
the cycles `Z⁰ K`, and its homology in degree `n` is `H^{-n} K`.  The last section records the
inclusion of each of its degrees into `K` and how it meets the differentials.
`HomologicalComplex.truncLE'HomologyIso` gives the homology comparison for an arbitrary
embedding of complex shapes, including boundary degrees, naturally in `K`. Away from the boundary,
the inclusion `K.truncLE e ⟶ K` of the canonical truncation and, when `e.IsTruncGE`, the projection
`K ⟶ K.truncGE e` are isomorphisms in each degree.

## Main definitions and results

* `HomologicalComplex.truncLE'ToRestriction_f_eq_iso_hom_iso_inv` and
  `HomologicalComplex.truncLE'ToRestriction_f_eq_iso_hom_iCycles_iso_inv`: the components of
  `K.truncLE'ToRestriction e` away from and at the boundary.
* `HomologicalComplex.truncLE'ToRestriction_f_comp_d`: at the boundary, the comparison is killed
  by the differential of `K`.
* `HomologicalComplex.isIso_ιTruncLE_f` and `HomologicalComplex.isIso_πTruncGE_f`: away from
  the boundary, the canonical truncation maps are isomorphisms in each degree.
* `HomologicalComplex.liftTruncLE'`: the factorization of a morphism into `K.restriction e`
  whose boundary components are killed by the differential, and
  `HomologicalComplex.liftTruncLE'_truncLE'ToRestriction`, its defining property.
* `HomologicalComplex.truncGEMap_add` and `HomologicalComplex.truncLEMap_add`: the canonical
  truncations are additive functors, so they apply termwise to complexes of complexes.
* `ComplexShape.Embedding.shortComplexTruncLEFunctor`: the cokernel sequences of the truncations
  `K.truncLE e ⟶ K`, functorially in `K`.
* `CochainComplex.truncLE'ToX`: the inclusion of degree `n` of `τ_{≥ 0} K` into `K^{-n}`, with
  `CochainComplex.truncLE'ToX_d_succ` and `CochainComplex.truncLE'ToX_zero_d` for the
  differentials.
-/
public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C : Type*} [Category* C] [HasZeroMorphisms C]
  (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncLE] [∀ i', K.HasHomology i']

/-- Away from the boundary, the comparison `K.truncLE' e ⟶ K.restriction e` is the identity of
`K.X i'` up to the canonical isomorphisms. -/
lemma truncLE'ToRestriction_f_eq_iso_hom_iso_inv {i : ι} {i' : ι'} (hi' : e.f i = i')
    (hi : ¬ e.BoundaryLE i) :
    (K.truncLE'ToRestriction e).f i =
      (K.truncLE'XIso e hi' hi).hom ≫ (K.restrictionXIso e hi').inv := by
  -- Mathlib defines `truncLE'` and its comparison maps by dualizing `truncGE'`, so we dualize the
  -- description of `restrictionToTruncGE'` away from the boundary.
  subst hi'
  apply Quiver.Hom.op_inj
  rw [truncLE'ToRestriction, unopFunctor_map_f, Quiver.Hom.unop_op, Quiver.Hom.op_unop,
    K.op.restrictionToTruncGE'_f_eq_iso_hom_iso_inv e.op rfl
      (by rwa [ComplexShape.Embedding.op_boundaryGE_iff])]
  -- Both restriction isomorphisms are identities, and `truncLE'XIso` is the opposite of the
  -- inverse of `truncGE'XIso`.
  simp only [restriction_X, ComplexShape.Embedding.op_f, op_X, restrictionXIso, eqToIso_refl,
    Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id, truncLE'XIso, Iso.unop_symm,
    Iso.symm_hom, Iso.unop_inv, Quiver.Hom.op_unop]

/-- At the boundary, the comparison `K.truncLE' e ⟶ K.restriction e` is the inclusion of the
cycles of `K`, up to the canonical isomorphisms. -/
lemma truncLE'ToRestriction_f_eq_iso_hom_iCycles_iso_inv {i : ι} {i' : ι'} (hi' : e.f i = i')
    (hi : e.BoundaryLE i) :
    (K.truncLE'ToRestriction e).f i =
      (K.truncLE'XIsoCycles e hi' hi).hom ≫ K.iCycles i' ≫ (K.restrictionXIso e hi').inv := by
  -- Mathlib defines `truncLE'` and its comparison maps by dualizing `truncGE'`, so we dualize the
  -- description of `restrictionToTruncGE'` at the boundary.
  subst hi'
  apply Quiver.Hom.op_inj
  -- Under `opcyclesOpIso`, the projection `K.op.pOpcycles` is the opposite of `K.iCycles`.
  have h : K.op.pOpcycles (e.f i) = (K.iCycles (e.f i)).op ≫ (K.opcyclesOpIso (e.f i)).inv :=
    (Iso.eq_comp_inv _).2 (K.sc (e.f i)).op_pOpcycles_opcyclesOpIso_hom
  rw [truncLE'ToRestriction, unopFunctor_map_f, Quiver.Hom.unop_op, Quiver.Hom.op_unop,
    K.op.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv e.op rfl
      (by rwa [ComplexShape.Embedding.op_boundaryGE_iff])]
  -- Both restriction isomorphisms are identities, `truncLE'XIsoCycles` is the unop of the
  -- inverse of `truncGE'XIsoOpcycles` followed by the unop of the inverse of `opcyclesOpIso`,
  -- and `h` rewrites `K.op.pOpcycles`.
  simp only [restriction_X, ComplexShape.Embedding.op_f, op_X, restrictionXIso, eqToIso_refl,
    Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id, h, Category.assoc,
    truncLE'XIsoCycles, Iso.trans_hom, Iso.symm_hom, Iso.unop_inv, op_comp, Opposite.op_unop,
    Quiver.Hom.op_unop]

/-- At the boundary, the comparison `K.truncLE' e ⟶ K.restriction e` lands in the cycles of `K`:
it is killed by the differential of `K`. -/
@[reassoc (attr := simp)]
lemma truncLE'ToRestriction_f_comp_d {i : ι} {i' : ι'} (hi' : e.f i = i') (hi : e.BoundaryLE i)
    (j' : ι') :
    (K.truncLE'ToRestriction e).f i ≫ (K.restrictionXIso e hi').hom ≫ K.d i' j' = 0 := by
  simp [K.truncLE'ToRestriction_f_eq_iso_hom_iCycles_iso_inv e hi' hi]

instance : Mono (K.truncLE'ToRestriction e) := mono_of_mono_f _ inferInstance

variable {K e} {A : HomologicalComplex C c} (φ : A ⟶ K.restriction e)
  (hφ : ∀ i, e.BoundaryLE i → ∀ i' (hi' : e.f i = i') j',
    φ.f i ≫ (K.restrictionXIso e hi').hom ≫ K.d i' j' = 0)

namespace liftTruncLE'

open scoped Classical in
/-- Auxiliary definition for `HomologicalComplex.liftTruncLE'`. -/
private noncomputable def f (i : ι) : A.X i ⟶ (K.truncLE' e).X i :=
  if hi : e.BoundaryLE i then
    K.liftCycles (φ.f i ≫ (K.restrictionXIso e rfl).hom) _ rfl (by simpa using hφ i hi _ rfl _) ≫
      (K.truncLE'XIsoCycles e rfl hi).inv
  else
    φ.f i ≫ (K.restrictionXIso e rfl).hom ≫ (K.truncLE'XIso e rfl hi).inv

open scoped Classical in
/-- `HomologicalComplex.liftTruncLE'.f` lifts the components of `φ`. -/
@[reassoc]
private lemma f_comp (i : ι) : f φ hφ i ≫ (K.truncLE'ToRestriction e).f i = φ.f i := by
  by_cases hi : e.BoundaryLE i
  · rw [f, dite_eq_left hi, K.truncLE'ToRestriction_f_eq_iso_hom_iCycles_iso_inv e rfl hi]
    simp
  · rw [f, dite_eq_right hi, K.truncLE'ToRestriction_f_eq_iso_hom_iso_inv e rfl hi]
    simp

end liftTruncLE'

/-- A morphism `φ : A ⟶ K.restriction e` whose components at the boundary of `e` are killed by
the differential of `K` factors through the canonical truncation `K.truncLE' e`. -/
noncomputable def liftTruncLE' : A ⟶ K.truncLE' e where
  f := liftTruncLE'.f φ hφ
  comm' i j _ := by
    rw [← cancel_mono ((K.truncLE'ToRestriction e).f j), Category.assoc, Category.assoc,
      ← (K.truncLE'ToRestriction e).comm, liftTruncLE'.f_comp_assoc, liftTruncLE'.f_comp, φ.comm]

/-- The defining property of `HomologicalComplex.liftTruncLE'`; it determines the lift, since
`K.truncLE'ToRestriction e` is a monomorphism. -/
@[reassoc (attr := simp)]
lemma liftTruncLE'_truncLE'ToRestriction :
    liftTruncLE' φ hφ ≫ K.truncLE'ToRestriction e = φ := by
  ext i
  exact liftTruncLE'.f_comp φ hφ i

section Homology

variable [HasZeroObject C]

/-- The comparison of good truncation with extension by zero is natural. -/
@[reassoc]
lemma truncLEIso_hom_naturality {L : HomologicalComplex C c'} [∀ i, L.HasHomology i]
    (φ : K ⟶ L) :
    truncLEMap φ e ≫ (L.truncLEIso e).hom =
      (K.truncLEIso e).hom ≫ extendMap (truncLE'Map φ e) e := by
  ext i
  -- Both the truncation and its comparison with extension are defined by dualizing extension.
  -- Express their components using the same optional degree so that it can be eliminated.
  change (extend.mapX (truncGE'Map ((opFunctor C c').map φ.op) e.op) (e.r i)).unop ≫
      (extend.XOpIso (L.truncLE' e) (e.r i)).inv.unop =
    (extend.XOpIso (K.truncLE' e) (e.r i)).inv.unop ≫
      extend.mapX (truncLE'Map φ e) (e.r i)
  cases e.r i <;> dsimp [extend.XOpIso, extend.mapX, extend.X, truncLE'Map, unopFunctor]
  · exact (Limits.isZero_zero Cᵒᵖ).unop.eq_of_src _ _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

variable (K e)

/-- Good truncation preserves homology at every degree of the embedded complex shape,
including its boundary degrees. -/
noncomputable def truncLE'HomologyIso (i : ι) :
    (K.truncLE' e).homology i ≅ K.homology (e.f i) :=
  ((K.truncLE' e).extendHomologyIso e (j := i) rfl).symm ≪≫
    homologyMapIso (K.truncLEIso e).symm (e.f i) ≪≫
      asIso (homologyMap (K.ιTruncLE e) (e.f i))

variable {K e}

/-- The homology comparison for good truncation is natural in the original complex. -/
@[reassoc]
lemma truncLE'HomologyIso_hom_naturality {L : HomologicalComplex C c'}
    [∀ i, L.HasHomology i] (φ : K ⟶ L) (i : ι) :
    homologyMap (truncLE'Map φ e) i ≫ (L.truncLE'HomologyIso e i).hom =
      (K.truncLE'HomologyIso e i).hom ≫ homologyMap φ (e.f i) := by
  -- The comparison with extension by zero is natural, and so is its composite with `ιTruncLE`.
  have ht : extendMap (truncLE'Map φ e) e ≫ (L.truncLEIso e).inv =
      (K.truncLEIso e).inv ≫ truncLEMap φ e := by
    rw [Iso.comp_inv_eq, Category.assoc, truncLEIso_hom_naturality, Iso.inv_hom_id_assoc]
  have hc : extendMap (truncLE'Map φ e) e ≫ (L.truncLEIso e).inv ≫ L.ιTruncLE e =
      (K.truncLEIso e).inv ≫ K.ιTruncLE e ≫ φ := by
    rw [reassoc_of% ht, ιTruncLE_naturality]
  rw [← cancel_epi ((K.truncLE' e).extendHomologyIso e (j := i) rfl).hom,
    ← Category.assoc, ← extendHomologyIso_hom_naturality]
  simp only [truncLE'HomologyIso, Iso.trans_hom, Iso.symm_hom, homologyMapIso_hom, asIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  simpa only [homologyMap_comp, Category.assoc] using
    congrArg (fun g ↦ homologyMap g (e.f i)) hc

/-- The map on good truncations is a quasi-isomorphism exactly when the original map
is a quasi-isomorphism in the degrees of the embedded complex shape. -/
lemma quasiIso_truncLE'Map_iff {L : HomologicalComplex C c'} [∀ i, L.HasHomology i]
    (φ : K ⟶ L) : QuasiIso (truncLE'Map φ e) ↔ ∀ i, QuasiIsoAt φ (e.f i) := by
  rw [quasiIso_iff]
  refine forall_congr' fun i ↦ ?_
  rw [quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff_isIso_homologyMap,
    ← isIso_comp_right_iff _ (L.truncLE'HomologyIso e i).hom,
    K.truncLE'HomologyIso_hom_naturality, isIso_comp_left_iff]

end Homology

end HomologicalComplex

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  (K : HomologicalComplex C c') (e : c.Embedding c') [∀ i', K.HasHomology i']

/-- Away from the boundary of `e`, the projection `K ⟶ K.truncGE e` onto the canonical truncation
is an isomorphism in each degree. -/
lemma isIso_πTruncGE_f [e.IsTruncGE] {i : ι} {i' : ι'} (hi' : e.f i = i')
    (hi : ¬ e.BoundaryGE i) : IsIso ((K.πTruncGE e).f i') := by
  rw [πTruncGE, e.isIso_liftExtend_f_iff _ _ hi']
  exact K.isIso_restrictionToTruncGE' e i hi

/-- Away from the boundary of `e`, the inclusion `K.truncLE e ⟶ K` of the canonical truncation is
an isomorphism in each degree. -/
lemma isIso_ιTruncLE_f [e.IsTruncLE] {i : ι} {i' : ι'} (hi' : e.f i = i')
    (hi : ¬ e.BoundaryLE i) : IsIso ((K.ιTruncLE e).f i') := by
  -- The inclusion is defined as the opposite of the projection for the opposite complex.
  have := K.op.isIso_πTruncGE_f e.op hi' (by simpa using hi)
  exact inferInstanceAs (IsIso ((K.op.πTruncGE e.op).f i').unop)

end HomologicalComplex

/-! ### Additivity of the canonical truncations -/

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C : Type*} [Category* C] [Preadditive C] {K L : HomologicalComplex C c'} (φ φ' : K ⟶ L)
  (e : c.Embedding c') [∀ i', K.HasHomology i'] [∀ i', L.HasHomology i']

section TruncGE

variable [e.IsTruncGE]

/-- The morphism `K.truncGE' e ⟶ L.truncGE' e` induced by a morphism `K ⟶ L` is additive in the
morphism. -/
@[simp]
lemma truncGE'Map_add : truncGE'Map (φ + φ') e = truncGE'Map φ e + truncGE'Map φ' e := by
  ext i
  by_cases hi : e.BoundaryGE i
  · simp [truncGE'Map_f_eq_opcyclesMap _ _ hi rfl]
  · simp [truncGE'Map_f_eq _ _ hi rfl]

/-- The morphism `K.truncGE e ⟶ L.truncGE e` induced by a morphism `K ⟶ L` is additive in the
morphism. -/
@[simp]
lemma truncGEMap_add [HasZeroObject C] :
    truncGEMap (φ + φ') e = truncGEMap φ e + truncGEMap φ' e := by
  simp only [truncGEMap, truncGE'Map_add, Functor.map_add]

end TruncGE

/-- The morphism `K.truncLE e ⟶ L.truncLE e` induced by a morphism `K ⟶ L` is additive in the
morphism. -/
@[simp]
lemma truncLEMap_add [e.IsTruncLE] [HasZeroObject C] :
    truncLEMap (φ + φ') e = truncLEMap φ e + truncLEMap φ' e := by
  -- `truncLEMap` is the dual of `truncGEMap` for the opposite complexes
  simp only [truncLEMap, op_add, Functor.map_add, truncGEMap_add]
  exact (unopFunctor C c'.symm).map_add

end HomologicalComplex

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  (C : Type*) [Category* C] [Preadditive C] [HasZeroObject C] [CategoryWithHomology C]

/-- The canonical truncation functor `K ↦ K.truncGE e` is additive. -/
instance [e.IsTruncGE] : (e.truncGEFunctor C).Additive where
  map_add := HomologicalComplex.truncGEMap_add _ _ _

/-- The canonical truncation functor `K ↦ K.truncLE e` is additive. -/
instance [e.IsTruncLE] : (e.truncLEFunctor C).Additive where
  map_add := HomologicalComplex.truncLEMap_add _ _ _

end ComplexShape.Embedding

namespace ComplexShape.Embedding

section ShortComplexTruncLE

open HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c') [e.IsTruncLE] (C : Type*) [Category* C] [Abelian C]

/-- The cokernel sequences `K.truncLE e ⟶ K ⟶ cokernel (K.ιTruncLE e)` of
`HomologicalComplex.shortComplexTruncLE`, functorially in the complex `K`. A morphism acts by
`HomologicalComplex.truncLEMap` on the truncations and by the induced map on the cokernels. The
body is exposed because the components of the image of a morphism are stated in terms of these
short complexes, so their types only make sense once its values unfold. -/
@[expose]
noncomputable def shortComplexTruncLEFunctor :
    HomologicalComplex C c' ⥤ ShortComplex (HomologicalComplex C c') where
  obj K := K.shortComplexTruncLE e
  map {K L} φ :=
    { τ₁ := truncLEMap φ e
      τ₂ := φ
      τ₃ := cokernel.map _ _ (truncLEMap φ e) φ (ιTruncLE_naturality φ e)
      comm₁₂ := ιTruncLE_naturality φ e
      comm₂₃ := by simp [shortComplexTruncLE] }
  map_id K := by
    ext : 1
    · exact truncLEMap_id K e
    · rfl
    · refine (cancel_epi (cokernel.π _)).1 ?_
      simp only [cokernel.π_desc, Category.id_comp, ShortComplex.id_τ₃]
      -- the cokernel is the last term of `K.shortComplexTruncLE e`
      exact (Category.comp_id _).symm
  map_comp φ ψ := by
    ext : 1
    · exact truncLEMap_comp φ ψ e
    · rfl
    · exact (cancel_epi (cokernel.π _)).1 (by simp [truncLEMap_comp])

variable {e C}

/-- On objects, `ComplexShape.Embedding.shortComplexTruncLEFunctor` is
`HomologicalComplex.shortComplexTruncLE`. -/
@[simp]
lemma shortComplexTruncLEFunctor_obj (K : HomologicalComplex C c') :
    (e.shortComplexTruncLEFunctor C).obj K = K.shortComplexTruncLE e := (rfl)

/-- On truncations, `ComplexShape.Embedding.shortComplexTruncLEFunctor` acts by
`HomologicalComplex.truncLEMap`. -/
@[simp]
lemma shortComplexTruncLEFunctor_map_τ₁ {K L : HomologicalComplex C c'} (φ : K ⟶ L) :
    ((e.shortComplexTruncLEFunctor C).map φ).τ₁ = truncLEMap φ e := (rfl)

/-- On the middle terms, `ComplexShape.Embedding.shortComplexTruncLEFunctor` acts by the given
morphism. -/
@[simp]
lemma shortComplexTruncLEFunctor_map_τ₂ {K L : HomologicalComplex C c'} (φ : K ⟶ L) :
    ((e.shortComplexTruncLEFunctor C).map φ).τ₂ = φ := (rfl)

/-- On the cokernels, `ComplexShape.Embedding.shortComplexTruncLEFunctor` acts by the map induced
on the cokernels of `HomologicalComplex.ιTruncLE`. -/
@[simp]
lemma shortComplexTruncLEFunctor_map_τ₃ {K L : HomologicalComplex C c'} (φ : K ⟶ L) :
    ((e.shortComplexTruncLEFunctor C).map φ).τ₃ =
      cokernel.map _ _ (truncLEMap φ e) φ (ιTruncLE_naturality φ e) := (rfl)

/-- On the cokernels, `ComplexShape.Embedding.shortComplexTruncLEFunctor` is compatible with the
cokernel projections. -/
@[reassoc]
lemma shortComplexTruncLE_g_comp_shortComplexTruncLEFunctor_map_τ₃
    {K L : HomologicalComplex C c'} (φ : K ⟶ L) :
    (K.shortComplexTruncLE e).g ≫ ((e.shortComplexTruncLEFunctor C).map φ).τ₃ =
      φ ≫ (L.shortComplexTruncLE e).g :=
  cokernel.π_desc _ _ _

end ShortComplexTruncLE

end ComplexShape.Embedding

namespace CochainComplex

open ComplexShape HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  (K : CochainComplex C ℤ) [∀ i, K.HasHomology i]

/-- The inclusion of degree `n` of the good truncation `τ_{≥ 0} K = K.truncLE' embeddingDownNat`
into `K^{-n}`: an isomorphism for `n > 0`, and the inclusion of the cycles for `n = 0`. -/
noncomputable def truncLE'ToX (n : ℕ) : (K.truncLE' embeddingDownNat).X n ⟶ K.X (-n) :=
  (K.truncLE'ToRestriction embeddingDownNat).f n ≫
    (K.restrictionXIso embeddingDownNat (embeddingDownNat_f n)).hom

/-- `CochainComplex.truncLE'ToX` is the comparison with the restriction, followed by the
identification of degree `n` of the restriction with `K^{-n}`. -/
lemma truncLE'ToX_def (n : ℕ) :
    K.truncLE'ToX n = (K.truncLE'ToRestriction embeddingDownNat).f n ≫
      (K.restrictionXIso embeddingDownNat (embeddingDownNat_f n)).hom := (rfl)

instance (n : ℕ) : Mono (K.truncLE'ToX n) := by
  rw [truncLE'ToX_def]
  infer_instance

/-- The inclusions `CochainComplex.truncLE'ToX` commute with the differentials in positive
degrees. -/
@[reassoc]
lemma truncLE'ToX_d_succ (n : ℕ) :
    K.truncLE'ToX (n + 1) ≫ K.d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) =
      (K.truncLE' embeddingDownNat).d (n + 1) n ≫ K.truncLE'ToX n := by
  have := (K.truncLE'ToRestriction embeddingDownNat).comm (n + 1) n
  rw [K.restriction_d_eq embeddingDownNat (embeddingDownNat_f (n + 1)) (embeddingDownNat_f n)]
    at this
  simp only [truncLE'ToX, Category.assoc]
  rw [← reassoc_of% this]
  simp

/-- Degree `0` of the good truncation lands in the cycles: it is killed by the differential. -/
@[reassoc]
lemma truncLE'ToX_zero_d (j : ℤ) : K.truncLE'ToX 0 ≫ K.d (-((0 : ℕ) : ℤ)) j = 0 := by
  rw [truncLE'ToX, Category.assoc]
  exact K.truncLE'ToRestriction_f_comp_d _ _ ((boundaryLE_embeddingDownNat_iff 0).2 rfl) j

variable {K} in
/-- The inclusions `CochainComplex.truncLE'ToX` are natural. -/
@[reassoc (attr := simp)]
lemma truncLE'Map_f_truncLE'ToX {L : CochainComplex C ℤ} [∀ i, L.HasHomology i] (f : K ⟶ L)
    (n : ℕ) :
    (truncLE'Map f embeddingDownNat).f n ≫ L.truncLE'ToX n = K.truncLE'ToX n ≫ f.f (-n) := by
  have := congr_arg (fun g => g.f n) (truncLE'ToRestriction_naturality f embeddingDownNat)
  simp only [comp_f, restrictionMap_f' f embeddingDownNat (embeddingDownNat_f n)] at this
  simp [truncLE'ToX, reassoc_of% this]

end CochainComplex
