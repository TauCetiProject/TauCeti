/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.Algebra.Homology.ComplexShape.Signs
public import TauCeti.Algebra.Homology.Embedding.Add
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import TauCeti.Algebra.Homology.Monoidal.Summand

/-!
# Translating the grading of one factor of a tensor product of chain complexes

Let `A` be a ring, not necessarily associative, indexing chain complexes `K`, `L` with differentials
`d : Kₚ → Kₚ₋₁`, such as `ℤ` or `ZMod (2 m)`, with tensor signs `ε` on `ComplexShape.down A`, so
that the tensor product
`K ⊗ L` has `⊕_{p + q = n} Kₚ ⊗ L_q` in degree `n` and the differential
`d (x ⊗ y) = d x ⊗ y + ε p • x ⊗ d y` for `x ∈ Kₚ`. For `k : A`, the restriction of `K` along the
translation `i ↦ i + k` (`ComplexShape.embeddingDownAdd k`) is the complex `K'` with `K'ᵢ = Kᵢ₊ₖ`
and the same differential: it regrades `K` by `-k` without changing any map.

Regrading the second factor regrades the tensor product: `K ⊗ L'` and the regrading of `K ⊗ L`
by the same translation have the same summands `Kₚ ⊗ L_{q + k}` and the same differential, since
the Koszul sign `ε p` only depends on the degree of the first factor
(`ChainComplex.tensorRestrictionDownAdd₂Iso`, the identity on summands). Regrading the first
factor changes the Koszul sign from `ε (p + k)` to `ε p`, so `K' ⊗ L` is isomorphic to the
regrading of `K ⊗ L` only through the signs `ε (k q)` on the summands `Kₚ₊ₖ ⊗ L_q`
(`ChainComplex.tensorRestrictionDownAdd₁Iso`). For `A = ℤ` or `A = ZMod (2 m)` this sign is
`(-1)^(k q)` (`ComplexShape.ε_down_ℤ`, `ComplexShape.ε_down_zmod_eq_negOnePow`): shifting the
lift of the first factor's grading by `k` changes the differential by the isomorphism
`x ⊗ y ↦ (-1)^(k |y|) x ⊗ y`. The additive inverses of `A` are needed: over `ℕ`, a complex `K`
concentrated in degree `0` and a complex `L` concentrated in degree `1` have `K ⊗ L` nonzero in
degree `1`, while the restriction of `K` along `i ↦ i + 1` vanishes.

A complex graded by `ZMod 8` only up to an overall translation, such as an instanton Floer complex
with its relative grading, becomes a complex after the choice of an absolute lift of its grading.
For tensor products of such complexes, as used for disjoint unions, these isomorphisms compare the
results of two choices of lifts: changing the lift of the second factor regrades the tensor product,
and changing the lift of the first factor regrades it up to the signs `(-1)^(k q)`.

## Main definitions

* `ChainComplex.tensorRestrictionDownAdd₁Iso`: the isomorphism between the tensor product of the
  regrading of `K` along `i ↦ i + k` with `L` and the regrading of `K ⊗ L`, given by the sign
  `ε (k q)` on the summand `Kₚ₊ₖ ⊗ L_q` (`ChainComplex.ι_tensorRestrictionDownAdd₁Hom_f`).
* `ChainComplex.tensorRestrictionDownAdd₂Iso`: the isomorphism between the tensor product of `K`
  with the regrading of `L` and the regrading of `K ⊗ L`, given by the identity on the summand
  `Kₚ ⊗ L_{q + k}` (`ChainComplex.ι_tensorRestrictionDownAdd₂Hom_f`).

## Main results

* `ChainComplex.ι_tensorRestrictionDownAdd₁Iso_inv_f`,
  `ChainComplex.ι_tensorRestrictionDownAdd₂Iso_inv_f`: the inverses on summands, and
  `ChainComplex.ι_embeddingDownAdd_comp_tensorRestrictionDownAdd₁Iso_inv_f`,
  `ChainComplex.ι_embeddingDownAdd_comp_tensorRestrictionDownAdd₂Iso_inv_f`: the same, written in
  the indices of the regraded factor.
* `ChainComplex.tensorRestrictionDownAdd₁Hom_naturality`,
  `ChainComplex.tensorRestrictionDownAdd₂Hom_naturality`: both isomorphisms are natural in
  `K` and `L`.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace ChainComplex

open HomologicalComplex ComplexShape

section Index

variable {A : Type*} [NonAssocRing A] (k : A)

/-- Lowering the first index of a summand by one lowers its total degree by one. -/
private lemma sub_one_add {p q n n' : A} (h : p + q = n) (hn : n' + 1 = n) : p - 1 + q = n' := by
  rw [eq_sub_of_add_eq hn, ← h]
  abel

/-- Lowering the second index of a summand by one lowers its total degree by one. -/
private lemma add_sub_one {p q n n' : A} (h : p + q = n) (hn : n' + 1 = n) : p + (q - 1) = n' := by
  rw [eq_sub_of_add_eq hn, ← h]
  abel

/-- Translating the first index of a summand: `p + q = n` gives `(p + k) + q = n + k`. -/
private lemma embeddingDownAdd_f_add {p q n : A} (h : p + q = n) :
    (embeddingDownAdd k).f p + q = (embeddingDownAdd k).f n := by
  rw [embeddingDownAdd_f, embeddingDownAdd_f, ← h, add_right_comm]

/-- Translating the second index of a summand: `p + q = n` gives `p + (q + k) = n + k`. -/
private lemma add_embeddingDownAdd_f {p q n : A} (h : p + q = n) :
    p + (embeddingDownAdd k).f q = (embeddingDownAdd k).f n := by
  rw [embeddingDownAdd_f, embeddingDownAdd_f, ← h, add_assoc]

/-- Lowering the first index of a summand of total degree `n + k` by `k`: `p + q = n + k` gives
`(p - k) + q = n`. -/
private lemma sub_add_of_add_eq_embeddingDownAdd_f {p q n : A}
    (h : p + q = (embeddingDownAdd k).f n) : p - k + q = n := by
  rw [embeddingDownAdd_f] at h
  rw [sub_add_eq_add_sub, h, add_sub_cancel_right]

/-- Lowering the second index of a summand of total degree `n + k` by `k`: `p + q = n + k` gives
`p + (q - k) = n`. -/
private lemma add_sub_of_add_eq_embeddingDownAdd_f {p q n : A}
    (h : p + q = (embeddingDownAdd k).f n) : p + (q - k) = n := by
  rw [embeddingDownAdd_f] at h
  rw [← add_sub_assoc, h, add_sub_cancel_right]

end Index

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {A : Type*} [NonAssocRing A] [DecidableEq A] [TensorSigns (down A)] (k : A)
  (K L : ChainComplex C A)

/-- The summands of the tensor product of the regrading of `K` along `i ↦ i + k` with `L` in
degree `n` are the summands `Kₚ₊ₖ ⊗ L_q` of `K ⊗ L` in degree `n + k`, so this tensor product
exists when `K ⊗ L` does. -/
instance [K.HasTensor L] : (K.restriction (embeddingDownAdd k)).HasTensor L := fun n ↦
  hasCoproduct_of_equiv_of_iso
    (f := ((((curriedTensor C).mapBifunctorHomologicalComplex (down A) (down A)).obj K).obj
      L).toGradedObject.mapObjFun (π (down A) (down A) (down A)) ((embeddingDownAdd k).f n)) _
    { toFun x := ⟨((embeddingDownAdd k).f x.val.1, x.val.2), by
        simpa only [Set.mem_preimage, Set.mem_singleton_iff, π_eq_add] using
          embeddingDownAdd_f_add k x.property⟩
      invFun y := ⟨(y.val.1 - k, y.val.2), by
        simpa only [Set.mem_preimage, Set.mem_singleton_iff, π_eq_add] using
          sub_add_of_add_eq_embeddingDownAdd_f k (by simpa using y.property)⟩
      left_inv x := by ext <;> simp
      right_inv y := by ext <;> simp }
    (fun _ ↦ Iso.refl _)

/-- The summands of the tensor product of `K` with the regrading of `L` along `i ↦ i + k` in
degree `n` are the summands `Kₚ ⊗ L_{q + k}` of `K ⊗ L` in degree `n + k`, so this tensor product
exists when `K ⊗ L` does. -/
instance [K.HasTensor L] : K.HasTensor (L.restriction (embeddingDownAdd k)) := fun n ↦
  hasCoproduct_of_equiv_of_iso
    (f := ((((curriedTensor C).mapBifunctorHomologicalComplex (down A) (down A)).obj K).obj
      L).toGradedObject.mapObjFun (π (down A) (down A) (down A)) ((embeddingDownAdd k).f n)) _
    { toFun x := ⟨(x.val.1, (embeddingDownAdd k).f x.val.2), by
        simpa only [Set.mem_preimage, Set.mem_singleton_iff, π_eq_add] using
          add_embeddingDownAdd_f k x.property⟩
      invFun y := ⟨(y.val.1, y.val.2 - k), by
        simpa only [Set.mem_preimage, Set.mem_singleton_iff, π_eq_add] using
          add_sub_of_add_eq_embeddingDownAdd_f k (by simpa using y.property)⟩
      left_inv x := by ext <;> simp
      right_inv y := by ext <;> simp }
    (fun _ ↦ Iso.refl _)

variable [K.HasTensor L]

section First

/-- The component of `ChainComplex.tensorRestrictionDownAdd₁Iso` on the summand `Kₚ₊ₖ ⊗ L_q` of
the tensor product of the regrading of `K` with `L`: the inclusion of this summand into
`(K ⊗ L)ₙ₊ₖ`, with the sign `ε (k q)`. -/
noncomputable def tensorRestrictionDownAdd₁Summand (p q n : A) (h : p + q = n) :
    (K.restriction (embeddingDownAdd k)).X p ⊗ L.X q ⟶
      ((tensorObj K L).restriction (embeddingDownAdd k)).X n :=
  (down A).ε (k * q) •
    ιTensorObj K L ((embeddingDownAdd k).f p) q ((embeddingDownAdd k).f n)
      (embeddingDownAdd_f_add k h)

/-- `ChainComplex.tensorRestrictionDownAdd₁Summand` is the inclusion of the summand
`Kₚ₊ₖ ⊗ L_q` of `K ⊗ L`, with the sign `ε (k q)`. -/
lemma tensorRestrictionDownAdd₁Summand_def (p q n : A) (h : p + q = n) :
    tensorRestrictionDownAdd₁Summand k K L p q n h = (down A).ε (k * q) •
      ιTensorObj K L ((embeddingDownAdd k).f p) q ((embeddingDownAdd k).f n)
        (by rw [embeddingDownAdd_f, embeddingDownAdd_f, ← h, add_right_comm]) :=
  (rfl)

omit [DecidableEq A] in
/-- The signs `ε (k q)` convert the Koszul sign `ε (p + k)` of `K ⊗ L` on `Kₚ₊ₖ ⊗ L_q` into the
Koszul sign `ε p` of the tensor product of the regrading of `K` with `L`. -/
private lemma ε_mul_ε_add (p q : A) :
    (down A).ε (k * q) * (down A).ε ((embeddingDownAdd k).f p) =
      (down A).ε p * (down A).ε (k * (q - 1)) := by
  rw [embeddingDownAdd_f, show k * q = k * (q - 1) + k by rw [mul_sub, mul_one, sub_add_cancel],
    ε_add, ε_add, mul_mul_mul_comm, Int.units_mul_self, mul_one, mul_comm]

/-- The summand components of `ChainComplex.tensorRestrictionDownAdd₁Iso` intertwine the
differentials, written on the summands of `K ⊗ L`. -/
private lemma tensorRestrictionDownAdd₁Summand_comp_d (p q n n' : A) (h : p + q = n)
    (hn : n' + 1 = n) :
    ((down A).ε (k * q) • ιTensorObj K L ((embeddingDownAdd k).f p) q ((embeddingDownAdd k).f n)
        (embeddingDownAdd_f_add k h)) ≫
        (tensorObj K L).d ((embeddingDownAdd k).f n) ((embeddingDownAdd k).f n') =
      (K.d ((embeddingDownAdd k).f p) ((embeddingDownAdd k).f (p - 1)) ▷ L.X q) ≫
          ((down A).ε (k * q) • ιTensorObj K L ((embeddingDownAdd k).f (p - 1)) q
            ((embeddingDownAdd k).f n') (embeddingDownAdd_f_add k (sub_one_add h hn))) +
        (down A).ε p • ((K.X ((embeddingDownAdd k).f p) ◁ L.d q (q - 1)) ≫
          ((down A).ε (k * (q - 1)) • ιTensorObj K L ((embeddingDownAdd k).f p) (q - 1)
            ((embeddingDownAdd k).f n') (embeddingDownAdd_f_add k (add_sub_one h hn)))) := by
  have hp : (down A).Rel ((embeddingDownAdd k).f p) ((embeddingDownAdd k).f (p - 1)) := by
    simp only [down_Rel, embeddingDownAdd_f]
    abel
  rw [Linear.units_smul_comp, ιTensorObj_d_of_rel K L _ hp (down_mk q (q - 1) (sub_add_cancel q 1))
    (embeddingDownAdd_f_add k (sub_one_add h hn))]
  simp only [Linear.comp_units_smul, smul_add, smul_smul, ε_mul_ε_add]

/-- The morphism from the tensor product of the regrading of `K` along `i ↦ i + k` with `L` to
the regrading of `K ⊗ L`, given by the sign `ε (k q)` on the summand `Kₚ₊ₖ ⊗ L_q`. It is the
`hom` of `ChainComplex.tensorRestrictionDownAdd₁Iso`. -/
noncomputable def tensorRestrictionDownAdd₁Hom :
    tensorObj (K.restriction (embeddingDownAdd k)) L ⟶
      (tensorObj K L).restriction (embeddingDownAdd k) where
  f n := mapBifunctorDesc (fun p q h ↦ tensorRestrictionDownAdd₁Summand k K L p q n h)
  comm' n n' hn := by
    replace hn : n' + 1 = n := hn
    apply mapBifunctor.hom_ext
    intro p q h
    rw [π_eq_add] at h
    rw [ι_mapBifunctorDesc_assoc, ιTensorObj_d_of_rel_assoc _ _ h
      (down_mk p (p - 1) (sub_add_cancel p 1)) (down_mk q (q - 1) (sub_add_cancel q 1))
      (sub_one_add h hn)]
    simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, ι_mapBifunctorDesc]
    -- The terms and differentials of the regraded complexes are those of `K` and `K ⊗ L` by
    -- definition of `HomologicalComplex.restriction`.
    exact tensorRestrictionDownAdd₁Summand_comp_d k K L p q n n' h hn

private lemma tensorRestrictionDownAdd₁Hom_f (n : A) :
    (tensorRestrictionDownAdd₁Hom k K L).f n =
      mapBifunctorDesc (fun p q h ↦ tensorRestrictionDownAdd₁Summand k K L p q n h) :=
  rfl

/-- On the summand `Kₚ₊ₖ ⊗ L_q`, the morphism `ChainComplex.tensorRestrictionDownAdd₁Hom` is
`ChainComplex.tensorRestrictionDownAdd₁Summand`. -/
@[reassoc (attr := simp)]
lemma ι_tensorRestrictionDownAdd₁Hom_f (p q n : A) (h : p + q = n) :
    ιTensorObj (K.restriction (embeddingDownAdd k)) L p q n h ≫
        (tensorRestrictionDownAdd₁Hom k K L).f n =
      tensorRestrictionDownAdd₁Summand k K L p q n h := by
  rw [tensorRestrictionDownAdd₁Hom_f]
  exact ι_mapBifunctorDesc _ _ _ _

/-- The component of the inverse of `ChainComplex.tensorRestrictionDownAdd₁Iso` on the summand
`Kₚ ⊗ L_q` of `K ⊗ L` in degree `n + k`: the identification of `Kₚ` with the term of the
regrading of `K` in degree `p - k`, followed by the inclusion of the summand of degree
`(p - k, q)`, with the sign `ε (k q)`. -/
noncomputable def tensorRestrictionDownAdd₁InvSummand (p q n : A)
    (h : p + q = (embeddingDownAdd k).f n) :
    K.X p ⊗ L.X q ⟶ (tensorObj (K.restriction (embeddingDownAdd k)) L).X n :=
  (down A).ε (k * q) •
    (((K.restrictionXIso (embeddingDownAdd k) (by rw [embeddingDownAdd_f, sub_add_cancel])).inv ▷
        L.X q) ≫
      ιTensorObj (K.restriction (embeddingDownAdd k)) L (p - k) q n
        (sub_add_of_add_eq_embeddingDownAdd_f k h))

/-- `ChainComplex.tensorRestrictionDownAdd₁InvSummand` is the identification of `Kₚ` with the term
of the regrading of `K` in degree `p - k`, followed by the inclusion of the summand, with the sign
`ε (k q)`. -/
lemma tensorRestrictionDownAdd₁InvSummand_def (p q n : A)
    (h : p + q = (embeddingDownAdd k).f n) :
    tensorRestrictionDownAdd₁InvSummand k K L p q n h = (down A).ε (k * q) •
      (((K.restrictionXIso (embeddingDownAdd k) (by rw [embeddingDownAdd_f, sub_add_cancel])).inv ▷
          L.X q) ≫
        ιTensorObj (K.restriction (embeddingDownAdd k)) L (p - k) q n (by
          rw [embeddingDownAdd_f] at h
          rw [sub_add_eq_add_sub, h, add_sub_cancel_right])) :=
  (rfl)

/-- In degree `n`, the inverse of `ChainComplex.tensorRestrictionDownAdd₁Hom`. -/
private noncomputable def tensorRestrictionDownAdd₁InvF (n : A) :
    (tensorObj K L).X ((embeddingDownAdd k).f n) ⟶
      (tensorObj (K.restriction (embeddingDownAdd k)) L).X n :=
  mapBifunctorDesc (fun p q h ↦ tensorRestrictionDownAdd₁InvSummand k K L p q n h)

@[reassoc]
private lemma ι_tensorRestrictionDownAdd₁InvF (p q n : A) (h : p + q = (embeddingDownAdd k).f n) :
    ιTensorObj K L p q ((embeddingDownAdd k).f n) h ≫ tensorRestrictionDownAdd₁InvF k K L n =
      tensorRestrictionDownAdd₁InvSummand k K L p q n h :=
  ι_mapBifunctorDesc _ _ _ _

/-- Identifying a term of `K` with a term of its regrading does not change the inclusion of the
summand of `K ⊗ L`. -/
@[reassoc]
private lemma restrictionXIso_inv_whiskerRight_ιTensorObj {i : A} {p : A}
    (hi : (embeddingDownAdd k).f i = p) (q j : A) (h : (embeddingDownAdd k).f i + q = j)
    (h' : p + q = j) :
    ((K.restrictionXIso (embeddingDownAdd k) hi).inv ▷ L.X q) ≫
        ιTensorObj K L ((embeddingDownAdd k).f i) q j h =
      ιTensorObj K L p q j h' := by
  subst hi
  simp [restrictionXIso]

/-- Identifying two terms of the regrading of `K` does not change the inclusion of the summand of
the tensor product of the regrading with `L`. -/
@[reassoc]
private lemma restrictionXIso_inv_whiskerRight_ιTensorObj_restriction {i a : A}
    (hi : (embeddingDownAdd k).f i = (embeddingDownAdd k).f a) (q n : A) (h : i + q = n)
    (h' : a + q = n) :
    ((K.restrictionXIso (embeddingDownAdd k) hi).inv ▷ L.X q) ≫
        ιTensorObj (K.restriction (embeddingDownAdd k)) L i q n h =
      ιTensorObj (K.restriction (embeddingDownAdd k)) L a q n h' := by
  obtain rfl := (embeddingDownAdd k).injective_f hi
  simp [restrictionXIso]

/-- The tensor product of the regrading of `K` along `i ↦ i + k` with `L` is isomorphic to the
regrading of `K ⊗ L`. On the summand `Kₚ₊ₖ ⊗ L_q` the isomorphism is the identity twisted by the
sign `ε (k q)` (`ChainComplex.ι_tensorRestrictionDownAdd₁Hom_f`), which is `(-1)^(k q)` for
complexes indexed by `ℤ` or `ZMod (2 m)`. -/
noncomputable def tensorRestrictionDownAdd₁Iso :
    tensorObj (K.restriction (embeddingDownAdd k)) L ≅
      (tensorObj K L).restriction (embeddingDownAdd k) :=
  Hom.isoOfComponents
    (fun n ↦
      { hom := (tensorRestrictionDownAdd₁Hom k K L).f n
        inv := tensorRestrictionDownAdd₁InvF k K L n
        hom_inv_id := mapBifunctor.hom_ext fun p q h ↦ by
          simp only [ι_tensorRestrictionDownAdd₁Hom_f_assoc, tensorRestrictionDownAdd₁Summand_def,
            ι_tensorRestrictionDownAdd₁InvF, tensorRestrictionDownAdd₁InvSummand_def,
            Linear.units_smul_comp, smul_smul, Int.units_mul_self, one_smul, Category.comp_id]
          exact restrictionXIso_inv_whiskerRight_ιTensorObj_restriction k K L _ q n _ _
        inv_hom_id := mapBifunctor.hom_ext fun p q h ↦ by
          simp only [ι_tensorRestrictionDownAdd₁InvF_assoc, tensorRestrictionDownAdd₁InvSummand_def,
            Category.assoc, ι_tensorRestrictionDownAdd₁Hom_f, tensorRestrictionDownAdd₁Summand_def,
            Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self,
            one_smul]
          exact (restrictionXIso_inv_whiskerRight_ιTensorObj k K L _ q _ _ _).trans
            (Category.comp_id _).symm })
    (fun i j _ ↦ (tensorRestrictionDownAdd₁Hom k K L).comm i j)

/-- The isomorphism `ChainComplex.tensorRestrictionDownAdd₁Iso` is the morphism
`ChainComplex.tensorRestrictionDownAdd₁Hom`. -/
@[simp]
lemma tensorRestrictionDownAdd₁Iso_hom :
    (tensorRestrictionDownAdd₁Iso k K L).hom = tensorRestrictionDownAdd₁Hom k K L :=
  (rfl)

/-- On the summand `Kₚ ⊗ L_q` of `K ⊗ L` in degree `n + k`, the inverse of
`ChainComplex.tensorRestrictionDownAdd₁Iso` is `ChainComplex.tensorRestrictionDownAdd₁InvSummand`.
-/
@[reassoc (attr := simp)]
lemma ι_tensorRestrictionDownAdd₁Iso_inv_f (p q n : A) (h : p + q = (embeddingDownAdd k).f n) :
    ιTensorObj K L p q ((embeddingDownAdd k).f n) h ≫
        (tensorRestrictionDownAdd₁Iso k K L).inv.f n =
      tensorRestrictionDownAdd₁InvSummand k K L p q n h :=
  ι_tensorRestrictionDownAdd₁InvF k K L p q n h

/-- On the summand `Kₚ₊ₖ ⊗ L_q` of `K ⊗ L` in degree `n + k`, the inverse of
`ChainComplex.tensorRestrictionDownAdd₁Iso` is the inclusion of the summand `Kₚ₊ₖ ⊗ L_q` of the
tensor product of the regrading of `K` with `L`, with the sign `ε (k q)`. -/
@[reassoc]
lemma ι_embeddingDownAdd_comp_tensorRestrictionDownAdd₁Iso_inv_f (p q n : A) (h : p + q = n)
    (h' : (embeddingDownAdd k).f p + q = (embeddingDownAdd k).f n) :
    ιTensorObj K L ((embeddingDownAdd k).f p) q ((embeddingDownAdd k).f n) h' ≫
        (tensorRestrictionDownAdd₁Iso k K L).inv.f n =
      (down A).ε (k * q) • ιTensorObj (K.restriction (embeddingDownAdd k)) L p q n h := by
  rw [ι_tensorRestrictionDownAdd₁Iso_inv_f, tensorRestrictionDownAdd₁InvSummand_def,
    restrictionXIso_inv_whiskerRight_ιTensorObj_restriction]

variable {k K L} in
/-- The morphism `ChainComplex.tensorRestrictionDownAdd₁Hom` is natural in both complexes. -/
@[reassoc]
lemma tensorRestrictionDownAdd₁Hom_naturality {K₂ L₂ : ChainComplex C A} [K₂.HasTensor L₂]
    (φ : K ⟶ K₂) (ψ : L ⟶ L₂) :
    tensorHom (restrictionMap φ (embeddingDownAdd k)) ψ ≫ tensorRestrictionDownAdd₁Hom k K₂ L₂ =
      tensorRestrictionDownAdd₁Hom k K L ≫
        restrictionMap (tensorHom φ ψ) (embeddingDownAdd k) := by
  ext n p q h
  rw [comp_f, comp_f, ι_tensorHom_assoc, ι_tensorRestrictionDownAdd₁Hom_f,
    ι_tensorRestrictionDownAdd₁Hom_f_assoc, restrictionMap_f, restrictionMap_f,
    tensorRestrictionDownAdd₁Summand_def, tensorRestrictionDownAdd₁Summand_def,
    Linear.comp_units_smul, Linear.units_smul_comp]
  -- The terms of the regraded complexes and morphisms are those of `K`, `K ⊗ L`, `φ` and
  -- `tensorHom φ ψ` by definition of `HomologicalComplex.restriction`.
  exact congrArg _ (ι_tensorHom φ ψ _ _ _ _).symm

end First

section Second

/-- The component of `ChainComplex.tensorRestrictionDownAdd₂Iso` on the summand `Kₚ ⊗ L_{q + k}`
of the tensor product of `K` with the regrading of `L`: the inclusion of this summand into
`(K ⊗ L)ₙ₊ₖ`. -/
noncomputable def tensorRestrictionDownAdd₂Summand (p q n : A) (h : p + q = n) :
    K.X p ⊗ (L.restriction (embeddingDownAdd k)).X q ⟶
      ((tensorObj K L).restriction (embeddingDownAdd k)).X n :=
  ιTensorObj K L p ((embeddingDownAdd k).f q) ((embeddingDownAdd k).f n)
    (add_embeddingDownAdd_f k h)

/-- `ChainComplex.tensorRestrictionDownAdd₂Summand` is the inclusion of the summand
`Kₚ ⊗ L_{q + k}` of `K ⊗ L`. -/
lemma tensorRestrictionDownAdd₂Summand_def (p q n : A) (h : p + q = n) :
    tensorRestrictionDownAdd₂Summand k K L p q n h =
      ιTensorObj K L p ((embeddingDownAdd k).f q) ((embeddingDownAdd k).f n)
        (by rw [embeddingDownAdd_f, embeddingDownAdd_f, ← h, add_assoc]) :=
  (rfl)

/-- The summand components of `ChainComplex.tensorRestrictionDownAdd₂Iso` intertwine the
differentials, written on the summands of `K ⊗ L`: both have the Koszul sign `ε p`. -/
private lemma tensorRestrictionDownAdd₂Summand_comp_d (p q n n' : A) (h : p + q = n)
    (hn : n' + 1 = n) :
    ιTensorObj K L p ((embeddingDownAdd k).f q) ((embeddingDownAdd k).f n)
        (add_embeddingDownAdd_f k h) ≫
        (tensorObj K L).d ((embeddingDownAdd k).f n) ((embeddingDownAdd k).f n') =
      (K.d p (p - 1) ▷ L.X ((embeddingDownAdd k).f q)) ≫
          ιTensorObj K L (p - 1) ((embeddingDownAdd k).f q) ((embeddingDownAdd k).f n')
            (add_embeddingDownAdd_f k (sub_one_add h hn)) +
        (down A).ε p • ((K.X p ◁ L.d ((embeddingDownAdd k).f q) ((embeddingDownAdd k).f (q - 1))) ≫
          ιTensorObj K L p ((embeddingDownAdd k).f (q - 1)) ((embeddingDownAdd k).f n')
            (add_embeddingDownAdd_f k (add_sub_one h hn))) := by
  have hq : (down A).Rel ((embeddingDownAdd k).f q) ((embeddingDownAdd k).f (q - 1)) := by
    simp only [down_Rel, embeddingDownAdd_f]
    abel
  exact ιTensorObj_d_of_rel K L _ (down_mk p (p - 1) (sub_add_cancel p 1)) hq
    (add_embeddingDownAdd_f k (sub_one_add h hn))

/-- The morphism from the tensor product of `K` with the regrading of `L` along `i ↦ i + k` to
the regrading of `K ⊗ L`, given by the identity on the summand `Kₚ ⊗ L_{q + k}`. It is the `hom`
of `ChainComplex.tensorRestrictionDownAdd₂Iso`. -/
noncomputable def tensorRestrictionDownAdd₂Hom :
    tensorObj K (L.restriction (embeddingDownAdd k)) ⟶
      (tensorObj K L).restriction (embeddingDownAdd k) where
  f n := mapBifunctorDesc (fun p q h ↦ tensorRestrictionDownAdd₂Summand k K L p q n h)
  comm' n n' hn := by
    replace hn : n' + 1 = n := hn
    apply mapBifunctor.hom_ext
    intro p q h
    rw [π_eq_add] at h
    rw [ι_mapBifunctorDesc_assoc, ιTensorObj_d_of_rel_assoc _ _ h
      (down_mk p (p - 1) (sub_add_cancel p 1)) (down_mk q (q - 1) (sub_add_cancel q 1))
      (sub_one_add h hn)]
    simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, ι_mapBifunctorDesc]
    -- The terms and differentials of the regraded complexes are those of `L` and `K ⊗ L` by
    -- definition of `HomologicalComplex.restriction`.
    exact tensorRestrictionDownAdd₂Summand_comp_d k K L p q n n' h hn

private lemma tensorRestrictionDownAdd₂Hom_f (n : A) :
    (tensorRestrictionDownAdd₂Hom k K L).f n =
      mapBifunctorDesc (fun p q h ↦ tensorRestrictionDownAdd₂Summand k K L p q n h) :=
  rfl

/-- On the summand `Kₚ ⊗ L_{q + k}`, the morphism `ChainComplex.tensorRestrictionDownAdd₂Hom` is
`ChainComplex.tensorRestrictionDownAdd₂Summand`. -/
@[reassoc (attr := simp)]
lemma ι_tensorRestrictionDownAdd₂Hom_f (p q n : A) (h : p + q = n) :
    ιTensorObj K (L.restriction (embeddingDownAdd k)) p q n h ≫
        (tensorRestrictionDownAdd₂Hom k K L).f n =
      tensorRestrictionDownAdd₂Summand k K L p q n h := by
  rw [tensorRestrictionDownAdd₂Hom_f]
  exact ι_mapBifunctorDesc _ _ _ _

/-- The component of the inverse of `ChainComplex.tensorRestrictionDownAdd₂Iso` on the summand
`Kₚ ⊗ L_q` of `K ⊗ L` in degree `n + k`: the identification of `L_q` with the term of the
regrading of `L` in degree `q - k`, followed by the inclusion of the summand of degree
`(p, q - k)`. -/
noncomputable def tensorRestrictionDownAdd₂InvSummand (p q n : A)
    (h : p + q = (embeddingDownAdd k).f n) :
    K.X p ⊗ L.X q ⟶ (tensorObj K (L.restriction (embeddingDownAdd k))).X n :=
  (K.X p ◁ (L.restrictionXIso (embeddingDownAdd k)
      (by rw [embeddingDownAdd_f, sub_add_cancel])).inv) ≫
    ιTensorObj K (L.restriction (embeddingDownAdd k)) p (q - k) n
      (add_sub_of_add_eq_embeddingDownAdd_f k h)

/-- `ChainComplex.tensorRestrictionDownAdd₂InvSummand` is the identification of `L_q` with the term
of the regrading of `L` in degree `q - k`, followed by the inclusion of the summand. -/
lemma tensorRestrictionDownAdd₂InvSummand_def (p q n : A)
    (h : p + q = (embeddingDownAdd k).f n) :
    tensorRestrictionDownAdd₂InvSummand k K L p q n h =
      (K.X p ◁ (L.restrictionXIso (embeddingDownAdd k)
          (by rw [embeddingDownAdd_f, sub_add_cancel])).inv) ≫
        ιTensorObj K (L.restriction (embeddingDownAdd k)) p (q - k) n (by
          rw [embeddingDownAdd_f] at h
          rw [← add_sub_assoc, h, add_sub_cancel_right]) :=
  (rfl)

/-- In degree `n`, the inverse of `ChainComplex.tensorRestrictionDownAdd₂Hom`. -/
private noncomputable def tensorRestrictionDownAdd₂InvF (n : A) :
    (tensorObj K L).X ((embeddingDownAdd k).f n) ⟶
      (tensorObj K (L.restriction (embeddingDownAdd k))).X n :=
  mapBifunctorDesc (fun p q h ↦ tensorRestrictionDownAdd₂InvSummand k K L p q n h)

@[reassoc]
private lemma ι_tensorRestrictionDownAdd₂InvF (p q n : A) (h : p + q = (embeddingDownAdd k).f n) :
    ιTensorObj K L p q ((embeddingDownAdd k).f n) h ≫ tensorRestrictionDownAdd₂InvF k K L n =
      tensorRestrictionDownAdd₂InvSummand k K L p q n h :=
  ι_mapBifunctorDesc _ _ _ _

/-- Identifying a term of `L` with a term of its regrading does not change the inclusion of the
summand of `K ⊗ L`. -/
@[reassoc]
private lemma whiskerLeft_restrictionXIso_inv_ιTensorObj {i : A} {q : A}
    (hi : (embeddingDownAdd k).f i = q) (p j : A) (h : p + (embeddingDownAdd k).f i = j)
    (h' : p + q = j) :
    (K.X p ◁ (L.restrictionXIso (embeddingDownAdd k) hi).inv) ≫
        ιTensorObj K L p ((embeddingDownAdd k).f i) j h =
      ιTensorObj K L p q j h' := by
  subst hi
  simp [restrictionXIso]

/-- Identifying two terms of the regrading of `L` does not change the inclusion of the summand of
the tensor product of `K` with the regrading. -/
@[reassoc]
private lemma whiskerLeft_restrictionXIso_inv_ιTensorObj_restriction {i b : A}
    (hi : (embeddingDownAdd k).f i = (embeddingDownAdd k).f b) (p n : A) (h : p + i = n)
    (h' : p + b = n) :
    (K.X p ◁ (L.restrictionXIso (embeddingDownAdd k) hi).inv) ≫
        ιTensorObj K (L.restriction (embeddingDownAdd k)) p i n h =
      ιTensorObj K (L.restriction (embeddingDownAdd k)) p b n h' := by
  obtain rfl := (embeddingDownAdd k).injective_f hi
  simp [restrictionXIso]

/-- The tensor product of `K` with the regrading of `L` along `i ↦ i + k` is isomorphic to the
regrading of `K ⊗ L`. On the summand `Kₚ ⊗ L_{q + k}` the isomorphism is the identity
(`ChainComplex.ι_tensorRestrictionDownAdd₂Hom_f`), with no sign, since the Koszul sign of
`K ⊗ L` only depends on the degree of `K`. -/
noncomputable def tensorRestrictionDownAdd₂Iso :
    tensorObj K (L.restriction (embeddingDownAdd k)) ≅
      (tensorObj K L).restriction (embeddingDownAdd k) :=
  Hom.isoOfComponents
    (fun n ↦
      { hom := (tensorRestrictionDownAdd₂Hom k K L).f n
        inv := tensorRestrictionDownAdd₂InvF k K L n
        hom_inv_id := mapBifunctor.hom_ext fun p q h ↦ by
          simp only [ι_tensorRestrictionDownAdd₂Hom_f_assoc, tensorRestrictionDownAdd₂Summand_def,
            ι_tensorRestrictionDownAdd₂InvF, tensorRestrictionDownAdd₂InvSummand_def,
            Category.comp_id]
          exact whiskerLeft_restrictionXIso_inv_ιTensorObj_restriction k K L _ p n _ _
        inv_hom_id := mapBifunctor.hom_ext fun p q h ↦ by
          simp only [ι_tensorRestrictionDownAdd₂InvF_assoc, tensorRestrictionDownAdd₂InvSummand_def,
            Category.assoc, ι_tensorRestrictionDownAdd₂Hom_f, tensorRestrictionDownAdd₂Summand_def]
          exact (whiskerLeft_restrictionXIso_inv_ιTensorObj k K L _ p _ _ _).trans
            (Category.comp_id _).symm })
    (fun i j _ ↦ (tensorRestrictionDownAdd₂Hom k K L).comm i j)

/-- The isomorphism `ChainComplex.tensorRestrictionDownAdd₂Iso` is the morphism
`ChainComplex.tensorRestrictionDownAdd₂Hom`. -/
@[simp]
lemma tensorRestrictionDownAdd₂Iso_hom :
    (tensorRestrictionDownAdd₂Iso k K L).hom = tensorRestrictionDownAdd₂Hom k K L :=
  (rfl)

/-- On the summand `Kₚ ⊗ L_q` of `K ⊗ L` in degree `n + k`, the inverse of
`ChainComplex.tensorRestrictionDownAdd₂Iso` is `ChainComplex.tensorRestrictionDownAdd₂InvSummand`.
-/
@[reassoc (attr := simp)]
lemma ι_tensorRestrictionDownAdd₂Iso_inv_f (p q n : A) (h : p + q = (embeddingDownAdd k).f n) :
    ιTensorObj K L p q ((embeddingDownAdd k).f n) h ≫
        (tensorRestrictionDownAdd₂Iso k K L).inv.f n =
      tensorRestrictionDownAdd₂InvSummand k K L p q n h :=
  ι_tensorRestrictionDownAdd₂InvF k K L p q n h

/-- On the summand `Kₚ ⊗ L_{q + k}` of `K ⊗ L` in degree `n + k`, the inverse of
`ChainComplex.tensorRestrictionDownAdd₂Iso` is the inclusion of the summand `Kₚ ⊗ L_{q + k}` of
the tensor product of `K` with the regrading of `L`. -/
@[reassoc]
lemma ι_embeddingDownAdd_comp_tensorRestrictionDownAdd₂Iso_inv_f (p q n : A) (h : p + q = n)
    (h' : p + (embeddingDownAdd k).f q = (embeddingDownAdd k).f n) :
    ιTensorObj K L p ((embeddingDownAdd k).f q) ((embeddingDownAdd k).f n) h' ≫
        (tensorRestrictionDownAdd₂Iso k K L).inv.f n =
      ιTensorObj K (L.restriction (embeddingDownAdd k)) p q n h := by
  rw [ι_tensorRestrictionDownAdd₂Iso_inv_f, tensorRestrictionDownAdd₂InvSummand_def]
  exact whiskerLeft_restrictionXIso_inv_ιTensorObj_restriction k K L _ p n _ h

variable {k K L} in
/-- The morphism `ChainComplex.tensorRestrictionDownAdd₂Hom` is natural in both complexes. -/
@[reassoc]
lemma tensorRestrictionDownAdd₂Hom_naturality {K₂ L₂ : ChainComplex C A} [K₂.HasTensor L₂]
    (φ : K ⟶ K₂) (ψ : L ⟶ L₂) :
    tensorHom φ (restrictionMap ψ (embeddingDownAdd k)) ≫ tensorRestrictionDownAdd₂Hom k K₂ L₂ =
      tensorRestrictionDownAdd₂Hom k K L ≫
        restrictionMap (tensorHom φ ψ) (embeddingDownAdd k) := by
  ext n p q h
  rw [comp_f, comp_f, ι_tensorHom_assoc, ι_tensorRestrictionDownAdd₂Hom_f,
    ι_tensorRestrictionDownAdd₂Hom_f_assoc, restrictionMap_f, restrictionMap_f,
    tensorRestrictionDownAdd₂Summand_def, tensorRestrictionDownAdd₂Summand_def]
  -- The terms of the regraded complexes and morphisms are those of `L`, `K ⊗ L`, `ψ` and
  -- `tensorHom φ ψ` by definition of `HomologicalComplex.restriction`.
  exact (ι_tensorHom φ ψ _ _ _ _).symm

end Second

end ChainComplex
