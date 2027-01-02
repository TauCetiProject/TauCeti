/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.Contraction.Interchange
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.CategoryTheory.Preadditive.FunctorCategory

/-!
# Contracted functors

Let `F` be a functor from rings to an abelian category. It is *Laurent acyclic* if

`0 → F(R) → F(R[X]) ⊞ F(R[X]) → F(R[T;T⁻¹]) → LF(R) → 0`

is exact for every ring `R`. The first map is the diagonal and the second the difference of the
charts `X ↦ T` and `X ↦ T⁻¹`. Only exactness at the middle term is a condition: the first map is
split by evaluation at zero, and `LF` is defined as a cokernel. *Contraction data* for `F` are
acyclicity and a section of `F(R[T;T⁻¹]) → LF(R)` that is natural in `R`.

Contraction data pass to retracts and to the functor `R ↦ F(R[M])` for an additive commutative
monoid `M`. Since `NF` is a retract of `R ↦ F(R[X])`, and the section makes `LF` a retract of
`R ↦ F(R[T;T⁻¹])`, they pass to `NF` and `LF`.

## Main definitions

* `CategoryTheory.Functor.IsLaurentAcyclic`: acyclicity.
* `TauCeti.ContractionData`: acyclicity with a natural section.
* `TauCeti.ContractionData.biprod`, `TauCeti.ContractionData.addMonoidAlgebraFunctorComp`,
  `TauCeti.ContractionData.nilPart`, `TauCeti.ContractionData.contraction`: contraction data for
  `F ⊞ G`, `R ↦ F(R[M])`, `NF` and `LF`.

## Main results

* `CategoryTheory.Functor.isLaurentAcyclic_iff_isPullback`,
  `CategoryTheory.Functor.isLaurentAcyclic_iff_forall_isPullback`,
  `CategoryTheory.Functor.isLaurentAcyclic_iff_forall_exists`: acyclicity as a pullback square of
  functors, as one at each ring, and in terms of elements.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Grad. Stud. Math. 145 (2013),
  Chapter III, Definition 4.1.1.
-/

public section

noncomputable section

open CategoryTheory Limits RingCat

universe u v w

variable {A : Type w} [Category.{v} A]

namespace CategoryTheory.Functor

variable [Abelian A]

/-! ### Acyclic functors -/

/-- A functor `F` on rings is **Laurent acyclic** if the sequence
`F(R) → F(R[X]) ⊞ F(R[X]) → F(R[T;T⁻¹])` is exact for every ring `R`. -/
def IsLaurentAcyclic (F : RingCat.{u} ⥤ A) : Prop :=
  (TauCeti.laurentSequence F).Exact

section IsLaurentAcyclic

variable {F G : RingCat.{u} ⥤ A}

/-- The definition of acyclicity. -/
theorem isLaurentAcyclic_iff : F.IsLaurentAcyclic ↔ (TauCeti.laurentSequence F).Exact :=
  Iff.rfl

/-- The first map of the Laurent sequence is always a monomorphism. -/
instance : Mono (TauCeti.laurentSequence F).f :=
  have : Mono F.toPolynomial := inferInstance
  have h : (TauCeti.laurentSequence F).f ≫ biprod.fst = F.toPolynomial := by simp
  mono_of_mono_fac h

/-- `F` is acyclic exactly when `F(R)` is the pullback of the two charts. -/
theorem isLaurentAcyclic_iff_isPullback : F.IsLaurentAcyclic ↔
    IsPullback F.toPolynomial F.toPolynomial F.polynomialToLaurent F.polynomialToLaurentInv :=
  ⟨fun h ↦ ⟨F.commSq_toPolynomial, ⟨F.commSq_toPolynomial.isLimitEquivIsLimitKernelFork.symm
      (isLaurentAcyclic_iff.1 h).fIsKernel⟩⟩,
    fun h ↦ isLaurentAcyclic_iff.2 h.exact_shortComplex'⟩

/-- Acyclicity can be checked at each ring. -/
theorem isLaurentAcyclic_iff_forall_isPullback : F.IsLaurentAcyclic ↔ ∀ R : RingCat.{u},
    IsPullback (F.toPolynomial.app R) (F.toPolynomial.app R) (F.polynomialToLaurent.app R)
      (F.polynomialToLaurentInv.app R) := by
  rw [isLaurentAcyclic_iff_isPullback]
  exact ⟨fun h R ↦ h.app R, .of_forall_isPullback_app⟩

/-- `F` is acyclic exactly when two maps to `F(R[X])` that agree on `F(R[T;T⁻¹])` under the two
charts are equal and constant. -/
theorem isLaurentAcyclic_iff_forall_hom : F.IsLaurentAcyclic ↔
    ∀ ⦃H : RingCat.{u} ⥤ A⦄ (a b : H ⟶ polynomialFunctor ⋙ F),
      a ≫ F.polynomialToLaurent = b ≫ F.polynomialToLaurentInv →
        ∃ c : H ⟶ F, c ≫ F.toPolynomial = a ∧ c ≫ F.toPolynomial = b := by
  rw [isLaurentAcyclic_iff_isPullback]
  refine ⟨fun h H a b hab ↦ ⟨h.lift a b hab, h.lift_fst _ _ _, h.lift_snd _ _ _⟩,
    fun h ↦ ⟨F.commSq_toPolynomial, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ (h s.fst s.snd s.condition).choose)
      (fun s ↦ (h s.fst s.snd s.condition).choose_spec.1)
      (fun s ↦ (h s.fst s.snd s.condition).choose_spec.2) fun s m hm _ ↦ ?_⟩⟩⟩
  rw [← cancel_mono F.toPolynomial, hm, (h s.fst s.snd s.condition).choose_spec.1]

/-- For functors to abelian groups, acyclicity says that two elements of `F(R[X])` with the same
image in `F(R[T;T⁻¹])` under the two charts come from one element of `F(R)`. -/
theorem isLaurentAcyclic_iff_forall_exists {F : RingCat.{u} ⥤ AddCommGrpCat.{v}} :
    F.IsLaurentAcyclic ↔ ∀ (R : RingCat.{u}) (a b : F.obj (polynomialFunctor.obj R)),
      F.polynomialToLaurent.app R a = F.polynomialToLaurentInv.app R b →
        ∃ c : F.obj R, F.toPolynomial.app R c = a ∧ F.toPolynomial.app R c = b := by
  rw [isLaurentAcyclic_iff_forall_isPullback]
  refine forall_congr' fun R ↦ ?_
  have w := congr_app F.commSq_toPolynomial.w R
  have h (x : F.obj R) : F.evalPolynomial.app R (F.toPolynomial.app R x) = x := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, toPolynomial_evalPolynomial,
      NatTrans.id_app, ConcreteCategory.id_apply]
  rw [← IsPullback.map_iff (forget AddCommGrpCat.{v}) w, Types.isPullback_iff,
    ← Functor.map_comp, ← Functor.map_comp, ← NatTrans.comp_app, ← NatTrans.comp_app, w]
  simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, and_self, true_and]
  exact and_iff_right fun x y hxy ↦ by rw [← h x, hxy, h y]

/-- A retract of an acyclic functor is acyclic. -/
theorem IsLaurentAcyclic.of_retract (hF : F.IsLaurentAcyclic) (h : Retract G F) :
    G.IsLaurentAcyclic := by
  rw [isLaurentAcyclic_iff_forall_hom] at hF ⊢
  intro H a b hab
  obtain ⟨c, hca, hcb⟩ := hF (a ≫ whiskerLeft _ h.i) (b ≫ whiskerLeft _ h.i) (by
    simpa [whiskerLeft_comp_whiskerRight] using hab =≫ whiskerLeft _ h.i)
  have hi : whiskerLeft polynomialFunctor h.i ≫ whiskerLeft _ h.r = 𝟙 _ := by
    rw [← whiskerLeft_comp, h.retract, whiskerLeft_id']
  refine ⟨c ≫ h.r, ?_, ?_⟩
  · rw [Category.assoc, ← toPolynomial_naturality, reassoc_of% hca, hi, Category.comp_id]
  · rw [Category.assoc, ← toPolynomial_naturality, reassoc_of% hcb, hi, Category.comp_id]

/-- A direct sum of two acyclic functors is acyclic. -/
theorem IsLaurentAcyclic.biprod (hF : F.IsLaurentAcyclic) (hG : G.IsLaurentAcyclic) :
    (F ⊞ G).IsLaurentAcyclic := by
  rw [isLaurentAcyclic_iff_forall_hom] at hF hG ⊢
  intro H a b hab
  obtain ⟨c, hca, hcb⟩ := hF (a ≫ whiskerLeft _ biprod.fst) (b ≫ whiskerLeft _ biprod.fst) (by
    simpa [whiskerLeft_comp_whiskerRight] using hab =≫ whiskerLeft _ biprod.fst)
  obtain ⟨d, hda, hdb⟩ := hG (a ≫ whiskerLeft _ biprod.snd) (b ≫ whiskerLeft _ biprod.snd) (by
    simpa [whiskerLeft_comp_whiskerRight] using hab =≫ whiskerLeft _ biprod.snd)
  have ext {x y : H ⟶ polynomialFunctor ⋙ (F ⊞ G)}
      (h₁ : x ≫ whiskerLeft _ biprod.fst = y ≫ whiskerLeft _ biprod.fst)
      (h₂ : x ≫ whiskerLeft _ biprod.snd = y ≫ whiskerLeft _ biprod.snd) : x = y := by
    have h : 𝟙 (polynomialFunctor ⋙ (F ⊞ G)) =
        whiskerLeft _ biprod.fst ≫ whiskerLeft _ biprod.inl +
          whiskerLeft _ biprod.snd ≫ whiskerLeft _ biprod.inr := by
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_add, biprod.total, whiskerLeft_id']
    rw [← Category.comp_id x, ← Category.comp_id y, h]
    simp only [Preadditive.comp_add, reassoc_of% h₁, reassoc_of% h₂]
  refine ⟨biprod.lift c d, ext ?_ ?_, ext ?_ ?_⟩
  · simp [hca]
  · simp [hda]
  · simp [hcb]
  · simp [hdb]

/-- If `F` is acyclic, so is `R ↦ F(R[M])`. -/
theorem IsLaurentAcyclic.addMonoidAlgebraFunctor_comp (hF : F.IsLaurentAcyclic) (M : Type)
    [AddCommMonoid M] : (addMonoidAlgebraFunctor M ⋙ F).IsLaurentAcyclic := by
  rw [isLaurentAcyclic_iff_isPullback] at hF ⊢
  have h := hF.map ((whiskeringLeft _ _ A).obj (addMonoidAlgebraFunctor M))
  simp only [whiskeringLeft_obj_obj, whiskeringLeft_obj_map] at h
  refine h.of_iso (Iso.refl _)
    (F.addMonoidAlgebraComm ℕ M).symm (F.addMonoidAlgebraComm ℕ M).symm
    (F.addMonoidAlgebraComm ℤ M).symm ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Iso.comp_inv_eq]
    exact (F.toPolynomial_addMonoidAlgebraComm_hom M).symm
  · rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Iso.comp_inv_eq]
    exact (F.toPolynomial_addMonoidAlgebraComm_hom M).symm
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (F.whiskerRight_addMonoidAlgebraMap_addMonoidAlgebraComm_hom M _).symm
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (F.whiskerRight_addMonoidAlgebraMap_addMonoidAlgebraComm_hom M _).symm

/-- If `F` is acyclic, so is `NF`. -/
theorem IsLaurentAcyclic.nilPart (hF : F.IsLaurentAcyclic) :
    ((TauCeti.nilPart A).obj F).IsLaurentAcyclic :=
  (hF.addMonoidAlgebraFunctor_comp ℕ).of_retract
    ⟨TauCeti.nilPartι F, TauCeti.nilPartπ F, TauCeti.nilPartι_nilPartπ F⟩

end IsLaurentAcyclic

end CategoryTheory.Functor

namespace TauCeti

variable [Abelian A]

/-! ### Contracted functors -/

/-- **Contraction data** for a functor `F` on rings: `F` is acyclic, and the projection
`F(R[T;T⁻¹]) → LF(R)` has a section natural in `R`. Since the Laurent variable is part of the ring
`R[T;T⁻¹]`, naturality in the name of the variable is built in. -/
@[ext]
structure ContractionData (F : RingCat.{u} ⥤ A) where
  /-- The functor is acyclic. -/
  isLaurentAcyclic : F.IsLaurentAcyclic
  /-- The natural section of `F(R[T;T⁻¹]) → LF(R)`. -/
  sec : (contraction A).obj F ⟶ laurentPolynomialFunctor ⋙ F
  /-- The map `sec` is a section of the projection. -/
  sec_contractionπ : sec ≫ contractionπ F = 𝟙 _ := by cat_disch

namespace ContractionData

attribute [reassoc (attr := simp)] sec_contractionπ

variable {F G : RingCat.{u} ⥤ A}

/-- An acyclic functor with `LF = 0` is contracted. -/
def ofIsZero (hF : F.IsLaurentAcyclic) (h : IsZero ((contraction A).obj F)) :
    ContractionData F where
  isLaurentAcyclic := hF
  sec := 0
  sec_contractionπ := h.eq_of_src _ _

@[simp]
theorem ofIsZero_sec (hF : F.IsLaurentAcyclic) (h : IsZero ((contraction A).obj F)) :
    (ofIsZero hF h).sec = 0 :=
  (rfl)

/-- A retract of a contracted functor is contracted. -/
def ofRetract (d : ContractionData F) (h : Retract G F) : ContractionData G where
  isLaurentAcyclic := d.isLaurentAcyclic.of_retract h
  sec := (contraction A).map h.i ≫ d.sec ≫ Functor.whiskerLeft _ h.r
  sec_contractionπ := by
    rw [Category.assoc, Category.assoc, ← contractionπ_naturality, d.sec_contractionπ_assoc,
      ← Functor.map_comp, h.retract, CategoryTheory.Functor.map_id]

@[simp]
theorem ofRetract_sec (d : ContractionData F) (h : Retract G F) : (d.ofRetract h).sec =
    (contraction A).map h.i ≫ d.sec ≫ Functor.whiskerLeft laurentPolynomialFunctor h.r :=
  (rfl)

/-- The direct sum of two contracted functors is contracted. -/
def biprod (d : ContractionData F) (e : ContractionData G) : ContractionData (F ⊞ G) where
  isLaurentAcyclic := d.isLaurentAcyclic.biprod e.isLaurentAcyclic
  sec := (contraction A).map biprod.fst ≫ d.sec ≫ Functor.whiskerLeft _ biprod.inl +
    (contraction A).map biprod.snd ≫ e.sec ≫ Functor.whiskerLeft _ biprod.inr
  sec_contractionπ := by
    simp only [Preadditive.add_comp, Category.assoc, ← contractionπ_naturality,
      sec_contractionπ_assoc, ← Functor.map_comp, ← Functor.map_add, biprod.total,
      CategoryTheory.Functor.map_id]

@[simp]
theorem biprod_sec (d : ContractionData F) (e : ContractionData G) : (d.biprod e).sec =
    (contraction A).map biprod.fst ≫ d.sec ≫
        Functor.whiskerLeft laurentPolynomialFunctor biprod.inl +
      (contraction A).map biprod.snd ≫ e.sec ≫
        Functor.whiskerLeft laurentPolynomialFunctor biprod.inr :=
  (rfl)

/-- If `F` is contracted, so is `R ↦ F(R[M])`. -/
def addMonoidAlgebraFunctorComp (d : ContractionData F) (M : Type) [AddCommMonoid M] :
    ContractionData (addMonoidAlgebraFunctor M ⋙ F) where
  isLaurentAcyclic := d.isLaurentAcyclic.addMonoidAlgebraFunctor_comp M
  sec := (contractionAddMonoidAlgebraIso F M).hom ≫
    Functor.whiskerLeft (addMonoidAlgebraFunctor M) d.sec ≫ (F.addMonoidAlgebraComm ℤ M).inv
  sec_contractionπ := by
    rw [Category.assoc, Category.assoc,
      ← whiskerLeft_contractionπ_contractionAddMonoidAlgebraIso_inv,
      ← Functor.whiskerLeft_comp_assoc, d.sec_contractionπ, Functor.whiskerLeft_id',
      Category.id_comp, Iso.hom_inv_id]

@[simp]
theorem addMonoidAlgebraFunctorComp_sec (d : ContractionData F) (M : Type) [AddCommMonoid M] :
    (d.addMonoidAlgebraFunctorComp M).sec = (contractionAddMonoidAlgebraIso F M).hom ≫
      Functor.whiskerLeft (addMonoidAlgebraFunctor M) d.sec ≫ (F.addMonoidAlgebraComm ℤ M).inv :=
  (rfl)

/-- If `F` is contracted, so is `NF`. -/
def nilPart (d : ContractionData F) : ContractionData ((nilPart A).obj F) :=
  (d.addMonoidAlgebraFunctorComp ℕ).ofRetract ⟨nilPartι F, nilPartπ F, nilPartι_nilPartπ F⟩

@[simp]
theorem nilPart_sec (d : ContractionData F) : d.nilPart.sec =
    (TauCeti.contraction A).map (nilPartι F) ≫ (d.addMonoidAlgebraFunctorComp ℕ).sec ≫
      Functor.whiskerLeft laurentPolynomialFunctor (nilPartπ F) :=
  ofRetract_sec _ _

/-- If `F` is contracted, so is its contraction `LF`. -/
def contraction (d : ContractionData F) : ContractionData ((contraction A).obj F) :=
  (d.addMonoidAlgebraFunctorComp ℤ).ofRetract ⟨d.sec, contractionπ F, d.sec_contractionπ⟩

@[simp]
theorem contraction_sec (d : ContractionData F) : d.contraction.sec =
    (TauCeti.contraction A).map d.sec ≫ (d.addMonoidAlgebraFunctorComp ℤ).sec ≫
      Functor.whiskerLeft laurentPolynomialFunctor (contractionπ F) :=
  ofRetract_sec _ _

end ContractionData

end TauCeti
