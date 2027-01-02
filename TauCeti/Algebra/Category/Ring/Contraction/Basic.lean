/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import TauCeti.Algebra.Category.Ring.AddMonoidAlgebra
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
import TauCeti.CategoryTheory.Preadditive.FunctorCategory

/-!
# Bass's functors `NF` and `LF`

Let `F` be a functor from rings, not necessarily commutative, to an abelian category. Bass attaches
to it two functors on rings. The first is

`NF(R) = coker(F(R) → F(R[X]))`,

which evaluation at zero identifies with the kernel of `F(R[X]) → F(R)`. The second is the
*contraction*

`LF(R) = coker(F(R[X]) ⊞ F(R[X]) → F(R[T;T⁻¹]))`,

the cokernel of the difference of the two charts `X ↦ T` and `X ↦ T⁻¹`. For the functor `K₀`, the
iterated contractions are Bass's negative K-groups, and `NF` measures the failure of polynomial
homotopy invariance. Both constructions are functorial in `F`, and are defined here as endofunctors
of the category of functors on rings; exactness and universal properties hold in that category and
hence at each ring.

## Main definitions

* `CategoryTheory.Functor.toPolynomial`, `CategoryTheory.Functor.polynomialConstantCoeff`,
  `CategoryTheory.Functor.polynomialToLaurent`, `CategoryTheory.Functor.polynomialToLaurentInv`: the
  maps `F(R) → F(R[X])`, `F(R[X]) → F(R)` and `F(R[X]) ⇉ F(R[T;T⁻¹])`.
* `TauCeti.nilPart`: the functor `F ↦ NF`, with its projection `CategoryTheory.Functor.nilPartπ` and
  inclusion `CategoryTheory.Functor.nilPartι`, and the universal property
  `CategoryTheory.Functor.nilPartDesc`.
* `CategoryTheory.Functor.laurentSequence`: the sequence `F(R) → F(R[X]) ⊞ F(R[X]) → F(R[T;T⁻¹])`.
* `TauCeti.contraction`: the functor `F ↦ LF`, with its projection
  `CategoryTheory.Functor.contractionπ` and the universal property
  `CategoryTheory.Functor.contractionDesc`.

## Main results

* `CategoryTheory.Functor.nilPartSplitting`, `CategoryTheory.Functor.nilPartKernelSplitting`:
  `F(R[X])` is the direct sum of `F(R)` and `NF(R)`, and `NF(R)` is the kernel of evaluation at
  zero.
* `CategoryTheory.Functor.exact_contractionπ_app`: exactness of
  `F(R[X]) ⊞ F(R[X]) → F(R[T;T⁻¹]) → LF(R)` at each ring `R`.
* `CategoryTheory.Functor.isZero_nilPart_obj_iff`,
  `CategoryTheory.Functor.isZero_contraction_obj_iff`: vanishing of `NF(R)` and `LF(R)` at a
  ring `R`.
* `CategoryTheory.Functor.nilPartπ_app_eq_zero_iff`,
  `CategoryTheory.Functor.contractionπ_app_eq_zero_iff`: for functors to abelian groups, the
  elements that vanish in `NF(R)` and in `LF(R)`.
* `CategoryTheory.Functor.polynomialConstantCoeff_app_eq_zero_iff`: for functors to abelian groups,
  `NF(R)` is the subgroup of the elements of `F(R[X])` that vanish under evaluation at zero.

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

/-! ### The maps of a functor induced by the charts -/

section Maps

variable (F : RingCat.{u} ⥤ A) {G : RingCat.{u} ⥤ A} (α : F ⟶ G)

/-- The map `F(R) → F(R[X])` induced by the inclusion of the constants. -/
def toPolynomial : F ⟶ polynomialFunctor ⋙ F where
  app R := F.map ((addMonoidAlgebraC ℕ).app R)
  naturality _ _ f := (whiskerRight (addMonoidAlgebraC ℕ) F).naturality f

theorem toPolynomial_app (R : RingCat.{u}) :
    F.toPolynomial.app R = F.map ((addMonoidAlgebraC ℕ).app R) :=
  (rfl)

/-- The map `F(R[X]) → F(R)` induced by evaluation at zero. -/
def polynomialConstantCoeff : polynomialFunctor ⋙ F ⟶ F where
  app R := F.map (RingCat.polynomialConstantCoeff.app R)
  naturality _ _ f := (whiskerRight RingCat.polynomialConstantCoeff F).naturality f

theorem polynomialConstantCoeff_app (R : RingCat.{u}) :
    F.polynomialConstantCoeff.app R = F.map (RingCat.polynomialConstantCoeff.app R) :=
  (rfl)

/-- The map `F(R[X]) → F(R[T;T⁻¹])` induced by the chart `X ↦ T`. -/
abbrev polynomialToLaurent : polynomialFunctor ⋙ F ⟶ laurentPolynomialFunctor ⋙ F :=
  whiskerRight RingCat.polynomialToLaurent F

/-- The map `F(R[X]) → F(R[T;T⁻¹])` induced by the chart `X ↦ T⁻¹`. -/
abbrev polynomialToLaurentInv : polynomialFunctor ⋙ F ⟶ laurentPolynomialFunctor ⋙ F :=
  whiskerRight RingCat.polynomialToLaurentInv F

@[reassoc (attr := simp)]
theorem toPolynomial_polynomialConstantCoeff :
    F.toPolynomial ≫ F.polynomialConstantCoeff = 𝟙 F := by
  ext R
  simp [toPolynomial_app, polynomialConstantCoeff_app, ← F.map_comp]

/-- At each ring, evaluation at zero is a retraction of `F(R) → F(R[X])`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem toPolynomial_app_polynomialConstantCoeff_app (R : RingCat.{u}) :
    dsimp% F.toPolynomial.app R ≫ F.polynomialConstantCoeff.app R = 𝟙 _ :=
  congr_app F.toPolynomial_polynomialConstantCoeff R

/-- The map `F(R) → F(R[X])` is a split monomorphism: evaluation at zero is a retraction. -/
instance : IsSplitMono F.toPolynomial :=
  .mk' ⟨F.polynomialConstantCoeff, F.toPolynomial_polynomialConstantCoeff⟩

/-- The two charts agree on the constants. -/
theorem commSq_toPolynomial : CommSq F.toPolynomial F.toPolynomial F.polynomialToLaurent
    F.polynomialToLaurentInv where
  w := by
    ext R
    simp [toPolynomial_app, ← F.map_comp]

/-- At each ring, the two charts agree on the constants. -/
theorem commSq_toPolynomial_app (R : RingCat.{u}) : CommSq (F.toPolynomial.app R)
    (F.toPolynomial.app R) (F.polynomialToLaurent.app R) (F.polynomialToLaurentInv.app R) :=
  ⟨congr_app F.commSq_toPolynomial.w R⟩

variable {F}

/-- The map `F(R) → F(R[X])` is natural in `F`. At one ring, this is the naturality of `α`, by
`toPolynomial_app`. -/
@[reassoc (attr := simp)]
theorem toPolynomial_naturality :
    F.toPolynomial ≫ whiskerLeft polynomialFunctor α = α ≫ G.toPolynomial := by
  ext R
  simp [toPolynomial_app]

/-- Evaluation at zero `F(R[X]) → F(R)` is natural in `F`. At one ring, this is the naturality of
`α`, by `polynomialConstantCoeff_app`. -/
@[reassoc (attr := simp)]
theorem polynomialConstantCoeff_naturality :
    whiskerLeft polynomialFunctor α ≫ G.polynomialConstantCoeff =
      F.polynomialConstantCoeff ≫ α := by
  ext R
  simp [polynomialConstantCoeff_app]

end Maps

end CategoryTheory.Functor

variable [Abelian A]

/-! ### The functor `NF` -/

namespace TauCeti

open CategoryTheory.Functor

variable (A) in
/-- **The functor `F ↦ NF`**, where `NF(R)` is the cokernel of the map `F(R) → F(R[X])` induced by
the inclusion of the constants. -/
def nilPart : (RingCat.{u} ⥤ A) ⥤ RingCat.{u} ⥤ A where
  obj F := cokernel F.toPolynomial
  map α := cokernel.map _ _ α (whiskerLeft _ α) (toPolynomial_naturality α).symm
  map_id F := by simp
  map_comp {F _ _} α β := by simp [← cancel_epi (cokernel.π F.toPolynomial)]

end TauCeti

namespace CategoryTheory.Functor

open TauCeti

section NilPart

variable (F : RingCat.{u} ⥤ A) {G : RingCat.{u} ⥤ A} (α : F ⟶ G)

/-- The projection `F(R[X]) → NF(R)`. -/
def nilPartπ : polynomialFunctor ⋙ F ⟶ (nilPart A).obj F :=
  cokernel.π F.toPolynomial

instance : Epi (nilPartπ F) :=
  inferInstanceAs (Epi (cokernel.π F.toPolynomial))

@[reassoc (attr := simp)]
theorem toPolynomial_nilPartπ : F.toPolynomial ≫ nilPartπ F = 0 :=
  cokernel.condition _

variable {F} in
@[reassoc (attr := simp)]
theorem nilPartπ_naturality :
    nilPartπ F ≫ (nilPart A).map α = whiskerLeft polynomialFunctor α ≫ nilPartπ G :=
  cokernel.π_desc _ _ _

variable {F} in
/-- At each ring, the map `NF(R) → NG(R)` of a natural transformation is that of `F(R[X])` on
classes. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem nilPartπ_app_naturality (R : RingCat.{u}) :
    dsimp% (nilPartπ F).app R ≫ ((nilPart A).map α).app R =
      α.app (polynomialFunctor.obj R) ≫ (nilPartπ G).app R :=
  congr_app (nilPartπ_naturality α) R

/-- **The universal property of `NF`**: a natural map out of `F(R[X])` that vanishes on the image of
`F(R)` factors through `NF(R)`. -/
def nilPartDesc (k : polynomialFunctor ⋙ F ⟶ G) (h : F.toPolynomial ≫ k = 0) :
    (nilPart A).obj F ⟶ G :=
  cokernel.desc _ k h

@[reassoc (attr := simp)]
theorem nilPartπ_nilPartDesc (k : polynomialFunctor ⋙ F ⟶ G) (h : F.toPolynomial ≫ k = 0) :
    nilPartπ F ≫ nilPartDesc F k h = k :=
  cokernel.π_desc _ _ _

/-- At each ring, the map out of `NF(R)` is the given map on classes. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem nilPartπ_app_nilPartDesc_app (k : polynomialFunctor ⋙ F ⟶ G) (h : F.toPolynomial ≫ k = 0)
    (R : RingCat.{u}) :
    dsimp% (nilPartπ F).app R ≫ (nilPartDesc F k h).app R = k.app R :=
  congr_app (nilPartπ_nilPartDesc F k h) R

/-- The inclusion `NF(R) → F(R[X])`, whose image is the kernel of evaluation at zero. -/
def nilPartι : (nilPart A).obj F ⟶ polynomialFunctor ⋙ F :=
  nilPartDesc F (𝟙 _ - F.polynomialConstantCoeff ≫ F.toPolynomial) (by simp)

@[reassoc]
theorem nilPartπ_nilPartι :
    nilPartπ F ≫ nilPartι F = 𝟙 _ - F.polynomialConstantCoeff ≫ F.toPolynomial :=
  nilPartπ_nilPartDesc _ _ _

@[reassoc (attr := simp)]
theorem nilPartι_nilPartπ : nilPartι F ≫ nilPartπ F = 𝟙 _ := by
  simp [← cancel_epi (nilPartπ F), nilPartπ_nilPartι_assoc]

@[reassoc (attr := simp)]
theorem nilPartι_polynomialConstantCoeff : nilPartι F ≫ F.polynomialConstantCoeff = 0 := by
  simp [← cancel_epi (nilPartπ F), nilPartπ_nilPartι_assoc]

/-- At each ring, the image of `F(R)` vanishes in `NF(R)`. -/
@[reassoc (attr := simp)]
theorem toPolynomial_app_nilPartπ_app (R : RingCat.{u}) :
    dsimp% F.toPolynomial.app R ≫ (nilPartπ F).app R = 0 :=
  congr_app (toPolynomial_nilPartπ F) R

/-- At each ring, the projection to `NF(R)` is a retraction of the inclusion. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem nilPartι_app_nilPartπ_app (R : RingCat.{u}) :
    dsimp% (nilPartι F).app R ≫ (nilPartπ F).app R = 𝟙 _ :=
  congr_app (nilPartι_nilPartπ F) R

/-- At each ring, evaluation at zero vanishes on `NF(R)`. -/
@[reassoc (attr := simp)]
theorem nilPartι_app_polynomialConstantCoeff_app (R : RingCat.{u}) :
    dsimp% (nilPartι F).app R ≫ F.polynomialConstantCoeff.app R = 0 :=
  congr_app (nilPartι_polynomialConstantCoeff F) R

/-- The projection `F(R[X]) → NF(R)` is a split epimorphism, with section `nilPartι`. -/
instance : IsSplitEpi (nilPartπ F) :=
  .mk' ⟨nilPartι F, nilPartι_nilPartπ F⟩

/-- The inclusion `NF(R) → F(R[X])` is a split monomorphism, with retraction `nilPartπ`. -/
instance : IsSplitMono (nilPartι F) :=
  .mk' ⟨nilPartπ F, nilPartι_nilPartπ F⟩

variable {F} in
@[reassoc (attr := simp)]
theorem nilPartι_naturality :
    (nilPart A).map α ≫ nilPartι G = nilPartι F ≫ whiskerLeft polynomialFunctor α := by
  simp [← cancel_epi (nilPartπ F), nilPartπ_nilPartι, nilPartπ_nilPartι_assoc]

variable {F} in
/-- At each ring, the map `NF(R) → NG(R)` of a natural transformation is the restriction of that of
`F(R[X])`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem nilPartι_app_naturality (R : RingCat.{u}) :
    dsimp% ((nilPart A).map α).app R ≫ (nilPartι G).app R =
      (nilPartι F).app R ≫ α.app (polynomialFunctor.obj R) :=
  congr_app (nilPartι_naturality α) R

/-- Evaluation at zero splits the sequence `0 → F(R) → F(R[X]) → NF(R) → 0`. -/
def nilPartSplitting :
    (ShortComplex.mk F.toPolynomial (nilPartπ F) (toPolynomial_nilPartπ F)).Splitting where
  r := F.polynomialConstantCoeff
  s := nilPartι F
  id := by simp [nilPartπ_nilPartι]

@[simp]
theorem nilPartSplitting_r : (nilPartSplitting F).r = F.polynomialConstantCoeff :=
  (rfl)

@[simp]
theorem nilPartSplitting_s : (nilPartSplitting F).s = nilPartι F :=
  (rfl)

/-- The sequence `0 → NF(R) → F(R[X]) → F(R) → 0`, in which the second map is evaluation at zero,
is split by the inclusion of the constants. In particular `NF(R)` is the kernel of evaluation. -/
def nilPartKernelSplitting :
    (ShortComplex.mk (nilPartι F) F.polynomialConstantCoeff
      (nilPartι_polynomialConstantCoeff F)).Splitting where
  r := nilPartπ F
  s := F.toPolynomial
  id := by simp [nilPartπ_nilPartι]

@[simp]
theorem nilPartKernelSplitting_r : (nilPartKernelSplitting F).r = nilPartπ F :=
  (rfl)

@[simp]
theorem nilPartKernelSplitting_s : (nilPartKernelSplitting F).s = F.toPolynomial :=
  (rfl)

/-- `NF` vanishes exactly when `F(R) → F(R[X])` is an isomorphism for every `R`. -/
theorem isZero_nilPart_iff : IsZero ((nilPart A).obj F) ↔ IsIso F.toPolynomial :=
  (nilPartSplitting F).shortExact.isIso_f_iff.symm

/-- At a ring `R`, `NF(R)` is zero exactly when `F(R) → F(R[X])` is an epimorphism. -/
theorem isZero_nilPart_obj_iff (R : RingCat.{u}) :
    IsZero (((nilPart A).obj F).obj R) ↔ Epi (F.toPolynomial.app R) := by
  refine ⟨fun h ↦ ?_, fun _ ↦ .of_epi_eq_zero ((nilPartπ F).app R) ?_⟩
  · have h' := congr_app (nilPartπ_nilPartι F) R
    rw [NatTrans.comp_app, h.eq_of_tgt ((nilPartπ F).app R) 0, zero_comp, NatTrans.app_sub,
      eq_comm, sub_eq_zero, NatTrans.comp_app] at h'
    exact epi_of_epi_fac h'.symm
  · rw [← cancel_epi (F.toPolynomial.app R), toPolynomial_app_nilPartπ_app, comp_zero]

end NilPart

/-! ### The contraction `LF` -/

section LaurentSequence

/-- The **Laurent sequence** `F(R) → F(R[X]) ⊞ F(R[X]) → F(R[T;T⁻¹])` of a functor `F` on rings:
the first map is the diagonal, and the second is the difference of the two chart maps `X ↦ T` and
`X ↦ T⁻¹`. -/
abbrev laurentSequence (F : RingCat.{u} ⥤ A) : ShortComplex (RingCat.{u} ⥤ A) :=
  F.commSq_toPolynomial.shortComplex'

/-- The second map of the Laurent sequence, as a difference of the two charts. -/
theorem laurentSequence_g_eq (F : RingCat.{u} ⥤ A) : (laurentSequence F).g =
    biprod.fst ≫ F.polynomialToLaurent - biprod.snd ≫ F.polynomialToLaurentInv := by
  simp [biprod.desc_eq, sub_eq_add_neg]

variable {F G : RingCat.{u} ⥤ A} (α : F ⟶ G)

/-- The map of Laurent sequences of a natural transformation. -/
def laurentSequenceMap : laurentSequence F ⟶ laurentSequence G where
  τ₁ := α
  τ₂ := biprod.map (whiskerLeft _ α) (whiskerLeft _ α)
  τ₃ := whiskerLeft _ α
  comm₁₂ := by
    apply biprod.hom_ext <;> simp
  comm₂₃ := by
    apply biprod.hom_ext' <;> simp [whiskerLeft_comp_whiskerRight]

@[simp]
theorem laurentSequenceMap_τ₁ : (laurentSequenceMap α).τ₁ = α :=
  (rfl)

@[simp]
theorem laurentSequenceMap_τ₂ : (laurentSequenceMap α).τ₂ =
    biprod.map (whiskerLeft polynomialFunctor α) (whiskerLeft polynomialFunctor α) :=
  (rfl)

@[simp]
theorem laurentSequenceMap_τ₃ :
    (laurentSequenceMap α).τ₃ = whiskerLeft laurentPolynomialFunctor α :=
  (rfl)

end LaurentSequence

end CategoryTheory.Functor

namespace TauCeti

open CategoryTheory.Functor

variable (A) in
/-- **Bass's contraction** `F ↦ LF`, where `LF(R)` is the cokernel of the difference
`F(R[X]) ⊞ F(R[X]) → F(R[T;T⁻¹])` of the two chart maps. -/
def contraction : (RingCat.{u} ⥤ A) ⥤ RingCat.{u} ⥤ A where
  obj F := cokernel (laurentSequence F).g
  map {F G} α := cokernel.map (laurentSequence F).g (laurentSequence G).g
    (laurentSequenceMap α).τ₂ (laurentSequenceMap α).τ₃ (laurentSequenceMap α).comm₂₃
  map_id F := by simp
  map_comp {F _ _} α β := by simp [← cancel_epi (cokernel.π (laurentSequence F).g)]

end TauCeti

namespace CategoryTheory.Functor

open TauCeti

section Contraction

variable {F G : RingCat.{u} ⥤ A} (α : F ⟶ G)

variable (F) in
/-- The projection `F(R[T;T⁻¹]) → LF(R)`. -/
def contractionπ : laurentPolynomialFunctor ⋙ F ⟶ (contraction A).obj F :=
  cokernel.π (laurentSequence F).g

instance : Epi (contractionπ F) :=
  inferInstanceAs (Epi (cokernel.π (laurentSequence F).g))

@[reassoc]
theorem laurentSequence_g_contractionπ : (laurentSequence F).g ≫ contractionπ F = 0 :=
  cokernel.condition _

/-- The image of the chart `X ↦ T` vanishes in `LF`. -/
@[reassoc (attr := simp)]
theorem polynomialToLaurent_contractionπ : F.polynomialToLaurent ≫ contractionπ F = 0 := by
  simpa using biprod.inl ≫= laurentSequence_g_contractionπ (F := F)

/-- The image of the chart `X ↦ T⁻¹` vanishes in `LF`. -/
@[reassoc (attr := simp)]
theorem polynomialToLaurentInv_contractionπ : F.polynomialToLaurentInv ≫ contractionπ F = 0 := by
  simpa using biprod.inr ≫= laurentSequence_g_contractionπ (F := F)

@[reassoc (attr := simp)]
theorem contractionπ_naturality :
    contractionπ F ≫ (contraction A).map α =
      whiskerLeft laurentPolynomialFunctor α ≫ contractionπ G :=
  cokernel.π_desc _ _ _

/-- At each ring, the map `LF(R) → LG(R)` of a natural transformation is that of `F(R[T;T⁻¹])` on
classes. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem contractionπ_app_naturality (R : RingCat.{u}) :
    dsimp% (contractionπ F).app R ≫ ((contraction A).map α).app R =
      α.app (laurentPolynomialFunctor.obj R) ≫ (contractionπ G).app R :=
  congr_app (contractionπ_naturality α) R

/-- **The universal property of `LF`**: a natural map out of `F(R[T;T⁻¹])` that vanishes on both
charts factors through `LF(R)`. -/
def contractionDesc (k : laurentPolynomialFunctor ⋙ F ⟶ G) (h : F.polynomialToLaurent ≫ k = 0)
    (h' : F.polynomialToLaurentInv ≫ k = 0) : (contraction A).obj F ⟶ G :=
  cokernel.desc _ k (by apply biprod.hom_ext' <;> simp [h, h'])

@[reassoc (attr := simp)]
theorem contractionπ_contractionDesc (k : laurentPolynomialFunctor ⋙ F ⟶ G)
    (h : F.polynomialToLaurent ≫ k = 0) (h' : F.polynomialToLaurentInv ≫ k = 0) :
    contractionπ F ≫ contractionDesc k h h' = k :=
  cokernel.π_desc _ _ _

/-- At each ring, the map out of `LF(R)` is the given map on classes. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem contractionπ_app_contractionDesc_app (k : laurentPolynomialFunctor ⋙ F ⟶ G)
    (h : F.polynomialToLaurent ≫ k = 0) (h' : F.polynomialToLaurentInv ≫ k = 0)
    (R : RingCat.{u}) :
    dsimp% (contractionπ F).app R ≫ (contractionDesc k h h').app R = k.app R :=
  congr_app (contractionπ_contractionDesc k h h') R

variable (F)

/-- At each ring, the image of the chart `X ↦ T` vanishes in `LF`. -/
@[reassoc (attr := simp)]
theorem polynomialToLaurent_app_contractionπ_app (R : RingCat.{u}) :
    dsimp% F.polynomialToLaurent.app R ≫ (contractionπ F).app R = 0 :=
  congr_app (polynomialToLaurent_contractionπ (F := F)) R

/-- At each ring, the image of the chart `X ↦ T⁻¹` vanishes in `LF`. -/
@[reassoc (attr := simp)]
theorem polynomialToLaurentInv_app_contractionπ_app (R : RingCat.{u}) :
    dsimp% F.polynomialToLaurentInv.app R ≫ (contractionπ F).app R = 0 :=
  congr_app (polynomialToLaurentInv_contractionπ (F := F)) R

/-- The sequence `F(R[X]) ⊞ F(R[X]) → F(R[T;T⁻¹]) → LF(R)` is exact. -/
theorem exact_laurentSequence_g_contractionπ :
    (ShortComplex.mk _ _ (laurentSequence_g_contractionπ (F := F))).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)

/-- For each ring `R`, the sequence `F(R[X]) ⊞ F(R[X]) → F(R[T;T⁻¹]) → LF(R)` is exact, where the
first map is the difference of the chart maps. Since `contractionπ` is an epimorphism, so is the
second map, and hence `LF(R)` is the cokernel of the first. -/
theorem exact_contractionπ_app (R : RingCat.{u}) :
    (ShortComplex.mk
      (biprod.desc (F.polynomialToLaurent.app R) (-F.polynomialToLaurentInv.app R))
      ((contractionπ F).app R)
      (by apply biprod.hom_ext' <;> simp)).Exact := by
  -- By definition, `e` sends a functor to its value and a map to its component at `R`
  -- (`evaluation_obj_obj`, `evaluation_obj_map`), and `biprod.desc f (-g)` is the second map of the
  -- Laurent sequence (`CommSq.shortComplex'_g`).
  let e := (evaluation RingCat.{u} A).obj R
  have := preservesBinaryBiproducts_of_preservesBiproducts e
  refine ShortComplex.exact_of_iso ?_ ((exact_laurentSequence_g_contractionπ F).map e)
  exact ShortComplex.isoMk (e.mapBiprod (polynomialFunctor ⋙ F) (polynomialFunctor ⋙ F))
    (Iso.refl ((laurentPolynomialFunctor ⋙ F).obj R)) (Iso.refl (((contraction A).obj F).obj R))
    ((biprod.mapBiprod_hom_desc e _ _ F.polynomialToLaurent (-F.polynomialToLaurentInv)).trans
      (Category.comp_id _).symm)
    (by simp [e])

/-- `LF` vanishes exactly when `F(R[T;T⁻¹])` is the sum of the images of the two charts. -/
theorem isZero_contraction_iff : IsZero ((contraction A).obj F) ↔ Epi (laurentSequence F).g :=
  -- By definition, `(contraction A).obj F` is the cokernel of this map.
  (Preadditive.epi_iff_isZero_cokernel (laurentSequence F).g).symm

/-- At a ring `R`, `LF(R)` is zero exactly when the difference `F(R[X]) ⊞ F(R[X]) → F(R[T;T⁻¹])` of
the two charts is an epimorphism. -/
theorem isZero_contraction_obj_iff (R : RingCat.{u}) :
    IsZero (((contraction A).obj F).obj R) ↔
      Epi (biprod.desc (F.polynomialToLaurent.app R) (-F.polynomialToLaurentInv.app R)) :=
  Iff.trans ⟨fun h ↦ h.eq_of_tgt _ _, .of_epi_eq_zero ((contractionπ F).app R)⟩
    (exact_contractionπ_app F R).epi_f_iff.symm

/-- At a ring `R`, `LF(R)` is zero if the chart `X ↦ T` already induces an epimorphism
`F(R[X]) → F(R[T;T⁻¹])`. -/
theorem isZero_contraction_obj_of_epi (R : RingCat.{u}) [Epi (F.polynomialToLaurent.app R)] :
    IsZero (((contraction A).obj F).obj R) :=
  (F.isZero_contraction_obj_iff R).2 (biprod.epi_desc_of_epi_left _ _)

end Contraction

end CategoryTheory.Functor

namespace TauCeti

open CategoryTheory.Functor

instance : (nilPart (A := A)).Additive where
  map_add {F G α β} := by
    rw [← cancel_epi (nilPartπ F), nilPartπ_naturality, Preadditive.comp_add,
      nilPartπ_naturality, nilPartπ_naturality, ← Preadditive.add_comp, whiskerLeft_add]

instance : (contraction (A := A)).Additive where
  map_add {F G α β} := by
    rw [← cancel_epi (contractionπ F), contractionπ_naturality, Preadditive.comp_add,
      contractionπ_naturality, contractionπ_naturality, ← Preadditive.add_comp, whiskerLeft_add]

end TauCeti

namespace CategoryTheory.Functor

open TauCeti

/-! ### Functors to abelian groups -/

section AddCommGrpCat

variable (F : RingCat.{u} ⥤ AddCommGrpCat.{v}) (R : RingCat.{u})

/-- An element that comes from `F(R)` is zero in `NF(R)`. -/
@[simp]
theorem nilPartπ_app_toPolynomial_app (x : F.obj R) :
    dsimp% (nilPartπ F).app R (F.toPolynomial.app R x) = 0 := by
  rw [← ConcreteCategory.comp_apply, toPolynomial_app_nilPartπ_app, AddCommGrpCat.zero_apply]

/-- The class in `NF(R)` of `x` in `F(R[X])`, included in `F(R[X])`, is the difference of `x` and
its value at zero. -/
theorem nilPartι_app_nilPartπ_app_eq_sub (x : F.obj (polynomialFunctor.obj R)) :
    (nilPartι F).app R ((nilPartπ F).app R x) =
      x - dsimp% F.toPolynomial.app R (F.polynomialConstantCoeff.app R x) := by
  have h := ConcreteCategory.congr_hom (congr_app (nilPartπ_nilPartι F) R) x
  simpa using h

/-- Evaluation at zero vanishes on the elements of `NF(R)`. -/
@[simp]
theorem polynomialConstantCoeff_app_nilPartι_app (y : ((nilPart _).obj F).obj R) :
    dsimp% F.polynomialConstantCoeff.app R ((nilPartι F).app R y) = 0 := by
  rw [← ConcreteCategory.comp_apply, nilPartι_app_polynomialConstantCoeff_app,
    AddCommGrpCat.zero_apply]

/-- Every element of `NF(R)` is the class of an element of `F(R[X])`. -/
theorem nilPartπ_app_surjective : Function.Surjective ((nilPartπ F).app R) :=
  (AddCommGrpCat.epi_iff_surjective _).1 inferInstance

/-- An element of `F(R[X])` is zero in `NF(R)` exactly when it comes from `F(R)`. -/
theorem nilPartπ_app_eq_zero_iff (x : F.obj (polynomialFunctor.obj R)) :
    (nilPartπ F).app R x = 0 ↔ ∃ a : F.obj R, F.toPolynomial.app R a = x :=
  (ShortComplex.exact_iff_forall_function_exact _).1 (nilPartSplitting F).exact R x

/-- `NF(R)` is zero exactly when `F(R) → F(R[X])` is surjective. -/
theorem subsingleton_nilPart_obj_iff : Subsingleton (((nilPart _).obj F).obj R) ↔
    Function.Surjective (F.toPolynomial.app R) := by
  rw [← AddCommGrpCat.isZero_iff_subsingleton, isZero_nilPart_obj_iff,
    AddCommGrpCat.epi_iff_surjective]

/-- The inclusion of `NF(R)` in `F(R[X])` is injective. -/
theorem nilPartι_app_injective : Function.Injective ((nilPartι F).app R) :=
  (AddCommGrpCat.mono_iff_injective _).1 inferInstance

/-- An element of `F(R[X])` is zero under evaluation at zero exactly when it lies in `NF(R)`. -/
theorem polynomialConstantCoeff_app_eq_zero_iff (x : F.obj (polynomialFunctor.obj R)) :
    F.polynomialConstantCoeff.app R x = 0 ↔
      ∃ y : ((nilPart _).obj F).obj R, (nilPartι F).app R y = x :=
  (ShortComplex.exact_iff_forall_function_exact _).1 (nilPartKernelSplitting F).exact R x

/-- Every element of `LF(R)` is the class of an element of `F(R[T;T⁻¹])`. -/
theorem contractionπ_app_surjective : Function.Surjective ((contractionπ F).app R) :=
  (AddCommGrpCat.epi_iff_surjective _).1 inferInstance

/-- An element that comes from `F(R[X])` under the chart `X ↦ T` is zero in `LF(R)`. -/
@[simp]
theorem contractionπ_app_polynomialToLaurent_app (a : F.obj (polynomialFunctor.obj R)) :
    dsimp% (contractionπ F).app R (F.polynomialToLaurent.app R a) = 0 := by
  rw [← ConcreteCategory.comp_apply, polynomialToLaurent_app_contractionπ_app,
    AddCommGrpCat.zero_apply]

/-- An element that comes from `F(R[X])` under the chart `X ↦ T⁻¹` is zero in `LF(R)`. -/
@[simp]
theorem contractionπ_app_polynomialToLaurentInv_app (a : F.obj (polynomialFunctor.obj R)) :
    dsimp% (contractionπ F).app R (F.polynomialToLaurentInv.app R a) = 0 := by
  rw [← ConcreteCategory.comp_apply, polynomialToLaurentInv_app_contractionπ_app,
    AddCommGrpCat.zero_apply]

/-- An element of `F(R[T;T⁻¹])` is zero in `LF(R)` exactly when it is a difference of elements that
come from `F(R[X])` under the two charts. -/
theorem contractionπ_app_eq_zero_iff (x : F.obj (laurentPolynomialFunctor.obj R)) :
    (contractionπ F).app R x = 0 ↔ ∃ a b : F.obj (polynomialFunctor.obj R),
      F.polynomialToLaurent.app R a - F.polynomialToLaurentInv.app R b = x := by
  have h : (contractionπ F).app R x = 0 ↔ ∃ y, (laurentSequence F).g.app R y = x :=
    (ShortComplex.exact_iff_forall_function_exact _).1 (exact_laurentSequence_g_contractionπ F) R x
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := h.1 hx
    refine ⟨(biprod.fst : (laurentSequence F).X₂ ⟶ _).app R y,
      (biprod.snd : (laurentSequence F).X₂ ⟶ _).app R y, ?_⟩
    rw [laurentSequence_g_eq]
    simp
  · rintro ⟨a, b, rfl⟩
    simp

/-- `LF(R)` is zero exactly when every element of `F(R[T;T⁻¹])` is a difference of elements that
come from `F(R[X])` under the two charts. -/
theorem subsingleton_contraction_obj_iff : Subsingleton (((contraction _).obj F).obj R) ↔
    ∀ x : F.obj (laurentPolynomialFunctor.obj R), ∃ a b : F.obj (polynomialFunctor.obj R),
      F.polynomialToLaurent.app R a - F.polynomialToLaurentInv.app R b = x := by
  simp only [← contractionπ_app_eq_zero_iff]
  refine ⟨fun _ _ ↦ Subsingleton.elim _ _, fun h ↦ subsingleton_of_forall_eq 0 ?_⟩
  exact (F.contractionπ_app_surjective R).forall.2 h

/-- If the chart `X ↦ T` already induces a surjection `F(R[X]) → F(R[T;T⁻¹])`, then `LF(R)` is
zero. -/
theorem subsingleton_contraction_obj_of_surjective
    (h : Function.Surjective (F.polynomialToLaurent.app R)) :
    Subsingleton (((contraction _).obj F).obj R) := by
  have := (AddCommGrpCat.epi_iff_surjective _).2 h
  exact AddCommGrpCat.isZero_iff_subsingleton.1 (F.isZero_contraction_obj_of_epi R)

end AddCommGrpCat

end CategoryTheory.Functor
