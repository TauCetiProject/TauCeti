/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Iso
public import TauCeti.AlgebraicGeometry.Geometrically.Integral.Over
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.AlgebraicGeometry.AbelianVariety.Trivial
public import TauCeti.AlgebraicGeometry.Morphisms.Proper.Over
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Pi
import TauCeti.CategoryTheory.Monoidal.EqToHom

/-!
# Products of abelian varieties

This file constructs the product of two abelian varieties over a field. Its underlying scheme is
the fibre product over the base field, equipped with the componentwise group law. The projections
and pairing operation exhibit this construction as the categorical binary product in
`AbelianVariety K`. The dimension of a product is the sum of the dimensions of its factors
(`TauCeti.AlgebraicGeometry.AbelianVariety.dim_prod`), since a product of smooth schemes of
relative dimensions `m` and `n` is smooth of relative dimension `m + n`. Accordingly the tangent
space of a product at the identity has the sum of the dimensions of the tangent spaces of the
factors (`TauCeti.AlgebraicGeometry.AbelianVariety.finrank_tangentSpace_prod`), and the trivial
abelian variety has zero tangent space.

The product with its projections is a limit cone (`prod.binaryFanIsLimit`). Together with the
terminal trivial abelian variety this makes `AbelianVariety K` a cartesian monoidal category
(`TauCeti.AlgebraicGeometry.AbelianVariety.cartesianMonoidalCategory`, via Mathlib's
`CategoryTheory.CartesianMonoidalCategory.ofChosenFiniteProducts`) whose tensor product is `prod`,
with the induced symmetric braiding; its unit is the trivial abelian variety
(`TauCeti.AlgebraicGeometry.AbelianVariety.tensorUnit_eq`), and `A ⊗ B` has the dimension and
tangent space computed above (`TauCeti.AlgebraicGeometry.AbelianVariety.dim_tensorObj`).
Mathlib's cartesian monoidal API thus supplies the product
`f ⊗ₘ g` of homomorphisms, the associator and the braiding. On underlying group schemes `f ⊗ₘ g` is
the induced map of fibre products
(`TauCeti.AlgebraicGeometry.AbelianVariety.toOverHom_tensorHom`), so a property of morphisms of
schemes stable under base change and composition passes to it
(`TauCeti.AlgebraicGeometry.AbelianVariety.toSchemeHom_tensorHom_mem`). Mathlib's `BinaryFan` API
shows that a factor of dimension zero (more generally, a terminal one) can be dropped
(`prod.isIso_fst_of_isTerminal`, `prod.isIso_snd_of_isTerminal`). The base change of a product
along a field extension is the product of the base changes (`prod.baseChangeIso`), since the
pullback functor preserves binary products; the companion lemmas describe its inverse and the
base change of a pairing (`prod.baseChange_lift_comp_baseChangeIso_hom`).

The automorphism `prod.shearMulRight` of the self-product sends `(x, y)` to `(x, x + y)`,
with inverse `(x, z) ↦ (x, z - x)`. It uses `prod.lift` and the pointwise group law on
homomorphisms from `MorphismGroup`.

For a finite family of abelian varieties, `TauCeti.AlgebraicGeometry.AbelianVariety.dim_piObj`
computes the dimension of the categorical product as the sum of the dimensions of its factors.
It uses `CategoryTheory.CartesianMonoidalCategory.piFinSuccIso` and the terminality of the trivial
abelian variety. The power formula `TauCeti.AlgebraicGeometry.AbelianVariety.dim_piObj_const`
specializes the sum to a constant family.

For a finite family `f` of abelian varieties, the inclusion
`TauCeti.AlgebraicGeometry.AbelianVariety.piι f j` of the `j`-th factor into `∏ᶜ f` is the
identity on that factor and zero on the others. The composites of the projections with the
inclusions multiply to the identity of the product
(`TauCeti.AlgebraicGeometry.AbelianVariety.finset_prod_π_comp_piι`), for the pointwise group law,
so a homomorphism out of the product is determined by its restrictions to the factors
(`TauCeti.AlgebraicGeometry.AbelianVariety.piι_hom_ext`). Consequently a homomorphism
`∏ᶜ f ⟶ ∏ᶜ g` between finite products is the same as its matrix of components `f j ⟶ g i`
(`TauCeti.AlgebraicGeometry.AbelianVariety.piHomMulEquiv`), multiplicatively for the pointwise
group laws. This is the multiplicative analogue of Mathlib's biproduct API for preadditive
categories (`CategoryTheory.Limits.biproduct.ι`, `CategoryTheory.Limits.biproduct.total`,
`CategoryTheory.Limits.biproduct.hom_ext'` and `CategoryTheory.Limits.biproduct.matrixEquiv`),
with sums replaced by products for the pointwise group law.

Powers of an abelian variety appear, for example, in the theorem of the cube and in the theory of
duality and polarizations, none of which is formalized here. No external formalization is
vendored; the construction reuses Mathlib's cartesian monoidal structures on `Over (Spec K)` and
on internal commutative groups.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace TauCeti

namespace AlgebraicGeometry

universe u v

namespace AbelianVariety

variable {K : Type u} [Field K]

noncomputable section

/-- The product of two abelian varieties over `K`. Its underlying scheme is their fibre product
over `Spec K`, and its group law is componentwise. -/
def prod (A B : AbelianVariety K) : AbelianVariety K :=
  ofGeometricallyIntegral (A.toOver ⊗ B.toOver)

/-- The group scheme underlying a product is the fibre product group scheme. -/
@[simp]
lemma prod_toOver (A B : AbelianVariety K) : (prod A B).toOver = A.toOver ⊗ B.toOver :=
  ofGeometricallyIntegral_toOver _

/-- The scheme underlying a product is the fibre product of the two underlying schemes over
`Spec K`. -/
@[simp]
lemma prod_toScheme (A B : AbelianVariety K) :
    (prod A B).toScheme = pullback A.toOver.hom B.toOver.hom := by
  rw [toScheme, prod_toOver, Over.tensorObj_left]

/-- An abelian variety is smooth over the ground field of relative dimension the dimension of its
tangent space at the identity. -/
instance smoothOfRelativeDimension_finrank_tangentSpace (A : AbelianVariety K) :
    SmoothOfRelativeDimension (Module.finrank K A.TangentSpace) A.toOver.hom :=
  smoothOfRelativeDimension_of_topologicalKrullDim_eq A.toOver.hom
    (finrank_tangentSpace_eq_dim A).symm

/-- The dimension of a product of abelian varieties is the sum of their dimensions. -/
@[simp]
lemma dim_prod (A B : AbelianVariety K) : (prod A B).dim = A.dim + B.dim := by
  -- `A` and `B` are smooth of relative dimension the finite ranks of their tangent spaces
  -- (`smoothOfRelativeDimension_finrank_tangentSpace`), which are their dimensions, and the
  -- product is smooth of relative dimension the sum.
  rw [← finrank_tangentSpace_eq_dim A, ← finrank_tangentSpace_eq_dim B]
  have : Nonempty (prod A B).toScheme := ⟨(prod A B).zeroPoint⟩
  rw [prod_toScheme] at this
  rw [dim_def, prod_toScheme, topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (pullback.snd A.toOver.hom B.toOver.hom ≫ B.toOver.hom)
    (n := Module.finrank K A.TangentSpace + Module.finrank K B.TangentSpace)]
  norm_cast

/-- If `B` has nonzero dimension, then `A` has smaller dimension than `A × B`. -/
lemma dim_lt_dim_prod_left (A : AbelianVariety K) {B : AbelianVariety K} (hB : B.dim ≠ 0) :
    A.dim < (prod A B).dim := by
  rw [dim_prod, ← finrank_tangentSpace_eq_dim A, ← finrank_tangentSpace_eq_dim B]
  rw [← finrank_tangentSpace_eq_dim B] at hB
  norm_cast at hB ⊢
  lia

/-- If `A` has nonzero dimension, then `B` has smaller dimension than `A × B`. -/
lemma dim_lt_dim_prod_right {A : AbelianVariety K} (hA : A.dim ≠ 0) (B : AbelianVariety K) :
    B.dim < (prod A B).dim := by
  rw [dim_prod, add_comm, ← dim_prod]
  exact dim_lt_dim_prod_left B hA

/-- The tangent space of a product has the sum of the dimensions of the factors. -/
@[simp]
lemma finrank_tangentSpace_prod (A B : AbelianVariety K) :
    Module.finrank K (prod A B).TangentSpace =
      Module.finrank K A.TangentSpace + Module.finrank K B.TangentSpace := by
  have h := finrank_tangentSpace_eq_dim (prod A B)
  rw [dim_prod, ← finrank_tangentSpace_eq_dim A, ← finrank_tangentSpace_eq_dim B] at h
  exact_mod_cast h

/-- The trivial abelian variety has zero tangent space, since it has dimension `0`. -/
instance subsingleton_tangentSpace_trivial : Subsingleton (trivial K).TangentSpace := by
  have h := finrank_tangentSpace_eq_dim (trivial K)
  rw [dim_trivial] at h
  exact Module.finrank_zero_iff.mp (by exact_mod_cast h)

/-- The unit section of a product is the componentwise unit section. -/
@[simp]
lemma prod_one (A B : AbelianVariety K) :
    η[(prod A B).toOver] ≫ eqToHom (prod_toOver A B) =
      η[A.toOver ⊗ B.toOver] := by
  unfold prod
  exact ofGeometricallyIntegral_one _

/-- The multiplication on a product is componentwise multiplication. -/
@[simp]
lemma prod_mul (A B : AbelianVariety K) :
    μ[(prod A B).toOver] ≫ eqToHom (prod_toOver A B) =
      (eqToHom (prod_toOver A B) ⊗ₘ eqToHom (prod_toOver A B)) ≫
        μ[A.toOver ⊗ B.toOver] := by
  unfold prod
  exact ofGeometricallyIntegral_mul _

/-- Inversion on a product is componentwise inversion. -/
@[simp]
lemma prod_inv (A B : AbelianVariety K) :
    ι[(prod A B).toOver] ≫ eqToHom (prod_toOver A B) =
      eqToHom (prod_toOver A B) ≫ ι[A.toOver ⊗ B.toOver] := by
  unfold prod
  exact ofGeometricallyIntegral_inv _

namespace prod

/-- The first projection from a product of abelian varieties. -/
def fst (A B : AbelianVariety K) : prod A B ⟶ A := by
  refine Hom.mk'
    (eqToHom (prod_toOver A B) ≫ CartesianMonoidalCategory.fst A.toOver B.toOver) ?_ ?_
  · rw [← Category.assoc, prod_one]
    simp only [IsMonHom.one_hom]
  · rw [← Category.assoc, prod_mul]
    simp only [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]

/-- The second projection from a product of abelian varieties. -/
def snd (A B : AbelianVariety K) : prod A B ⟶ B := by
  refine Hom.mk'
    (eqToHom (prod_toOver A B) ≫ CartesianMonoidalCategory.snd A.toOver B.toOver) ?_ ?_
  · rw [← Category.assoc, prod_one]
    simp only [IsMonHom.one_hom]
  · rw [← Category.assoc, prod_mul]
    simp only [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]

/-- Pair two homomorphisms with a common source to obtain a homomorphism into a product. -/
def lift {A B C : AbelianVariety K} (f : C ⟶ A) (g : C ⟶ B) :
    C ⟶ prod A B := by
  refine Hom.mk'
    (CartesianMonoidalCategory.lift (Hom.toOverHom f) (Hom.toOverHom g) ≫
      eqToHom (prod_toOver A B).symm) ?_ ?_
  · simp only [IsMonHom.one_hom_assoc, ← cancel_mono (eqToHom (prod_toOver A B)),
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, prod_one]
  · simp only [IsMonHom.mul_hom_assoc, ← cancel_mono (eqToHom (prod_toOver A B)),
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, prod_mul,
      tensorHom_comp_tensorHom_assoc]

/-- The morphism over `Spec K` underlying the first projection is the pullback projection. -/
@[simp]
lemma toOverHom_fst (A B : AbelianVariety K) :
    Hom.toOverHom (fst A B) =
      eqToHom (prod_toOver A B) ≫ CartesianMonoidalCategory.fst A.toOver B.toOver :=
  by simp [fst]

/-- The morphism over `Spec K` underlying the second projection is the pullback projection. -/
@[simp]
lemma toOverHom_snd (A B : AbelianVariety K) :
    Hom.toOverHom (snd A B) =
      eqToHom (prod_toOver A B) ≫ CartesianMonoidalCategory.snd A.toOver B.toOver :=
  by simp [snd]

/-- The morphism over `Spec K` underlying a pairing is the corresponding pullback lift. -/
@[simp]
lemma toOverHom_lift {A B C : AbelianVariety K} (f : C ⟶ A) (g : C ⟶ B) :
    Hom.toOverHom (lift f g) =
      CartesianMonoidalCategory.lift (Hom.toOverHom f) (Hom.toOverHom g) ≫
        eqToHom (prod_toOver A B).symm :=
  by simp [lift]

/-- The first projection of a pairing is its first component. -/
@[reassoc (attr := simp)]
lemma lift_fst {A B C : AbelianVariety K} (f : C ⟶ A) (g : C ⟶ B) :
    lift f g ≫ fst A B = f := by
  apply Hom.toOverHom_injective
  rw [Hom.toOverHom_comp, toOverHom_lift, toOverHom_fst]
  simp only [← Category.assoc]
  simp

/-- The second projection of a pairing is its second component. -/
@[reassoc (attr := simp)]
lemma lift_snd {A B C : AbelianVariety K} (f : C ⟶ A) (g : C ⟶ B) :
    lift f g ≫ snd A B = g := by
  apply Hom.toOverHom_injective
  rw [Hom.toOverHom_comp, toOverHom_lift, toOverHom_snd]
  simp only [← Category.assoc]
  simp

/-- A pairing is a closed immersion on underlying schemes if its first component is. -/
lemma isClosedImmersion_toSchemeHom_lift_of_fst {A B C : AbelianVariety K}
    (f : C ⟶ A) (g : C ⟶ B) [IsClosedImmersion (Hom.toSchemeHom f)] :
    IsClosedImmersion (Hom.toSchemeHom (lift f g)) := by
  have : IsClosedImmersion (Hom.toSchemeHom (lift f g) ≫ Hom.toSchemeHom (fst A B)) := by
    rw [← Hom.toSchemeHom_comp, lift_fst]
    infer_instance
  exact IsClosedImmersion.of_comp _ (Hom.toSchemeHom (fst A B))

/-- A pairing is a closed immersion on underlying schemes if its second component is. -/
lemma isClosedImmersion_toSchemeHom_lift_of_snd {A B C : AbelianVariety K}
    (f : C ⟶ A) (g : C ⟶ B) [IsClosedImmersion (Hom.toSchemeHom g)] :
    IsClosedImmersion (Hom.toSchemeHom (lift f g)) := by
  have : IsClosedImmersion (Hom.toSchemeHom (lift f g) ≫ Hom.toSchemeHom (snd A B)) := by
    rw [← Hom.toSchemeHom_comp, lift_snd]
    infer_instance
  exact IsClosedImmersion.of_comp _ (Hom.toSchemeHom (snd A B))

/-- Two points of a product, with values in any scheme over `K`, agree if their two components
do. -/
lemma toOver_hom_ext {A B : AbelianVariety K} {T : Over (Spec (.of K))}
    {x y : T ⟶ (prod A B).toOver}
    (hfst : x ≫ Hom.toOverHom (fst A B) = y ≫ Hom.toOverHom (fst A B))
    (hsnd : x ≫ Hom.toOverHom (snd A B) = y ≫ Hom.toOverHom (snd A B)) : x = y := by
  rw [← cancel_mono (eqToHom (prod_toOver A B))]
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [toOverHom_fst, ← Category.assoc] using hfst
  · simpa only [toOverHom_snd, ← Category.assoc] using hsnd

open scoped Hom in
/-- The first projection of a product of abelian varieties is surjective. -/
instance surjective_toSchemeHom_fst (A B : AbelianVariety K) :
    Surjective (Hom.toSchemeHom (fst A B)) := by
  have : Surjective (Hom.toSchemeHom (lift (𝟙 A) (1 : A ⟶ B)) ≫ Hom.toSchemeHom (fst A B)) := by
    rw [← Hom.toSchemeHom_comp, lift_fst]
    infer_instance
  exact Surjective.of_comp (Hom.toSchemeHom (lift (𝟙 A) (1 : A ⟶ B))) _

open scoped Hom in
/-- The second projection of a product of abelian varieties is surjective. -/
instance surjective_toSchemeHom_snd (A B : AbelianVariety K) :
    Surjective (Hom.toSchemeHom (snd A B)) := by
  have : Surjective (Hom.toSchemeHom (lift (1 : B ⟶ A) (𝟙 B)) ≫ Hom.toSchemeHom (snd A B)) := by
    rw [← Hom.toSchemeHom_comp, lift_snd]
    infer_instance
  exact Surjective.of_comp (Hom.toSchemeHom (lift (1 : B ⟶ A) (𝟙 B))) _

/-- Homomorphisms into a product are determined by their two projections. -/
@[ext]
lemma hom_ext {A B C : AbelianVariety K} {f g : C ⟶ prod A B} (hfst : f ≫ fst A B = g ≫ fst A B)
    (hsnd : f ≫ snd A B = g ≫ snd A B) : f = g := by
  apply Hom.toOverHom_injective
  apply toOver_hom_ext
  · simpa only [Hom.toOverHom_comp] using congrArg Hom.toOverHom hfst
  · simpa only [Hom.toOverHom_comp] using congrArg Hom.toOverHom hsnd

/-- Precomposing a pairing composes each of its components. -/
@[reassoc, simp]
lemma comp_lift {A B C D : AbelianVariety K} (h : D ⟶ C) (f : C ⟶ A) (g : C ⟶ B) :
    h ≫ lift f g = lift (h ≫ f) (h ≫ g) := by
  apply hom_ext <;> simp

/-- Pairing the two projections of a homomorphism into a product recovers that homomorphism. -/
@[simp]
lemma lift_comp_fst_snd {A B C : AbelianVariety K} (f : C ⟶ prod A B) :
    lift (f ≫ fst A B) (f ≫ snd A B) = f := by
  apply hom_ext <;> simp

/-- The binary fan on `prod A B` given by the two projections. -/
@[expose] def binaryFan (A B : AbelianVariety K) : BinaryFan A B :=
  BinaryFan.mk (fst A B) (snd A B)

@[simp]
lemma binaryFan_fst (A B : AbelianVariety K) : (binaryFan A B).fst = fst A B :=
  rfl

@[simp]
lemma binaryFan_snd (A B : AbelianVariety K) : (binaryFan A B).snd = snd A B :=
  rfl

/-- The product `prod A B` with its two projections is a limit cone, so Mathlib's `BinaryFan`
constructions apply to it. -/
def binaryFanIsLimit (A B : AbelianVariety K) :
    IsLimit (binaryFan A B) :=
  BinaryFan.IsLimit.mk _
    (fun f g ↦ lift f g)
    (fun f g ↦ lift_fst f g)
    (fun f g ↦ lift_snd f g)
    (fun f g _ hfst hsnd ↦
      hom_ext
        (hfst.trans (lift_fst f g).symm)
        (hsnd.trans (lift_snd f g).symm))

end prod

/-- Abelian varieties over `K` form a cartesian monoidal category, with tensor product the product
`prod A B` and its projections, and with unit the trivial abelian variety. -/
instance cartesianMonoidalCategory : CartesianMonoidalCategory (AbelianVariety K) :=
  .ofChosenFiniteProducts ⟨asEmptyCone (trivial K), isTerminalTrivial K⟩
    (fun A B ↦ ⟨prod.binaryFan A B, prod.binaryFanIsLimit A B⟩)

/-- The symmetric braiding of the cartesian monoidal structure on abelian varieties, exchanging
the two factors of a product. -/
instance braidedCategory : BraidedCategory (AbelianVariety K) :=
  .ofCartesianMonoidalCategory

/-- The pairing of the cartesian monoidal structure on abelian varieties is `prod.lift`. -/
lemma cartesianMonoidalCategory_lift {A B X : AbelianVariety K} (f : X ⟶ A) (g : X ⟶ B) :
    CartesianMonoidalCategory.lift f g = prod.lift f g :=
  by rfl

/-- The first projection of the cartesian monoidal structure on abelian varieties is
`prod.fst`. -/
lemma cartesianMonoidalCategory_fst (A B : AbelianVariety K) :
    CartesianMonoidalCategory.fst A B = prod.fst A B :=
  by rfl

/-- The second projection of the cartesian monoidal structure on abelian varieties is
`prod.snd`. -/
lemma cartesianMonoidalCategory_snd (A B : AbelianVariety K) :
    CartesianMonoidalCategory.snd A B = prod.snd A B :=
  by rfl

/-- The tensor product of two homomorphisms of abelian varieties is the pairing of their
composites with the projections. -/
lemma cartesianMonoidalCategory_tensorHom {A B A' B' : AbelianVariety K} (f : A ⟶ A')
    (g : B ⟶ B') : f ⊗ₘ g = prod.lift (prod.fst A B ≫ f) (prod.snd A B ≫ g) :=
  by rfl

/-- The group scheme underlying a tensor product of abelian varieties is the fibre product group
scheme. -/
@[simp]
lemma tensorObj_toOver (A B : AbelianVariety K) : (A ⊗ B).toOver = A.toOver ⊗ B.toOver :=
  prod_toOver A B

/-- The scheme underlying a tensor product of abelian varieties is the fibre product of the two
underlying schemes over `Spec K`. -/
@[simp]
lemma tensorObj_toScheme (A B : AbelianVariety K) :
    (A ⊗ B).toScheme = pullback A.toOver.hom B.toOver.hom :=
  prod_toScheme A B

/-- The unit of the cartesian monoidal structure on abelian varieties is the trivial abelian
variety. -/
@[simp]
lemma tensorUnit_eq : 𝟙_ (AbelianVariety K) = trivial K :=
  by rfl

/-- The dimension of a tensor product of abelian varieties is the sum of their dimensions. -/
@[simp]
lemma dim_tensorObj (A B : AbelianVariety K) : (A ⊗ B).dim = A.dim + B.dim :=
  dim_prod A B

/-- The tangent space of a tensor product of abelian varieties has the sum of the dimensions of
the tangent spaces of the factors. -/
@[simp]
lemma finrank_tangentSpace_tensorObj (A B : AbelianVariety K) :
    Module.finrank K (A ⊗ B).TangentSpace =
      Module.finrank K A.TangentSpace + Module.finrank K B.TangentSpace :=
  finrank_tangentSpace_prod A B

/-- The morphism over `Spec K` underlying a tensor product of homomorphisms is the tensor product
of the underlying morphisms of group schemes, that is, the induced map of fibre products. -/
@[simp]
lemma toOverHom_tensorHom {A B A' B' : AbelianVariety K} (f : A ⟶ A') (g : B ⟶ B') :
    Hom.toOverHom (f ⊗ₘ g) = eqToHom (tensorObj_toOver A B) ≫
      (Hom.toOverHom f ⊗ₘ Hom.toOverHom g) ≫
        eqToHom (tensorObj_toOver A' B').symm := by
  -- The tensor product `A ⊗ B` is `prod A B` by definition (`cartesianMonoidalCategory_tensorHom`).
  change Hom.toOverHom (prod.lift (prod.fst A B ≫ f) (prod.snd A B ≫ g)) =
    eqToHom (prod_toOver A B) ≫ (Hom.toOverHom f ⊗ₘ Hom.toOverHom g) ≫
      eqToHom (prod_toOver A' B').symm
  rw [prod.toOverHom_lift, Hom.toOverHom_comp, Hom.toOverHom_comp, prod.toOverHom_fst,
    prod.toOverHom_snd, Category.assoc, Category.assoc, ← CartesianMonoidalCategory.comp_lift,
    CartesianMonoidalCategory.lift_fst_comp_snd_comp, Category.assoc]

/-- On underlying schemes, a tensor product of homomorphisms is the induced map of fibre products
over `Spec K`, up to the identifications of the fibre products with the product schemes. -/
@[simp]
lemma toSchemeHom_tensorHom {A B A' B' : AbelianVariety K} (f : A ⟶ A') (g : B ⟶ B') :
    Hom.toSchemeHom (f ⊗ₘ g) = eqToHom (tensorObj_toScheme A B) ≫
      pullback.map _ _ _ _ (Hom.toSchemeHom f) (Hom.toSchemeHom g) (𝟙 _)
        (by simp) (by simp) ≫
      eqToHom (tensorObj_toScheme A' B').symm := by
  simpa only [Over.comp_left, Over.eqToHom_left, Over.tensorHom_left] using
    congrArg Over.Hom.left (toOverHom_tensorHom f g)

/-- A morphism property of schemes that is stable under base change and composition and contains
the identities holds for a tensor product of homomorphisms if it holds for both factors. -/
lemma toSchemeHom_tensorHom_mem (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [P.IsMultiplicative] {A B A' B' : AbelianVariety K} {f : A ⟶ A'} {g : B ⟶ B'}
    (hf : P (Hom.toSchemeHom f)) (hg : P (Hom.toSchemeHom g)) :
    P (Hom.toSchemeHom (f ⊗ₘ g)) := by
  rw [toSchemeHom_tensorHom, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]
  exact MorphismProperty.pullbackMap hf hg (Over.w _).symm (Over.w _).symm

namespace prod

/-- The first projection from a product with a terminal second factor, such as a
zero-dimensional abelian variety, is an isomorphism. -/
lemma isIso_fst_of_isTerminal (A : AbelianVariety K) {B : AbelianVariety K} (hB : IsTerminal B) :
    IsIso (fst A B) :=
  (BinaryFan.isLimit_iff_isIso_fst hB (binaryFan A B)).mp ⟨binaryFanIsLimit A B⟩

/-- The second projection from a product with a terminal first factor, such as a
zero-dimensional abelian variety, is an isomorphism. -/
lemma isIso_snd_of_isTerminal {A : AbelianVariety K} (hA : IsTerminal A) (B : AbelianVariety K) :
    IsIso (snd A B) :=
  (BinaryFan.isLimit_iff_isIso_snd hA (binaryFan A B)).mp ⟨binaryFanIsLimit A B⟩

/-- The comparison homomorphism from the base change of a product of abelian varieties along a
field extension `L / K` to the product of the base changes, whose components are the base changes
of the two projections, is an isomorphism. -/
instance isIso_lift_baseChange_fst_baseChange_snd (A B : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] : IsIso (lift (Hom.baseChange (fst A B) L) (Hom.baseChange (snd A B) L)) := by
  -- On underlying group schemes the comparison is `prodComparison` for the pullback functor
  -- along `Spec L → Spec K`, which preserves limits.
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  have h : Hom.toOverHom (lift (Hom.baseChange (fst A B) L) (Hom.baseChange (snd A B) L)) =
      eqToHom (show ((prod A B).baseChange L).toOver = F.obj (A.toOver ⊗ B.toOver) by
          rw [baseChange_toOver, prod_toOver]) ≫
        CartesianMonoidalCategory.prodComparison F A.toOver B.toOver ≫
          eqToHom (show F.obj A.toOver ⊗ F.obj B.toOver =
            (prod (A.baseChange L) (B.baseChange L)).toOver by
              rw [prod_toOver, baseChange_toOver, baseChange_toOver]) := by
    -- Transport the projections along the identifications of the factors.
    have hA := (baseChange_toOver A L).symm
    have hB := (baseChange_toOver B L).symm
    have hf (h : F.obj A.toOver ⊗ F.obj B.toOver =
        (A.baseChange L).toOver ⊗ (B.baseChange L).toOver) :
        eqToHom h ≫ CartesianMonoidalCategory.fst _ _ =
          CartesianMonoidalCategory.fst _ _ ≫ eqToHom hA := by
      rw [← eqToHom_tensorHom_eqToHom hA hB, tensorHom_fst]
    have hs (h : F.obj A.toOver ⊗ F.obj B.toOver =
        (A.baseChange L).toOver ⊗ (B.baseChange L).toOver) :
        eqToHom h ≫ CartesianMonoidalCategory.snd _ _ =
          CartesianMonoidalCategory.snd _ _ ≫ eqToHom hB := by
      rw [← eqToHom_tensorHom_eqToHom hA hB, tensorHom_snd]
    rw [← cancel_mono (eqToHom (prod_toOver _ _))]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [-baseChange_toOver, F, Hom.toOverHom_baseChange, eqToHom_map, hf, hs]
  have : IsIso (Hom.toOverHom (lift (Hom.baseChange (fst A B) L) (Hom.baseChange (snd A B) L))) :=
    by rw [h]; infer_instance
  have : IsIso (Hom.toSchemeHom (lift (Hom.baseChange (fst A B) L)
      (Hom.baseChange (snd A B) L))) := (Over.forget _).map_isIso _
  exact isIso_of_isIso_toSchemeHom _

/-- The base change of a product of abelian varieties along a field extension `L / K` is the
product of the base changes. -/
def baseChangeIso (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (prod A B).baseChange L ≅ prod (A.baseChange L) (B.baseChange L) :=
  asIso (lift (Hom.baseChange (fst A B) L) (Hom.baseChange (snd A B) L))

/-- The first component of the base-change isomorphism of a product is the base change of the
first projection. -/
@[reassoc (attr := simp)]
lemma baseChangeIso_hom_fst (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (baseChangeIso A B L).hom ≫ fst (A.baseChange L) (B.baseChange L) =
      Hom.baseChange (fst A B) L := by
  rw [baseChangeIso, asIso_hom, lift_fst]

/-- The second component of the base-change isomorphism of a product is the base change of the
second projection. -/
@[reassoc (attr := simp)]
lemma baseChangeIso_hom_snd (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (baseChangeIso A B L).hom ≫ snd (A.baseChange L) (B.baseChange L) =
      Hom.baseChange (snd A B) L := by
  rw [baseChangeIso, asIso_hom, lift_snd]

/-- The inverse of the base-change isomorphism of a product, followed by the base change of the
first projection, is the first projection. -/
@[reassoc (attr := simp)]
lemma baseChangeIso_inv_fst (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (baseChangeIso A B L).inv ≫ Hom.baseChange (fst A B) L =
      fst (A.baseChange L) (B.baseChange L) := by
  rw [Iso.inv_comp_eq, baseChangeIso_hom_fst]

/-- The inverse of the base-change isomorphism of a product, followed by the base change of the
second projection, is the second projection. -/
@[reassoc (attr := simp)]
lemma baseChangeIso_inv_snd (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (baseChangeIso A B L).inv ≫ Hom.baseChange (snd A B) L =
      snd (A.baseChange L) (B.baseChange L) := by
  rw [Iso.inv_comp_eq, baseChangeIso_hom_snd]

/-- Under the base-change isomorphism of a product, the base change of a pairing is the pairing
of the base changes. -/
@[reassoc (attr := simp)]
lemma baseChange_lift_comp_baseChangeIso_hom {A B C : AbelianVariety K} (f : C ⟶ A) (g : C ⟶ B)
    (L : Type u) [Field L] [Algebra K L] :
    Hom.baseChange (lift f g) L ≫ (baseChangeIso A B L).hom =
      lift (Hom.baseChange f L) (Hom.baseChange g L) := by
  apply hom_ext <;> simp [← Hom.baseChange_comp]

section

open scoped Hom

/-- The identity of a product of two abelian varieties is the pointwise product of the
composites of the projections with the inclusions `x ↦ (x, 0)` and `y ↦ (0, y)`. This is the
binary analogue of `TauCeti.AlgebraicGeometry.AbelianVariety.finset_prod_π_comp_piι`. -/
lemma fst_comp_lift_mul_snd_comp_lift (A B : AbelianVariety K) :
    fst A B ≫ lift (𝟙 A) 1 * snd A B ≫ lift 1 (𝟙 B) = 𝟙 (prod A B) := by
  apply hom_ext <;> simp

/-- A homomorphism through a product splits as the pointwise product of its two passages through
the factors: `f ≫ g = (f ≫ fst) ≫ (x ↦ (x, 0)) ≫ g * (f ≫ snd) ≫ (y ↦ (0, y)) ≫ g`. -/
lemma comp_eq_mul {A B C D : AbelianVariety K} (f : C ⟶ prod A B) (g : prod A B ⟶ D) :
    f ≫ g = (f ≫ fst A B) ≫ lift (𝟙 A) 1 ≫ g * (f ≫ snd A B) ≫ lift 1 (𝟙 B) ≫ g := by
  conv_lhs => rw [← Category.id_comp g, ← fst_comp_lift_mul_snd_comp_lift]
  simp only [Hom.mul_comp, Hom.comp_mul, Category.assoc]

/-- A homomorphism into a product is the pointwise product of its two components, each followed
by the inclusion of its factor. -/
lemma eq_mul {A B C : AbelianVariety K} (f : C ⟶ prod A B) :
    f = (f ≫ fst A B) ≫ lift (𝟙 A) 1 * (f ≫ snd A B) ≫ lift 1 (𝟙 B) := by
  simpa using comp_eq_mul f (𝟙 _)

/-- The automorphism of `prod A A` that fixes the first coordinate and adds it to the second. -/
def shearMulRight (A : AbelianVariety K) : prod A A ≅ prod A A :=
  { hom := prod.lift (prod.fst A A) (prod.fst A A * prod.snd A A)
    inv := prod.lift (prod.fst A A) (prod.snd A A / prod.fst A A)
    hom_inv_id := prod.hom_ext
      (by simp only [prod.comp_lift, prod.lift_fst, Category.id_comp])
      (by simp only [prod.comp_lift, prod.lift_snd, prod.lift_fst, Hom.comp_div,
        mul_div_cancel_left, Category.id_comp])
    inv_hom_id := prod.hom_ext
      (by simp only [prod.comp_lift, prod.lift_fst, Category.id_comp])
      (by simp only [prod.comp_lift, prod.lift_snd, prod.lift_fst, Hom.comp_mul,
        mul_div_cancel, Category.id_comp]) }

/-- The addition shear preserves the first projection `prod.fst`. -/
@[reassoc (attr := simp)]
lemma shearMulRight_hom_fst (A : AbelianVariety K) :
    (shearMulRight A).hom ≫ prod.fst A A = prod.fst A A :=
  by simpa only [shearMulRight] using
    (prod.lift_fst (prod.fst A A) (prod.fst A A * prod.snd A A))

/-- The second projection of the addition shear is the pointwise sum of `prod.fst` and
`prod.snd`, written multiplicatively. -/
@[reassoc (attr := simp)]
lemma shearMulRight_hom_snd (A : AbelianVariety K) :
    (shearMulRight A).hom ≫ prod.snd A A = prod.fst A A * prod.snd A A :=
  by simpa only [shearMulRight] using
    (prod.lift_snd (prod.fst A A) (prod.fst A A * prod.snd A A))

/-- The inverse shear also preserves the first projection `prod.fst`. -/
@[reassoc (attr := simp)]
lemma shearMulRight_inv_fst (A : AbelianVariety K) :
    (shearMulRight A).inv ≫ prod.fst A A = prod.fst A A :=
  by simpa only [shearMulRight] using
    (prod.lift_fst (prod.fst A A) (prod.snd A A / prod.fst A A))

/-- The second projection of the inverse shear is the difference `z - x`, written as the
pointwise quotient of `prod.snd` by `prod.fst`. -/
@[reassoc (attr := simp)]
lemma shearMulRight_inv_snd (A : AbelianVariety K) :
    (shearMulRight A).inv ≫ prod.snd A A = prod.snd A A / prod.fst A A :=
  by simpa only [shearMulRight] using
    (prod.lift_snd (prod.fst A A) (prod.snd A A / prod.fst A A))

/-- The inverse shear takes a pair of homomorphisms `(x, z)` to `(x, z - x)`,
with subtraction written as pointwise division. -/
@[reassoc (attr := simp)]
lemma lift_comp_shearMulRight_inv {A X : AbelianVariety K} (x z : X ⟶ A) :
    prod.lift x z ≫ (shearMulRight A).inv = prod.lift x (z / x) := by
  apply prod.hom_ext <;> simp

/-- The addition shear takes a pair of homomorphisms `(x, y)` to `(x, x + y)`, with addition
written multiplicatively. -/
@[reassoc (attr := simp)]
lemma lift_comp_shearMulRight_hom {A X : AbelianVariety K} (x y : X ⟶ A) :
    prod.lift x y ≫ (shearMulRight A).hom = prod.lift x (x * y) := by
  apply prod.hom_ext <;> simp

end

end prod

/-- The categorical binary product has the sum of the dimensions of its factors. -/
@[simp]
lemma dim_prod' (A B : AbelianVariety K) : (A ⨯ B).dim = A.dim + B.dim := by
  have e : (A ⨯ B) ≅ prod A B :=
    (prod.binaryFanIsLimit A B).conePointUniqueUpToIso (limit.isLimit (pair A B)) |>.symm
  exact (dim_eq_of_iso e).trans (dim_prod A B)

/-- The dimension of a finite categorical product is the sum of the dimensions of its factors. -/
@[simp]
lemma dim_piObj {J : Type v} [Fintype J] (f : J → AbelianVariety K) :
    (∏ᶜ f).dim = ∑ j, (f j).dim := by
  have e : (∏ᶜ f) ≅ ∏ᶜ fun i : Fin (Fintype.card J) ↦ f ((Fintype.equivFin J).symm i) :=
    (Pi.reindex (Fintype.equivFin J).symm f).symm
  have h (n : ℕ) (g : Fin n → AbelianVariety K) :
      (∏ᶜ g).dim = ∑ i, (g i).dim := by
    induction n with
    | zero =>
      have ht : IsTerminal (∏ᶜ g) :=
        (isLimitEquivIsTerminalOfIsEmpty (AbelianVariety K) (limit.cone _)) (limit.isLimit _)
      rw [dim_eq_of_iso (ht.uniqueUpToIso (isTerminalTrivial K)), dim_trivial]
      simp
    | succ n ih =>
      have es : (∏ᶜ g) ≅ g 0 ⨯ ∏ᶜ fun i : Fin n ↦ g i.succ :=
        (CartesianMonoidalCategory.piFinSuccIso g) ≪≫
          (tensorLeftIsoProd (g 0)).app (∏ᶜ fun i : Fin n ↦ g i.succ)
      calc
        (∏ᶜ g).dim = (g 0).dim + (∏ᶜ fun i : Fin n ↦ g i.succ).dim :=
          (dim_eq_of_iso es).trans (dim_prod' _ _)
        _ = (g 0).dim + ∑ i : Fin n, (g i.succ).dim := by rw [ih]
        _ = ∑ i : Fin (n + 1), (g i).dim := (Fin.sum_univ_succ (fun i ↦ (g i).dim)).symm
  rw [dim_eq_of_iso e, h]
  exact Equiv.sum_comp (Fintype.equivFin J).symm (fun j ↦ (f j).dim)

/-- The categorical product of finitely many copies of `A` has dimension
`Nat.card J * A.dim`, including dimension zero for an empty index type. -/
@[simp]
lemma dim_piObj_const (A : AbelianVariety K) (J : Type v) [Finite J] :
    (∏ᶜ fun _ : J ↦ A).dim = Nat.card J * A.dim := by
  let := Fintype.ofFinite J
  rw [dim_piObj, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

/-! ### Inclusions of the factors of a finite product -/

section Inclusion

open scoped Hom

variable {J : Type v} [Finite J] [DecidableEq J] (f : J → AbelianVariety K)

/-- The inclusion of the `j`-th factor into the product `∏ᶜ f`: the identity on the `j`-th factor
and zero on the others. -/
def piι (j : J) : f j ⟶ ∏ᶜ f :=
  Pi.lift (Pi.mulSingle (M := fun k ↦ f j ⟶ f k) j (𝟙 (f j)))

/-- The component of the inclusion of the `j`-th factor at the `k`-th factor. -/
@[reassoc (attr := simp)]
lemma piι_π (j k : J) :
    piι f j ≫ Pi.π f k = Pi.mulSingle (M := fun k ↦ f j ⟶ f k) j (𝟙 (f j)) k :=
  Pi.lift_comp_π _ _

/-- The inclusion of a factor followed by the projection to the same factor is the identity. -/
@[reassoc]
lemma piι_π_self (j : J) : piι f j ≫ Pi.π f j = 𝟙 (f j) := by
  simp

/-- The inclusion of a factor followed by the projection to another factor is zero. -/
@[reassoc]
lemma piι_π_of_ne {j k : J} (h : j ≠ k) : piι f j ≫ Pi.π f k = 1 := by
  simp [Pi.mulSingle_eq_of_ne' h]

end Inclusion

section Total

open scoped Hom

variable {J : Type v} [Fintype J] [DecidableEq J] (f : J → AbelianVariety K)

/-- The composites of the projections with the inclusions of the factors multiply to the
identity of a finite product. -/
theorem finset_prod_π_comp_piι : ∏ j, Pi.π f j ≫ piι f j = 𝟙 (∏ᶜ f) := by
  refine Pi.hom_ext _ _ fun k ↦ ?_
  rw [finset_prod_comp, Finset.prod_eq_single k (fun j _ hjk ↦ ?_) (by simp)]
  · simp
  · simp [piι_π_of_ne f hjk]

/-- A homomorphism into a finite product is the product of its components followed by the
inclusions of the factors. -/
lemma finset_prod_comp_π_comp_piι {X : AbelianVariety K} (g : X ⟶ ∏ᶜ f) :
    ∏ j, g ≫ Pi.π f j ≫ piι f j = g := by
  rw [← comp_finset_prod, finset_prod_π_comp_piι, Category.comp_id]

/-- A homomorphism out of a finite product is the product of its restrictions to the factors,
precomposed with the projections. -/
lemma finset_prod_π_comp_piι_comp {Y : AbelianVariety K} (g : ∏ᶜ f ⟶ Y) :
    ∏ j, Pi.π f j ≫ piι f j ≫ g = g := by
  simp_rw [← Category.assoc]
  rw [← finset_prod_comp, finset_prod_π_comp_piι, Category.id_comp]

end Total

section Ext

variable {J : Type v} [Finite J] [DecidableEq J] (f : J → AbelianVariety K)

/-- A homomorphism out of a finite product of abelian varieties is determined by its
restrictions to the factors. -/
lemma piι_hom_ext {Y : AbelianVariety K} {g h : ∏ᶜ f ⟶ Y}
    (H : ∀ j, piι f j ≫ g = piι f j ≫ h) : g = h := by
  have := Fintype.ofFinite J
  rw [← finset_prod_π_comp_piι_comp f g, ← finset_prod_π_comp_piι_comp f h]
  simp_rw [H]

end Ext

/-! ### Homomorphisms between finite products as matrices of components -/

section Components

open scoped Hom

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (f : J → AbelianVariety K) (g : I → AbelianVariety K)

/-- A homomorphism between finite products of abelian varieties is the same as its matrix of
components: the `(i, j)` component is the homomorphism from the `j`-th factor of the source to
the `i`-th factor of the target. This is multiplicative for the pointwise group laws. -/
def piHomMulEquiv : (∏ᶜ f ⟶ ∏ᶜ g) ≃* (∀ i j, f j ⟶ g i) where
  toFun α i j := piι f j ≫ α ≫ Pi.π g i
  invFun m := ∏ i, ∏ j, Pi.π f j ≫ m i j ≫ piι g i
  left_inv α := by
    simp only [Category.assoc]
    simp_rw [finset_prod_π_comp_piι_comp f, finset_prod_comp_π_comp_piι]
  right_inv m := by
    ext i j : 2
    simp only [finset_prod_comp, comp_finset_prod, Category.assoc]
    rw [Finset.prod_eq_single i (fun i' _ hi ↦ Finset.prod_eq_one fun j' _ ↦ ?_) (by simp),
      Finset.prod_eq_single j (fun j' _ hj ↦ ?_) (by simp)]
    · simp
    · simp [piι_π_of_ne_assoc _ hj.symm]
    · simp [piι_π_of_ne _ hi]
  map_mul' α β := by
    ext i j : 2
    simp only [Pi.mul_apply, Hom.comp_mul, Hom.mul_comp]

/-- The `(i, j)` component of a homomorphism between finite products is its restriction to the
`j`-th factor followed by the projection to the `i`-th factor. -/
@[simp]
lemma piHomMulEquiv_apply (α : ∏ᶜ f ⟶ ∏ᶜ g) (i : I) (j : J) :
    piHomMulEquiv f g α i j = piι f j ≫ α ≫ Pi.π g i :=
  (rfl)

/-- The homomorphism between finite products with a given matrix of components: the product over
all `(i, j)` of the projection to the `j`-th factor, the component, and the inclusion of the
`i`-th factor. -/
@[simp]
lemma piHomMulEquiv_symm_apply (m : ∀ i j, f j ⟶ g i) :
    (piHomMulEquiv f g).symm m = ∏ i, ∏ j, Pi.π f j ≫ m i j ≫ piι g i :=
  (rfl)

end Components

end

end AbelianVariety

end AlgebraicGeometry

end TauCeti
