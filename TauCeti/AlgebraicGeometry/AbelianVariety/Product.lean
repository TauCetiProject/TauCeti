/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Iso
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.AlgebraicGeometry.AbelianVariety.Trivial
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Pi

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

Homomorphisms act componentwise on products (`TauCeti.AlgebraicGeometry.AbelianVariety.prod.map`),
and on underlying group schemes this is the induced map of fibre products
(`TauCeti.AlgebraicGeometry.AbelianVariety.prod.toOverHom_map`). The product with its projections
is a limit cone (`prod.binaryFanIsLimit`), and Mathlib's `BinaryFan` API applied to it shows that
products are associative up to the isomorphism `prod.assoc`, symmetric up to `prod.braid`, and that
a factor of dimension zero (more generally, a terminal one) can be dropped
(`prod.isIso_fst_of_isTerminal`, `prod.isIso_snd_of_isTerminal`). The base change of a product
along a field extension is the product of the base changes (`prod.baseChangeIso`), since the
pullback functor preserves binary products.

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

private lemma isProper_tensor (A B : AbelianVariety K) :
    IsProper (A.toOver ⊗ B.toOver).hom := by
  rw [Over.tensorObj_hom]
  exact MorphismProperty.comp_mem @IsProper _ _
    (inferInstanceAs (IsProper (pullback.fst A.toOver.hom B.toOver.hom)))
    (inferInstanceAs (IsProper A.toOver.hom))

private lemma geometricallyIntegral_tensor (A B : AbelianVariety K) :
    GeometricallyIntegral (A.toOver ⊗ B.toOver).hom := by
  rw [geometricallyIntegral_iff]
  intro L _ x Z fst snd h
  rw [Over.tensorObj_hom] at h
  let e :=
    ((h.isoIsPullback _ _ (.of_hasPullback _ _)) ≪≫
      (pullbackRightPullbackFstIso A.toOver.hom x
        (pullback.fst A.toOver.hom B.toOver.hom)).symm).symm
  exact IsIntegral.of_isIso e.hom

/-- The product of two abelian varieties over `K`. Its underlying scheme is their fibre product
over `Spec K`, and its group law is componentwise. -/
def prod (A B : AbelianVariety K) : AbelianVariety K :=
  letI := isProper_tensor A B
  letI := geometricallyIntegral_tensor A B
  ofGeometricallyIntegral (A.toOver ⊗ B.toOver)

/-- The group scheme underlying a product is the fibre product group scheme. -/
@[simp]
lemma prod_toOver (A B : AbelianVariety K) : (prod A B).toOver = A.toOver ⊗ B.toOver := by
  let := isProper_tensor A B
  let := geometricallyIntegral_tensor A B
  exact ofGeometricallyIntegral_toOver _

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
  let := isProper_tensor A B
  let := geometricallyIntegral_tensor A B
  unfold prod
  exact ofGeometricallyIntegral_one _

/-- The multiplication on a product is componentwise multiplication. -/
@[simp]
lemma prod_mul (A B : AbelianVariety K) :
    μ[(prod A B).toOver] ≫ eqToHom (prod_toOver A B) =
      (eqToHom (prod_toOver A B) ⊗ₘ eqToHom (prod_toOver A B)) ≫
        μ[A.toOver ⊗ B.toOver] := by
  let := isProper_tensor A B
  let := geometricallyIntegral_tensor A B
  unfold prod
  exact ofGeometricallyIntegral_mul _

/-- Inversion on a product is componentwise inversion. -/
@[simp]
lemma prod_inv (A B : AbelianVariety K) :
    ι[(prod A B).toOver] ≫ eqToHom (prod_toOver A B) =
      eqToHom (prod_toOver A B) ≫ ι[A.toOver ⊗ B.toOver] := by
  let := isProper_tensor A B
  let := geometricallyIntegral_tensor A B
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
@[simp]
lemma lift_fst {A B C : AbelianVariety K} (f : C ⟶ A) (g : C ⟶ B) :
    lift f g ≫ fst A B = f := by
  apply Hom.toOverHom_injective
  rw [Hom.toOverHom_comp, toOverHom_lift, toOverHom_fst]
  simp only [← Category.assoc]
  simp

/-- The second projection of a pairing is its second component. -/
@[simp]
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

/-- Homomorphisms into a product are determined by their two projections. -/
@[ext]
lemma hom_ext {A B C : AbelianVariety K} {f g : C ⟶ prod A B} (hfst : f ≫ fst A B = g ≫ fst A B)
    (hsnd : f ≫ snd A B = g ≫ snd A B) : f = g := by
  apply Hom.toOverHom_injective
  rw [← cancel_mono (eqToHom (prod_toOver A B))]
  apply CartesianMonoidalCategory.hom_ext
  · have h := congrArg Hom.toOverHom hfst
    simpa only [Hom.toOverHom_comp, toOverHom_fst, ← Category.assoc] using h
  · have h := congrArg Hom.toOverHom hsnd
    simpa only [Hom.toOverHom_comp, toOverHom_snd, ← Category.assoc] using h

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
constructions (braiding, associator, dropping a terminal factor) apply to it. -/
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

/-- The product of two homomorphisms, acting componentwise. -/
def map {A B A' B' : AbelianVariety K} (f : A ⟶ A') (g : B ⟶ B') : prod A B ⟶ prod A' B' :=
  lift (fst A B ≫ f) (snd A B ≫ g)

/-- The first component of a product of homomorphisms. -/
@[reassoc (attr := simp)]
lemma map_fst {A B A' B' : AbelianVariety K} (f : A ⟶ A') (g : B ⟶ B') :
    map f g ≫ fst A' B' = fst A B ≫ f :=
  lift_fst _ _

/-- The second component of a product of homomorphisms. -/
@[reassoc (attr := simp)]
lemma map_snd {A B A' B' : AbelianVariety K} (f : A ⟶ A') (g : B ⟶ B') :
    map f g ≫ snd A' B' = snd A B ≫ g :=
  lift_snd _ _

/-- The product of two identities is the identity. -/
@[simp]
lemma map_id (A B : AbelianVariety K) : map (𝟙 A) (𝟙 B) = 𝟙 (prod A B) := by
  apply hom_ext <;> simp

/-- Products of homomorphisms compose componentwise. -/
@[reassoc]
lemma map_comp {A B A' B' A'' B'' : AbelianVariety K} (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'')
    (g' : B' ⟶ B'') : map (f ≫ f') (g ≫ g') = map f g ≫ map f' g' := by
  apply hom_ext <;> simp

/-- Composing a pair of homomorphisms with a product of homomorphisms acts componentwise. -/
@[reassoc (attr := simp)]
lemma lift_map {A B A' B' C : AbelianVariety K} (a : C ⟶ A) (b : C ⟶ B) (f : A ⟶ A')
    (g : B ⟶ B') : lift a b ≫ map f g = lift (a ≫ f) (b ≫ g) := by
  rw [map, comp_lift, ← Category.assoc, lift_fst, ← Category.assoc, lift_snd]

/-- The morphism over `Spec K` underlying a product of homomorphisms is the tensor product of the
underlying morphisms of group schemes, that is, the induced map of fibre products. -/
lemma toOverHom_map {A B A' B' : AbelianVariety K} (f : A ⟶ A') (g : B ⟶ B') :
    Hom.toOverHom (map f g) = eqToHom (prod_toOver A B) ≫
      (Hom.toOverHom f ⊗ₘ Hom.toOverHom g) ≫ eqToHom (prod_toOver A' B').symm := by
  rw [map, toOverHom_lift, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [CartesianMonoidalCategory.lift_fst, Hom.toOverHom_comp, toOverHom_fst,
      Category.assoc, tensorHom_fst]
  · simp only [CartesianMonoidalCategory.lift_snd, Hom.toOverHom_comp, toOverHom_snd,
      Category.assoc, tensorHom_snd]

/-- The associativity isomorphism `(A × B) × C ≅ A × (B × C)` of products of abelian
varieties, the associator of the limit cones `prod.binaryFanIsLimit`. -/
def assoc (A B C : AbelianVariety K) : prod (prod A B) C ≅ prod A (prod B C) :=
  BinaryFan.associator (binaryFanIsLimit A B) (binaryFanIsLimit B C)
    (binaryFanIsLimit (prod A B) C) (binaryFanIsLimit A (prod B C))

/-- The first component of the associativity isomorphism. -/
@[reassoc (attr := simp)]
lemma assoc_hom_fst (A B C : AbelianVariety K) :
    (assoc A B C).hom ≫ fst A (prod B C) = fst (prod A B) C ≫ fst A B :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (⟨.left⟩ : Discrete WalkingPair)

/-- The second component of the associativity isomorphism. -/
@[reassoc (attr := simp)]
lemma assoc_hom_snd (A B C : AbelianVariety K) :
    (assoc A B C).hom ≫ snd A (prod B C) = lift (fst (prod A B) C ≫ snd A B) (snd (prod A B) C) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (⟨.right⟩ : Discrete WalkingPair)

/-- The first component of the inverse of the associativity isomorphism. -/
@[reassoc (attr := simp)]
lemma assoc_inv_fst (A B C : AbelianVariety K) :
    (assoc A B C).inv ≫ fst (prod A B) C =
      lift (fst A (prod B C)) (snd A (prod B C) ≫ fst B C) := by
  rw [Iso.inv_comp_eq]
  apply hom_ext <;> simp

/-- The second component of the inverse of the associativity isomorphism. -/
@[reassoc (attr := simp)]
lemma assoc_inv_snd (A B C : AbelianVariety K) :
    (assoc A B C).inv ≫ snd (prod A B) C = snd A (prod B C) ≫ snd B C := by
  rw [Iso.inv_comp_eq]
  simp

/-- The isomorphism `A × B ≅ B × A` exchanging the factors, the braiding of the limit cones
`prod.binaryFanIsLimit`. -/
def braid (A B : AbelianVariety K) : prod A B ≅ prod B A :=
  BinaryFan.braiding (binaryFanIsLimit A B) (binaryFanIsLimit B A)

/-- The first component of the exchange of factors is the second projection. -/
@[reassoc (attr := simp)]
lemma braid_hom_fst (A B : AbelianVariety K) : (braid A B).hom ≫ fst B A = snd A B :=
  BinaryFan.braiding_hom_fst _ _

/-- The second component of the exchange of factors is the first projection. -/
@[reassoc (attr := simp)]
lemma braid_hom_snd (A B : AbelianVariety K) : (braid A B).hom ≫ snd B A = fst A B :=
  BinaryFan.braiding_hom_snd _ _

/-- The first component of the inverse exchange of factors is the second projection. -/
@[reassoc (attr := simp)]
lemma braid_inv_fst (A B : AbelianVariety K) : (braid A B).inv ≫ fst A B = snd B A :=
  BinaryFan.braiding_inv_fst _ _

/-- The second component of the inverse exchange of factors is the first projection. -/
@[reassoc (attr := simp)]
lemma braid_inv_snd (A B : AbelianVariety K) : (braid A B).inv ≫ snd A B = fst B A :=
  BinaryFan.braiding_inv_snd _ _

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
    have key (X Y : Over (Spec (.of L))) (hX : F.obj A.toOver = X) (hY : F.obj B.toOver = Y)
        (h : F.obj A.toOver ⊗ F.obj B.toOver = X ⊗ Y) :
        eqToHom h ≫ CartesianMonoidalCategory.fst X Y =
          CartesianMonoidalCategory.fst _ _ ≫ eqToHom hX ∧
        eqToHom h ≫ CartesianMonoidalCategory.snd X Y =
          CartesianMonoidalCategory.snd _ _ ≫ eqToHom hY := by
      subst hX hY
      simp
    have hf := fun h ↦ (key _ _ (baseChange_toOver A L).symm (baseChange_toOver B L).symm h).1
    have hs := fun h ↦ (key _ _ (baseChange_toOver A L).symm (baseChange_toOver B L).symm h).2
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

section

open scoped Hom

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

/-- The concrete product supplies the categorical binary product of abelian varieties. -/
instance hasBinaryProduct (A B : AbelianVariety K) : HasBinaryProduct A B :=
  HasLimit.mk ⟨prod.binaryFan A B, prod.binaryFanIsLimit A B⟩

/-- Abelian varieties over a field have categorical binary products. -/
instance hasBinaryProducts : HasBinaryProducts (AbelianVariety K) :=
  hasBinaryProducts_of_hasLimit_pair (AbelianVariety K)

/-- Abelian varieties over a field have all finite products. -/
instance hasFiniteProducts : HasFiniteProducts (AbelianVariety K) :=
  CategoryTheory.hasFiniteProducts_of_has_binary_and_terminal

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
      let : CartesianMonoidalCategory (AbelianVariety K) := .ofHasFiniteProducts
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
