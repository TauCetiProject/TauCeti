/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.NatCard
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

The automorphism `prod.shearMulRight` of the self-product sends `(x, y)` to `(x, x + y)`,
with inverse `(x, z) ↦ (x, z - x)`. It uses `prod.lift` and the pointwise group law on
homomorphisms from `MorphismGroup`.

For a finite family of abelian varieties, `TauCeti.AlgebraicGeometry.AbelianVariety.dim_piObj`
computes the dimension of the categorical product as the sum of the dimensions of its factors.
It uses `CategoryTheory.CartesianMonoidalCategory.piFinSuccIso` and the terminality of the trivial
abelian variety. The power formula `TauCeti.AlgebraicGeometry.AbelianVariety.dim_piObj_const`
specializes the sum to a constant family.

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

private def binaryFan (A B : AbelianVariety K) : BinaryFan A B :=
  BinaryFan.mk (fst A B) (snd A B)

private def binaryFanIsLimit (A B : AbelianVariety K) :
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

end

end AbelianVariety

end AlgebraicGeometry

end TauCeti
