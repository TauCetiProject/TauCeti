/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.TensorPoints
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Corepresentable
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.VectorExtension
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.FactorSet
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.AlgebraicGroup.Product
import TauCeti.Algebra.AlgebraicGroup.VectorExtension.Splitting
import TauCeti.LinearAlgebra.SymmetricAlgebra.Projective
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# The vector extension of a regular two-cocycle

Let `Q` be an affine group over a commutative ring `R`, with coordinate Hopf algebra `D`, acting
linearly on the vector group `𝕍 = Spec (Sym P)` of a finite projective module `P` through a
comodule structure on the dual `P*` over `D`. The points of `𝕍` over a commutative `R`-algebra
`A` are `A ⊗[R] P*` (`TauCeti.AdditiveGroup.tensorPointsMulEquiv`).

An extension `1 → 𝕍 → E → Q → 1` inducing this action, with a regular section `s` of `E → Q`,
has a factor set: a regular two-cocycle `c` of `Q` with coefficients in `P*`
(`TauCeti.CommHopfAlgCat.IsShortExact.vectorFactorSet`), normalized when `s` preserves the
identity. This file proves the converse: **every normalized regular two-cocycle is the factor set
of an extension.** For `c` in `(P* ⊗[R] D) ⊗[R] D` closed for the Hochschild differential and
with `c(1, 1) = 0`, it constructs

* a commutative Hopf algebra `D.vectorExtension P c hc hc₁`, the coordinate algebra of an affine
  group `E_c`, whose underlying algebra is `Sym P ⊗[R] D`
  (`CommHopfAlgCat.vectorExtensionAlgEquiv`): as a scheme, `E_c = 𝕍 × Q`;
* an isomorphism between the group of `A`-points of `E_c` and the twisted product
  `(A ⊗[R] P*) ×_c Q(A)`, in which `(v, g) (w, h) = (v + g • w + c(g, h), g h)`
  (`CommHopfAlgCat.vectorExtensionPointsMulEquiv`, with the multiplication of the twisted product
  recorded in `TauCeti.Comodule.toAdd_pointFactorSet_mul_left`), natural in `A`;
* the projection `E_c → Q` and the inclusion `𝕍 → E_c`, as morphisms of Hopf algebras
  `CommHopfAlgCat.vectorExtensionRightHom` and `CommHopfAlgCat.vectorExtensionInl`, and the
  regular section `g ↦ (0, g)` of the projection (`CommHopfAlgCat.vectorExtensionSection`);

and proves that

* `1 → 𝕍 → E_c → Q → 1` is a short exact sequence of affine groups
  (`CommHopfAlgCat.isShortExact_vectorExtension`): the projection is faithfully flat, the
  inclusion is a closed immersion, and `𝕍` is the scheme-theoretic kernel;
* conjugation by `E_c` on `𝕍` is the given action of `Q` on `P*`
  (`CommHopfAlgCat.mul_mapDomain_vectorExtensionInl_mul_inv`);
* the section preserves the identity (`CommHopfAlgCat.counitAlgHom_comp_vectorExtensionSection`)
  and its factor set is `c` (`CommHopfAlgCat.vectorFactorSet_vectorExtension`).

`CommHopfAlgCat.exists_isShortExact_vectorFactorSet_eq` states the conclusion without reference
to the construction.

The Hopf algebra structure on `Sym P ⊗[R] D` is not written down. The twisted products of points
form a functor from commutative `R`-algebras to groups
(`TauCeti.Comodule.pointExtensionFunctor`), whose underlying set-valued functor is corepresented
by `Sym P ⊗[R] D`, and `TauCeti.CommHopfAlgCat.ofCorepresentableBy` transports the group laws.
Faithful flatness of the projection uses that `Sym P` is a projective, hence flat, module, and
that the projection has a section.

## Main declarations

* `CommHopfAlgCat.vectorExtension`: the coordinate Hopf algebra of the extension with factor
  set `c`.
* `CommHopfAlgCat.vectorExtensionAlgEquiv`: its underlying algebra is `Sym P ⊗[R] D`.
* `CommHopfAlgCat.vectorExtensionPointsMulEquiv`: its groups of points are the twisted products.
* `CommHopfAlgCat.vectorExtensionRightHom`, `CommHopfAlgCat.vectorExtensionInl` and
  `CommHopfAlgCat.vectorExtensionSection`: the projection, the kernel inclusion and the regular
  section.
* `CommHopfAlgCat.isShortExact_vectorExtension`: exactness.
* `CommHopfAlgCat.vectorFactorSet_vectorExtension`: **the factor set of the section is `c`.**
* `CommHopfAlgCat.exists_isShortExact_vectorFactorSet_eq`: every normalized regular two-cocycle
  is the factor set of a vector extension inducing the given action.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§15.9–15.10.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§4.14–4.16.
* G. McNinch, *Levi decompositions of a linear algebraic group*, Transform. Groups 15 (2010),
  §§2.2–2.3.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct TauCeti.Comodule

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R] (D : _root_.CommHopfAlgCat.{u} R)
  (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
  [Comodule R D (Module.Dual R P)]
  (c : (Module.Dual R P ⊗[R] D) ⊗[R] D)
  (hc : Comodule.hochschildDifferential R D (Module.Dual R P) 2 c = 0)
  (hc₁ : Comodule.pointTwoCochain (Module.Dual R P) (1 : WithConv (D →ₐ[R] R)).ofConv
    (1 : WithConv (D →ₐ[R] R)).ofConv c = 0)

/-- An algebra homomorphism from `Sym P ⊗[R] D` to `A` is a pair of a point of the vector group,
in tensor coordinates, and a point of the quotient: an element of the twisted product. -/
private noncomputable def vectorExtensionHomEquiv (A : CommAlgCat.{u} R) :
    (CommAlgCat.of R (SymmetricAlgebra R P ⊗[R] D) ⟶ A) ≃
      (Comodule.pointFactorSet (Module.Dual R P) c hc hc₁ A).Extension :=
  (HopfAlgebra.pointsHomEquiv (SymmetricAlgebra R P ⊗[R] D) A).trans <|
    (AffineGroup.Product.pointsMulEquiv (R := R) (H₁ := SymmetricAlgebra R P) (H₂ := D)
      (A := A)).toEquiv.trans <|
      (Equiv.prodCongr (AdditiveGroup.tensorPointsMulEquiv P A).symm.toEquiv
        (Equiv.refl _)).trans (FactorSet.Extension.equivProd _).symm

private theorem vectorExtensionHomEquiv_left (A : CommAlgCat.{u} R)
    (f : CommAlgCat.of R (SymmetricAlgebra R P ⊗[R] D) ⟶ A) :
    (vectorExtensionHomEquiv D P c hc hc₁ A f).left =
      (AdditiveGroup.tensorPointsMulEquiv P A).symm
        (toConv (f.hom.comp Algebra.TensorProduct.includeLeft)) := by
  simp [vectorExtensionHomEquiv]

private theorem vectorExtensionHomEquiv_right (A : CommAlgCat.{u} R)
    (f : CommAlgCat.of R (SymmetricAlgebra R P ⊗[R] D) ⟶ A) :
    (vectorExtensionHomEquiv D P c hc hc₁ A f).right =
      toConv (f.hom.comp Algebra.TensorProduct.includeRight) := by
  simp [vectorExtensionHomEquiv]

private theorem vectorExtensionHomEquiv_symm_apply (A : CommAlgCat.{u} R)
    (y : (Comodule.pointFactorSet (Module.Dual R P) c hc hc₁ A).Extension) :
    (vectorExtensionHomEquiv D P c hc hc₁ A).symm y =
      CommAlgCat.ofHom (Algebra.TensorProduct.productMap
        (AdditiveGroup.tensorPointsMulEquiv P A y.left).ofConv y.right.ofConv) := by
  rw [Equiv.symm_apply_eq]
  ext
  · rw [vectorExtensionHomEquiv_left, CommAlgCat.hom_ofHom,
      Algebra.TensorProduct.productMap_left, toConv_ofConv, MulEquiv.symm_apply_apply]
  · rw [vectorExtensionHomEquiv_right, CommAlgCat.hom_ofHom,
      Algebra.TensorProduct.productMap_right, toConv_ofConv]

/-- The underlying set-valued functor of the twisted products of points is corepresented by
`Sym P ⊗[R] D`. -/
private noncomputable def vectorExtensionCorepresentableBy :
    (Comodule.pointExtensionFunctor (Module.Dual R P) c hc hc₁ ⋙
      forget GrpCat.{u}).CorepresentableBy (CommAlgCat.of R (SymmetricAlgebra R P ⊗[R] D)) where
  homEquiv {A} := vectorExtensionHomEquiv D P c hc hc₁ A
  homEquiv_comp {A B} φ f := by
    refine (FactorSet.Extension.ext ?_ ?_ :
      vectorExtensionHomEquiv D P c hc hc₁ B (f ≫ φ) =
        Comodule.pointExtensionMap (Module.Dual R P) c hc hc₁ φ.hom
          (vectorExtensionHomEquiv D P c hc hc₁ A f))
    · apply Multiplicative.toAdd.injective
      rw [Comodule.toAdd_pointExtensionMap_left, vectorExtensionHomEquiv_left,
        vectorExtensionHomEquiv_left, ← AdditiveGroup.toAdd_tensorPointsMulEquiv_symm_mapValue,
        AlgHom.mapValue_apply, ofConv_toConv, CommAlgCat.hom_comp, AlgHom.comp_assoc]
    · rw [Comodule.pointExtensionMap_right, vectorExtensionHomEquiv_right,
        vectorExtensionHomEquiv_right, AlgHom.mapValue_apply, ofConv_toConv, CommAlgCat.hom_comp,
        AlgHom.comp_assoc]

/-- The coordinate Hopf algebra of the extension of the affine group of `D` by the vector group
of a finite projective module `P` with factor set a normalized regular two-cocycle `c`: the
algebra `Sym P ⊗[R] D`, with the Hopf algebra structure whose groups of points are the twisted
products `(A ⊗[R] P*) ×_c Q(A)` (`CommHopfAlgCat.vectorExtensionPointsMulEquiv`). The hypothesis
`hc` says that `c` is closed for the Hochschild differential of the comodule `P*`, and `hc₁`
that `c(1, 1) = 0`. -/
noncomputable def vectorExtension : CommHopfAlgCat.{u} R :=
  ofCorepresentableBy (Comodule.pointExtensionFunctor (Module.Dual R P) c hc hc₁)
    (vectorExtensionCorepresentableBy D P c hc hc₁)

/-- The underlying algebra of the coordinate Hopf algebra of a vector extension is
`Sym P ⊗[R] D`: as a scheme, the extension is the product of the vector group and the
quotient. -/
noncomputable def vectorExtensionAlgEquiv :
    D.vectorExtension P c hc hc₁ ≃ₐ[R] SymmetricAlgebra R P ⊗[R] D :=
  ofCorepresentableByAlgEquiv _ _

/-- The group of `A`-points of the vector extension with factor set `c` is the twisted product
`(A ⊗[R] P*) ×_c Q(A)` of `TauCeti.Comodule.pointFactorSet`. Its components are
`CommHopfAlgCat.vectorExtensionPointsMulEquiv_left` and
`CommHopfAlgCat.vectorExtensionPointsMulEquiv_right`. -/
noncomputable def vectorExtensionPointsMulEquiv (A : CommAlgCat.{u} R) :
    WithConv (D.vectorExtension P c hc hc₁ →ₐ[R] A) ≃*
      (Comodule.pointFactorSet (Module.Dual R P) c hc hc₁ A).Extension :=
  ofCorepresentableByPointsMulEquiv _ (vectorExtensionCorepresentableBy D P c hc hc₁) A

private theorem vectorExtensionPointsMulEquiv_apply (A : CommAlgCat.{u} R)
    (x : WithConv (D.vectorExtension P c hc hc₁ →ₐ[R] A)) :
    D.vectorExtensionPointsMulEquiv P c hc hc₁ A x =
      vectorExtensionHomEquiv D P c hc hc₁ A (CommAlgCat.ofHom
        (x.ofConv.comp (D.vectorExtensionAlgEquiv P c hc hc₁).symm.toAlgHom)) :=
  ofCorepresentableByPointsMulEquiv_apply _ (vectorExtensionCorepresentableBy D P c hc hc₁) A x

/-- The vector component of a point of the vector extension is its restriction to `Sym P`, in
tensor coordinates. -/
theorem vectorExtensionPointsMulEquiv_left (A : CommAlgCat.{u} R)
    (x : WithConv (D.vectorExtension P c hc hc₁ →ₐ[R] A)) :
    (D.vectorExtensionPointsMulEquiv P c hc hc₁ A x).left =
      (AdditiveGroup.tensorPointsMulEquiv P A).symm
        (toConv (x.ofConv.comp ((D.vectorExtensionAlgEquiv P c hc hc₁).symm.toAlgHom.comp
          Algebra.TensorProduct.includeLeft))) := by
  rw [vectorExtensionPointsMulEquiv_apply, vectorExtensionHomEquiv_left, CommAlgCat.hom_ofHom,
    AlgHom.comp_assoc]

/-- The component in the quotient of a point of the vector extension is its restriction
to `D`. -/
theorem vectorExtensionPointsMulEquiv_right (A : CommAlgCat.{u} R)
    (x : WithConv (D.vectorExtension P c hc hc₁ →ₐ[R] A)) :
    (D.vectorExtensionPointsMulEquiv P c hc hc₁ A x).right =
      toConv (x.ofConv.comp ((D.vectorExtensionAlgEquiv P c hc hc₁).symm.toAlgHom.comp
        Algebra.TensorProduct.includeRight)) := by
  rw [vectorExtensionPointsMulEquiv_apply, vectorExtensionHomEquiv_right, CommAlgCat.hom_ofHom,
    AlgHom.comp_assoc]

/-- The point of the vector extension with components `(v, g)` is the algebra homomorphism on
`Sym P ⊗[R] D` with restrictions `v` and `g`. -/
theorem ofConv_vectorExtensionPointsMulEquiv_symm_apply (A : CommAlgCat.{u} R)
    (y : (Comodule.pointFactorSet (Module.Dual R P) c hc hc₁ A).Extension) :
    ((D.vectorExtensionPointsMulEquiv P c hc hc₁ A).symm y).ofConv =
      (Algebra.TensorProduct.productMap
        (AdditiveGroup.tensorPointsMulEquiv P A y.left).ofConv y.right.ofConv).comp
          (D.vectorExtensionAlgEquiv P c hc hc₁).toAlgHom :=
  (ofConv_ofCorepresentableByPointsMulEquiv_symm_apply _
    (vectorExtensionCorepresentableBy D P c hc hc₁) A y).trans
      (congrArg (fun f ↦ f.hom.comp (D.vectorExtensionAlgEquiv P c hc hc₁).toAlgHom)
        (vectorExtensionHomEquiv_symm_apply D P c hc hc₁ A y))

/-- The identification of the points of the vector extension with the twisted products is
natural in the value algebra. -/
theorem pointExtensionMap_vectorExtensionPointsMulEquiv {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : WithConv (D.vectorExtension P c hc hc₁ →ₐ[R] A)) :
    Comodule.pointExtensionMap (Module.Dual R P) c hc hc₁ φ.hom
        (D.vectorExtensionPointsMulEquiv P c hc hc₁ A x) =
      D.vectorExtensionPointsMulEquiv P c hc hc₁ B (AlgHom.mapValue φ.hom x) :=
  map_ofCorepresentableByPointsMulEquiv _ (vectorExtensionCorepresentableBy D P c hc hc₁) φ x

/-- The inclusions of the vector group into the twisted products of points. -/
private noncomputable def vectorExtensionInlPointsMap :
    HopfAlgebra.pointsFunctor (R := R) (H := CommHopfAlgCat.of R (SymmetricAlgebra R P)) ⟶
      Comodule.pointExtensionFunctor (Module.Dual R P) c hc hc₁ where
  app A := GrpCat.ofHom ((FactorSet.inl _).comp
    (AdditiveGroup.tensorPointsMulEquiv P A).symm.toMonoidHom)
  naturality {A B} φ := by
    ext v
    have hv := HopfAlgebra.pointsFunctor_map_eq_mapValue
      (H := CommHopfAlgCat.of R (SymmetricAlgebra R P)) φ v
    have hw := congrArg Multiplicative.ofAdd
      (AdditiveGroup.toAdd_tensorPointsMulEquiv_symm_mapValue P A φ.hom v)
    rw [ofAdd_toAdd] at hw
    exact (congrArg (fun w ↦ FactorSet.inl (Comodule.pointFactorSet (Module.Dual R P) c hc hc₁ B)
        ((AdditiveGroup.tensorPointsMulEquiv P B).symm w)) hv).trans
      ((congrArg (FactorSet.inl _) hw).trans
        (Comodule.pointExtensionMap_inl (Module.Dual R P) c hc hc₁ φ.hom _).symm)

/-- The projections of the twisted products of points onto the points of the quotient. -/
private noncomputable def vectorExtensionRightHomPointsMap :
    Comodule.pointExtensionFunctor (Module.Dual R P) c hc hc₁ ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := D) where
  app A := GrpCat.ofHom (FactorSet.rightHom _)
  naturality {A B} φ := by
    ext x
    exact ((FactorSet.rightHom_apply _ _).trans
      (Comodule.pointExtensionMap_right (Module.Dual R P) c hc hc₁ φ.hom x)).trans
        ((HopfAlgebra.pointsFunctor_map_eq_mapValue (H := D) φ _).trans
          (congrArg _ (FactorSet.rightHom_apply _ x))).symm

/-- The projection of the vector extension onto the quotient, as a morphism of coordinate Hopf
algebras. On points it is the second projection of the twisted product
(`CommHopfAlgCat.mapDomain_vectorExtensionRightHom`). -/
noncomputable def vectorExtensionRightHom : D ⟶ D.vectorExtension P c hc hc₁ :=
  toOfCorepresentableBy (vectorExtensionRightHomPointsMap D P c hc hc₁)

/-- The inclusion of the vector group into the vector extension, as a morphism of coordinate
Hopf algebras. On points it is `v ↦ (v, 1)`
(`CommHopfAlgCat.vectorExtensionPointsMulEquiv_mapDomain_vectorExtensionInl`). -/
noncomputable def vectorExtensionInl :
    D.vectorExtension P c hc hc₁ ⟶ CommHopfAlgCat.of R (SymmetricAlgebra R P) :=
  fromOfCorepresentableBy (vectorExtensionInlPointsMap D P c hc hc₁)

/-- On points, the projection of the vector extension is the second projection of the twisted
product. -/
theorem mapDomain_vectorExtensionRightHom (A : CommAlgCat.{u} R)
    (x : WithConv (D.vectorExtension P c hc hc₁ →ₐ[R] A)) :
    BialgHom.mapDomain (D.vectorExtensionRightHom P c hc hc₁).hom x =
      (D.vectorExtensionPointsMulEquiv P c hc hc₁ A x).right :=
  (mapDomain_toOfCorepresentableBy (vectorExtensionRightHomPointsMap D P c hc hc₁) A x).trans
    (FactorSet.rightHom_apply _ _)

/-- On points, the inclusion of the vector group into the vector extension is `v ↦ (v, 1)`. -/
theorem vectorExtensionPointsMulEquiv_mapDomain_vectorExtensionInl (A : CommAlgCat.{u} R)
    (v : WithConv (SymmetricAlgebra R P →ₐ[R] A)) :
    D.vectorExtensionPointsMulEquiv P c hc hc₁ A
        (BialgHom.mapDomain (D.vectorExtensionInl P c hc hc₁).hom v) =
      FactorSet.inl _ ((AdditiveGroup.tensorPointsMulEquiv P A).symm v) :=
  ofCorepresentableByPointsMulEquiv_mapDomain_fromOfCorepresentableBy
    (vectorExtensionInlPointsMap D P c hc hc₁) A v

/-- On coordinate algebras, the projection of the vector extension is the inclusion of `D` as
the second tensor factor. -/
theorem vectorExtensionRightHom_hom :
    ((D.vectorExtensionRightHom P c hc hc₁).hom : D →ₐ[R] D.vectorExtension P c hc hc₁) =
      (D.vectorExtensionAlgEquiv P c hc hc₁).symm.toAlgHom.comp
        Algebra.TensorProduct.includeRight := by
  have h := congrArg ofConv (D.mapDomain_vectorExtensionRightHom P c hc hc₁
    (CommAlgCat.of R (D.vectorExtension P c hc hc₁)) (toConv (AlgHom.id R _)))
  rwa [BialgHom.mapDomain_apply, vectorExtensionPointsMulEquiv_right, ofConv_toConv,
    ofConv_toConv, ofConv_toConv, AlgHom.id_comp, AlgHom.id_comp] at h

/-- On coordinate algebras, the inclusion of the vector group evaluates the second tensor
factor at the identity of the quotient. -/
theorem vectorExtensionInl_hom :
    ((D.vectorExtensionInl P c hc hc₁).hom :
        D.vectorExtension P c hc hc₁ →ₐ[R] SymmetricAlgebra R P) =
      (Algebra.TensorProduct.productMap (AlgHom.id R (SymmetricAlgebra R P))
        ((Algebra.ofId R (SymmetricAlgebra R P)).comp (Bialgebra.counitAlgHom R D))).comp
          (D.vectorExtensionAlgEquiv P c hc hc₁).toAlgHom := by
  have h := D.vectorExtensionPointsMulEquiv_mapDomain_vectorExtensionInl P c hc hc₁
    (CommAlgCat.of R (SymmetricAlgebra R P)) (toConv (AlgHom.id R _))
  rw [← MulEquiv.eq_symm_apply] at h
  have h' := congrArg ofConv h
  rwa [BialgHom.mapDomain_apply, ofConv_toConv, ofConv_toConv, AlgHom.id_comp,
    ofConv_vectorExtensionPointsMulEquiv_symm_apply, FactorSet.inl_left, FactorSet.inl_right,
    MulEquiv.apply_symm_apply, ofConv_toConv] at h'

/-- The regular section `g ↦ (0, g)` of the projection of the vector extension, as a
homomorphism of coordinate algebras: it evaluates the first tensor factor at the origin of the
vector group. It is not a morphism of Hopf algebras unless `c` vanishes. -/
noncomputable def vectorExtensionSection : D.vectorExtension P c hc hc₁ →ₐ[R] D :=
  (Algebra.TensorProduct.productMap
    ((Algebra.ofId R D).comp (Bialgebra.counitAlgHom R (SymmetricAlgebra R P)))
      (AlgHom.id R D)).comp (D.vectorExtensionAlgEquiv P c hc hc₁).toAlgHom

/-- The regular section is a section of the projection. -/
theorem vectorExtensionSection_comp_vectorExtensionRightHom :
    (D.vectorExtensionSection P c hc hc₁).comp
        (D.vectorExtensionRightHom P c hc hc₁).hom.toAlgHom = AlgHom.id R D := by
  rw [vectorExtensionRightHom_hom, vectorExtensionSection, AlgHom.comp_assoc,
    ← AlgHom.comp_assoc _ _ Algebra.TensorProduct.includeRight, AlgEquiv.comp_symm,
    AlgHom.id_comp, Algebra.TensorProduct.productMap_right]

/-- On points, the regular section is the canonical section `g ↦ (1, g)` of the twisted
product. -/
theorem vectorExtensionPointsMulEquiv_toConv_comp_vectorExtensionSection (A : CommAlgCat.{u} R)
    (g : WithConv (D →ₐ[R] A)) :
    D.vectorExtensionPointsMulEquiv P c hc hc₁ A
        (toConv (g.ofConv.comp (D.vectorExtensionSection P c hc hc₁))) =
      (Comodule.pointFactorSet (Module.Dual R P) c hc hc₁ A).canonicalSection g := by
  rw [FactorSet.canonicalSection_apply]
  refine FactorSet.Extension.ext ?_ ?_
  · rw [vectorExtensionPointsMulEquiv_left, MulEquiv.symm_apply_eq, map_one, ofConv_toConv,
      vectorExtensionSection, AlgHom.comp_assoc, AlgHom.comp_assoc,
      ← AlgHom.comp_assoc _ _ Algebra.TensorProduct.includeLeft, AlgEquiv.comp_symm,
      AlgHom.id_comp, Algebra.TensorProduct.productMap_left, AlgHom.convOne_def]
    exact congrArg toConv (AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.commutes])
  · rw [vectorExtensionPointsMulEquiv_right, ofConv_toConv,
      vectorExtensionSection, AlgHom.comp_assoc, AlgHom.comp_assoc,
      ← AlgHom.comp_assoc _ _ Algebra.TensorProduct.includeRight, AlgEquiv.comp_symm,
      AlgHom.id_comp, Algebra.TensorProduct.productMap_right, AlgHom.comp_id, toConv_ofConv]

/-- The projection of a vector extension onto the quotient is faithfully flat: it is flat
because `Sym P` is a projective module, and it has a section. -/
theorem faithfullyFlat_vectorExtensionRightHom :
    (D.vectorExtensionRightHom P c hc hc₁).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  have hflat : (Algebra.TensorProduct.includeRight :
      D →ₐ[R] SymmetricAlgebra R P ⊗[R] D).toRingHom.Flat := by
    have h : (Algebra.TensorProduct.includeRight :
        D →ₐ[R] SymmetricAlgebra R P ⊗[R] D).toRingHom =
          (Algebra.TensorProduct.comm R D (SymmetricAlgebra R P)).toRingEquiv.toRingHom.comp
            (algebraMap D (D ⊗[R] SymmetricAlgebra R P)) := by
      ext x
      simp
    rw [h]
    exact .comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
      (.of_bijective (Algebra.TensorProduct.comm R D (SymmetricAlgebra R P)).bijective)
  refine RingHom.FaithfullyFlat.of_flat_of_comp_eq_id
    (g := (D.vectorExtensionSection P c hc hc₁).toRingHom) ?_
    (congrArg AlgHom.toRingHom
      (D.vectorExtensionSection_comp_vectorExtensionRightHom P c hc hc₁))
  rw [vectorExtensionRightHom_hom]
  exact hflat.comp (.of_bijective (D.vectorExtensionAlgEquiv P c hc hc₁).symm.bijective)

/-- The inclusion of the vector group into a vector extension is a closed immersion. -/
theorem surjective_vectorExtensionInl :
    Function.Surjective (D.vectorExtensionInl P c hc hc₁).hom := by
  intro y
  refine ⟨(D.vectorExtensionAlgEquiv P c hc hc₁).symm (y ⊗ₜ 1), ?_⟩
  have h := AlgHom.congr_fun (D.vectorExtensionInl_hom P c hc hc₁)
    ((D.vectorExtensionAlgEquiv P c hc hc₁).symm (y ⊗ₜ 1))
  simpa using h

/-- The vector group is the scheme-theoretic kernel of the projection of a vector extension:
the ideal cutting it out is generated by the augmentation ideal of the quotient. -/
theorem ker_vectorExtensionInl :
    RingHom.ker (D.vectorExtensionInl P c hc hc₁).hom.toAlgHom.toRingHom =
      (TauCeti.CommHopfAlgCat.kernelHopfIdeal (D.vectorExtensionRightHom P c hc hc₁)).toIdeal := by
  have hε : Function.Surjective (Bialgebra.counitAlgHom R D) := fun r ↦
    ⟨algebraMap R D r, AlgHom.commutes _ r⟩
  let e : D.vectorExtension P c hc hc₁ ≃+* SymmetricAlgebra R P ⊗[R] D :=
    (D.vectorExtensionAlgEquiv P c hc hc₁).toRingEquiv
  have hmap : Ideal.map ((D.vectorExtensionRightHom P c hc hc₁).hom : D →+* _)
      (RingHom.ker (Bialgebra.counitAlgHom R D : D →+* R)) =
        Ideal.comap (e : D.vectorExtension P c hc hc₁ →+* SymmetricAlgebra R P ⊗[R] D)
          (Ideal.map Algebra.TensorProduct.includeRightRingHom
            (RingHom.ker (Bialgebra.counitAlgHom R D : D →+* R))) := by
    rw [← Ideal.map_symm, Ideal.map_map]
    congr 1
    ext x
    exact AlgHom.congr_fun (D.vectorExtensionRightHom_hom P c hc hc₁) x
  rw [TauCeti.CommHopfAlgCat.kernelHopfIdeal_toIdeal, HopfIdeal.augmentation_toIdeal, hmap,
    ← Algebra.TensorProduct.lTensor_ker (A := SymmetricAlgebra R P) _ hε]
  ext x
  rw [RingHom.mem_ker, Ideal.mem_comap, RingHom.mem_ker]
  have hπ : Algebra.TensorProduct.productMap (AlgHom.id R (SymmetricAlgebra R P))
      ((Algebra.ofId R (SymmetricAlgebra R P)).comp (Bialgebra.counitAlgHom R D)) =
        (Algebra.TensorProduct.rid R R (SymmetricAlgebra R P)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id R (SymmetricAlgebra R P))
            (Bialgebra.counitAlgHom R D)) :=
    Algebra.TensorProduct.ext' fun a d ↦ by
      simp [Algebra.ofId_apply, Algebra.smul_def, mul_comm]
  have h := (AlgHom.congr_fun (D.vectorExtensionInl_hom P c hc hc₁) x).trans
    (AlgHom.congr_fun (congrArg (AlgHom.comp · _) hπ) x)
  exact (iff_of_eq (congrArg (· = 0) h)).trans
    (map_eq_zero_iff _ (Algebra.TensorProduct.rid R R (SymmetricAlgebra R P)).injective)

/-- **The vector extension of a normalized regular two-cocycle is an extension**: the vector
group, the group `E_c` and the quotient form a short exact sequence of affine groups. -/
theorem isShortExact_vectorExtension :
    IsShortExact (D.vectorExtensionRightHom P c hc hc₁)
      (D.vectorExtensionInl P c hc hc₁) where
  faithfullyFlat := D.faithfullyFlat_vectorExtensionRightHom P c hc hc₁
  surjective := D.surjective_vectorExtensionInl P c hc hc₁
  ker_eq := D.ker_vectorExtensionInl P c hc hc₁

/-- The kernel inclusion of the extension of point groups of a vector extension is the
inclusion `v ↦ (v, 1)` of the twisted product. -/
theorem vectorExtensionPointsMulEquiv_vectorPointsExtension_inl (A : CommAlgCat.{u} R)
    (x : Multiplicative (A ⊗[R] Module.Dual R P)) :
    D.vectorExtensionPointsMulEquiv P c hc hc₁ A
        (((D.isShortExact_vectorExtension P c hc hc₁).vectorPointsExtension
          (D.vectorExtensionSection P c hc hc₁)
          (D.vectorExtensionSection_comp_vectorExtensionRightHom P c hc hc₁) A).inl x) =
      FactorSet.inl _ x := by
  rw [TauCeti.CommHopfAlgCat.IsShortExact.vectorPointsExtension_inl,
    vectorExtensionPointsMulEquiv_mapDomain_vectorExtensionInl, MulEquiv.symm_apply_apply]

/-- The section of the extension of point groups of a vector extension is the canonical
section `g ↦ (1, g)` of the twisted product. -/
theorem vectorExtensionPointsMulEquiv_vectorPointsSection (A : CommAlgCat.{u} R)
    (g : WithConv (D →ₐ[R] A)) :
    D.vectorExtensionPointsMulEquiv P c hc hc₁ A
        ((D.isShortExact_vectorExtension P c hc hc₁).vectorPointsSection
          (D.vectorExtensionSection P c hc hc₁)
          (D.vectorExtensionSection_comp_vectorExtensionRightHom P c hc hc₁) A g) =
      (Comodule.pointFactorSet (Module.Dual R P) c hc hc₁ A).canonicalSection g := by
  rw [TauCeti.CommHopfAlgCat.IsShortExact.vectorPointsSection_apply,
    vectorExtensionPointsMulEquiv_toConv_comp_vectorExtensionSection]

/-- On every pair of algebra-valued points, the factor set of the regular section of the vector
extension of `c` is the value of `c`. -/
theorem factorSetFun_vectorPointsSection_vectorExtension (A : CommAlgCat.{u} R)
    (g j : WithConv (D →ₐ[R] A)) :
    GroupExtension.factorSetFun
        ((D.isShortExact_vectorExtension P c hc hc₁).vectorPointsSection
          (D.vectorExtensionSection P c hc hc₁)
          (D.vectorExtensionSection_comp_vectorExtensionRightHom P c hc hc₁) A) (g, j) =
      Multiplicative.ofAdd (Comodule.pointTwoCochain (Module.Dual R P) g.ofConv j.ofConv c) := by
  apply ((D.isShortExact_vectorExtension P c hc hc₁).vectorPointsExtension
    (D.vectorExtensionSection P c hc hc₁)
    (D.vectorExtensionSection_comp_vectorExtensionRightHom P c hc hc₁) A).inl_injective
  apply (D.vectorExtensionPointsMulEquiv P c hc hc₁ A).injective
  rw [GroupExtension.inl_factorSetFun, map_mul, map_mul, map_inv,
    vectorExtensionPointsMulEquiv_vectorPointsSection,
    vectorExtensionPointsMulEquiv_vectorPointsSection,
    vectorExtensionPointsMulEquiv_vectorPointsSection,
    vectorExtensionPointsMulEquiv_vectorPointsExtension_inl, FactorSet.canonicalSection_mul,
    mul_inv_cancel_right]
  exact congrArg _ (Multiplicative.toAdd.injective
    (Comodule.toAdd_pointFactorSet_apply (Module.Dual R P) c hc hc₁ A (g, j)))

/-- **The factor set of the vector extension of `c` is `c`**: the regular factor set
`TauCeti.CommHopfAlgCat.IsShortExact.vectorFactorSet` of the regular section
`CommHopfAlgCat.vectorExtensionSection` is the two-cocycle the extension was built from. -/
theorem vectorFactorSet_vectorExtension :
    (D.isShortExact_vectorExtension P c hc hc₁).vectorFactorSet
        (D.vectorExtensionSection P c hc hc₁)
        (D.vectorExtensionSection_comp_vectorExtensionRightHom P c hc hc₁) = c := by
  apply Comodule.pointTwoCochain_include_injective (Module.Dual R P)
  have h := (D.isShortExact_vectorExtension P c hc hc₁).pointTwoCochain_vectorFactorSet
    (D.vectorExtensionSection P c hc hc₁)
    (D.vectorExtensionSection_comp_vectorExtensionRightHom P c hc hc₁)
    (CommAlgCat.of R (D ⊗[R] D))
    (toConv (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := D) (B := D)))
    (toConv (Algebra.TensorProduct.includeRight (R := R) (A := D) (B := D)))
  rw [factorSetFun_vectorPointsSection_vectorExtension] at h
  exact h

/-- **Conjugation in the vector extension is the given linear action**: conjugating a point `x`
of the vector group by a point `e` of the vector extension gives the image of `x` under the
action on `P*` of the image of `e` in the quotient. -/
theorem mul_mapDomain_vectorExtensionInl_mul_inv (A : CommAlgCat.{u} R)
    (e : WithConv (D.vectorExtension P c hc hc₁ →ₐ[R] A)) (x : A ⊗[R] Module.Dual R P) :
    e * BialgHom.mapDomain (D.vectorExtensionInl P c hc hc₁).hom
        (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd x)) * e⁻¹ =
      BialgHom.mapDomain (D.vectorExtensionInl P c hc hc₁).hom
        (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd
          (Comodule.endOfPoint (Module.Dual R P)
            (BialgHom.mapDomain (D.vectorExtensionRightHom P c hc hc₁).hom e).ofConv x))) := by
  apply (D.vectorExtensionPointsMulEquiv P c hc hc₁ A).injective
  rw [map_mul, map_mul, map_inv, vectorExtensionPointsMulEquiv_mapDomain_vectorExtensionInl,
    vectorExtensionPointsMulEquiv_mapDomain_vectorExtensionInl, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply, FactorSet.mul_inl, mul_inv_cancel_right,
    mapDomain_vectorExtensionRightHom, Comodule.points_smul_def, toAdd_ofAdd]

/-- Conjugation by a point of the vector extension acts on the vector group as the image of the
point in the quotient acts on `P*` through the given comodule structure. This is the hypothesis
on the conjugation action of
`TauCeti.CommHopfAlgCat.IsShortExact.hochschildDifferential_vectorFactorSet`. -/
theorem conjAct_vectorPointsExtension_vectorExtension (A : CommAlgCat.{u} R)
    (e : WithConv (D.vectorExtension P c hc hc₁ →ₐ[R] A)) (x : A ⊗[R] Module.Dual R P) :
    ((D.isShortExact_vectorExtension P c hc hc₁).vectorPointsExtension
        (D.vectorExtensionSection P c hc hc₁)
        (D.vectorExtensionSection_comp_vectorExtensionRightHom P c hc hc₁) A).conjAct e
          (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (Comodule.endOfPoint (Module.Dual R P)
        (((D.isShortExact_vectorExtension P c hc hc₁).vectorPointsExtension
          (D.vectorExtensionSection P c hc hc₁)
          (D.vectorExtensionSection_comp_vectorExtensionRightHom P c hc hc₁) A).rightHom
            e).ofConv x) :=
  (D.isShortExact_vectorExtension P c hc hc₁).conjAct_vectorPointsExtension
    (D.mul_mapDomain_vectorExtensionInl_mul_inv P c hc hc₁) _ _ A e x

/-- The regular section of the vector extension preserves the identity. -/
theorem counitAlgHom_comp_vectorExtensionSection :
    (Bialgebra.counitAlgHom R D).comp (D.vectorExtensionSection P c hc hc₁) =
      Bialgebra.counitAlgHom R (D.vectorExtension P c hc hc₁) := by
  have h := D.vectorExtensionPointsMulEquiv_toConv_comp_vectorExtensionSection P c hc hc₁
    (CommAlgCat.of R R) 1
  rw [FactorSet.canonicalSection_one, ← map_one (D.vectorExtensionPointsMulEquiv P c hc hc₁ _),
    (D.vectorExtensionPointsMulEquiv P c hc hc₁ _).injective.eq_iff] at h
  have h' := congrArg ofConv h
  rwa [ofConv_toConv, AlgHom.convOne_def, AlgHom.convOne_def, ofConv_toConv, ofConv_toConv,
    Algebra.ofId_self, AlgHom.id_comp, AlgHom.id_comp] at h'

include hc hc₁ in
/-- **Every normalized regular two-cocycle is the factor set of a vector extension.** Let the
affine group of `D` act on the vector group of a finite projective module `P` through a comodule
structure on `P*`, and let `c` be a regular two-cochain with coefficients in `P*` that is closed
for the Hochschild differential and satisfies `c(1, 1) = 0`. Then there are an extension of the
affine group of `D` by the vector group and a regular section `s` preserving the identity such
that conjugation induces the given action and the factor set of `s` is `c`.

Conversely, the factor set of such a section is closed
(`TauCeti.CommHopfAlgCat.IsShortExact.hochschildDifferential_vectorFactorSet`) and normalized
(`TauCeti.CommHopfAlgCat.IsShortExact.pointTwoCochain_vectorFactorSet_one_left`). -/
theorem exists_isShortExact_vectorFactorSet_eq :
    ∃ (E : CommHopfAlgCat.{u} R) (p : D ⟶ E)
      (i : E ⟶ CommHopfAlgCat.of R (SymmetricAlgebra R P)) (h : IsShortExact p i)
      (s : E →ₐ[R] D) (hs : s.comp p.hom.toAlgHom = AlgHom.id R D),
      (Bialgebra.counitAlgHom R D).comp s = Bialgebra.counitAlgHom R E ∧
      (∀ (A : CommAlgCat.{u} R) (e : WithConv (E →ₐ[R] A)) (x : A ⊗[R] Module.Dual R P),
        (h.vectorPointsExtension s hs A).conjAct e (Multiplicative.ofAdd x) =
          Multiplicative.ofAdd (Comodule.endOfPoint (Module.Dual R P)
            ((h.vectorPointsExtension s hs A).rightHom e).ofConv x)) ∧
      h.vectorFactorSet s hs = c :=
  ⟨D.vectorExtension P c hc hc₁, D.vectorExtensionRightHom P c hc hc₁,
    D.vectorExtensionInl P c hc hc₁, D.isShortExact_vectorExtension P c hc hc₁,
    D.vectorExtensionSection P c hc hc₁,
    D.vectorExtensionSection_comp_vectorExtensionRightHom P c hc hc₁,
    D.counitAlgHom_comp_vectorExtensionSection P c hc hc₁,
    D.conjAct_vectorPointsExtension_vectorExtension P c hc hc₁,
    D.vectorFactorSet_vectorExtension P c hc hc₁⟩

end CommHopfAlgCat
