/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Abelian
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Homogeneous
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.MonoidAlgebra
public import TauCeti.CategoryTheory.Monoidal.Bimod
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.FDRep.TensorProduct

/-!
# Regular graded group-algebra bimodules

For a finite group `G` and a field `k`, let `A = k[G]` be the regular algebra object in the
trivially twisted category `VecTwisted k G 1`. This file constructs `A`, its homogeneous basis,
and the internal `A`-`A` bimodule reconstructed from a finite-dimensional representation of `G`.
The other modules of this directory build on it: the neutral-component equivalence between
`A`-`A` bimodules and finite-dimensional representations (`Equivalence`), its strong monoidal
comparison for the native relative tensor product (`Monoidal`), the one-sided regular-module
equivalences (`OneSided`), and the DSPS comparison and the characteristic-two example
(`Applications`).

No semisimplicity assumption is used, so the construction also applies when the characteristic
divides the order of `G`.

## References

* C. Douglas, C. Schommer-Pries, N. Snyder, *The balanced tensor product of module categories*,
  Example 3.6 and Remarks 3.5, 3.7.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Examples 9.7.2 and 9.7.4.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonObj
open CategoryTheory.GradedObject

universe u

namespace TauCeti.VecTwisted.RegularBimoduleRepresentations

variable (k G : Type u) [Field k] [Group G] [Finite G] [DecidableEq G]

section Extensionality

variable {k G} {W X Y Z : VecTwisted k G 1}

omit [Finite G] in
/-- Two maps out of `(W ⊗ X) ⊗ Y` agree if they agree on all nested homogeneous tensors. -/
theorem tensorTensor_hom_ext {f f' : (W ⊗ X) ⊗ Y ⟶ Z}
    (h : ∀ (i j l p n : Additive G) (hij : i + j = p) (hpl : p + l = n)
      (w : W.obj i) (x : X.obj j) (y : Y.obj l),
      (f.hom n).hom (tmul (W ⊗ X) Y hpl (tmul W X hij w x) y) =
        (f'.hom n).hom (tmul (W ⊗ X) Y hpl (tmul W X hij w x) y)) : f = f' := by
  apply tensor_hom_ext
  intro p l n hpl wx y
  let a : (W ⊗ X).obj p →ₗ[k] Z.obj n :=
    (f.hom n).hom.comp ((tmul (W ⊗ X) Y hpl).flip y)
  let b : (W ⊗ X).obj p →ₗ[k] Z.obj n :=
    (f'.hom n).hom.comp ((tmul (W ⊗ X) Y hpl).flip y)
  change a wx = b wx
  exact LinearMap.congr_fun (linearMap_ext_tmul fun i j hij w x ↦ h i j l p n hij hpl w x y) wx

omit [Finite G] in
/-- Two maps out of `W ⊗ (X ⊗ Y)` agree if they agree on all nested homogeneous tensors. -/
theorem tensorTensorRight_hom_ext {f f' : (W ⊗ (X ⊗ Y)) ⟶ Z}
    (h : ∀ (i j l q n : Additive G) (hjl : j + l = q) (hiq : i + q = n)
      (w : W.obj i) (x : X.obj j) (y : Y.obj l),
      (f.hom n).hom (tmul W (X ⊗ Y) hiq w (tmul X Y hjl x y)) =
        (f'.hom n).hom (tmul W (X ⊗ Y) hiq w (tmul X Y hjl x y))) : f = f' := by
  apply tensor_hom_ext
  intro i q n hiq w xy
  let a : (X ⊗ Y).obj q →ₗ[k] Z.obj n :=
    (f.hom n).hom.comp (tmul W (X ⊗ Y) hiq w)
  let b : (X ⊗ Y).obj q →ₗ[k] Z.obj n :=
    (f'.hom n).hom.comp (tmul W (X ⊗ Y) hiq w)
  change a xy = b xy
  exact LinearMap.congr_fun (linearMap_ext_tmul fun j l hjl x y ↦ h i j l q n hjl hiq w x y) xy

end Extensionality

/-- The identity homomorphism used to grade the full group algebra by `G`. -/
abbrev regularGrading : Additive G →+ Additive G := AddMonoidHom.id _

/-- The constant-one gauge from the trivial cocycle to its pullback along the identity. -/
@[expose]
def regularGauge : GradedObject.TwistingCocycle.Gauge
    (1 : GradedObject.TwistingCocycle (Additive G) k)
    ((1 : GradedObject.TwistingCocycle (Additive G) k).comap (regularGrading G)) where
  u _ _ := 1
  u_zero_left _ := rfl
  u_zero_right _ := rfl
  coherence _ _ _ := by simp

/-- The regular full group algebra `A = k[G]` in trivially twisted graded vector spaces. -/
abbrev regularAlgebra : Mon (VecTwisted k G 1) :=
  monMonoidAlgebra (regularGauge k G)

@[simp]
lemma regularAlgebra_obj : (regularAlgebra k G).X.obj =
    monoidAlgebraObj (R := k) (regularGrading G) :=
  rfl

/-- The unique basis index of the regular algebra in degree `g`. -/
@[expose]
def regularIndex (g : Additive G) : {h : Additive G // regularGrading G h = g} :=
  ⟨g, rfl⟩

/-- The homogeneous regular basis vector `e_g`. -/
@[expose]
def regularBasis (g : Additive G) :
    monoidAlgebraObj (R := k) (regularGrading G) g :=
  Finsupp.single (regularIndex G g) 1

/-- The coefficient of the unique regular basis vector in degree `g`. -/
@[expose]
def regularCoefficient (g : Additive G) :
    monoidAlgebraObj (R := k) (regularGrading G) g →ₗ[k] k :=
  FunLike.evalLinearMap k
    ({h : Additive G // regularGrading G h = g} →₀ k) (regularIndex G g)

omit [Finite G] [DecidableEq G] in
@[simp]
lemma regularCoefficient_regularBasis (g : Additive G) :
    regularCoefficient k G g (regularBasis k G g) = 1 := by
  simp [regularCoefficient, regularBasis]

omit [Finite G] [DecidableEq G] in
/-- Every vector in a homogeneous component of the regular algebra is its unique coefficient
times the basis vector of that component. -/
lemma eq_regularCoefficient_smul_regularBasis (g : Additive G)
    (x : monoidAlgebraObj (R := k) (regularGrading G) g) :
    x = regularCoefficient k G g x • regularBasis k G g := by
  classical
  apply Finsupp.ext
  intro i
  have hi : i = regularIndex G g := Subtype.ext i.property
  subst i
  simp [regularCoefficient, regularBasis]

omit [Finite G] [DecidableEq G] in
/-- A linear map out of a homogeneous component of the regular algebra is determined by the
unique regular basis vector. -/
lemma regularLinearMap_ext {M : Type u} [AddCommGroup M] [Module k M] (g : Additive G)
    {f f' : monoidAlgebraObj (R := k) (regularGrading G) g →ₗ[k] M}
    (h : f (regularBasis k G g) = f' (regularBasis k G g)) : f = f' := by
  apply LinearMap.ext
  intro x
  rw [eq_regularCoefficient_smul_regularBasis k G g x]
  simp [h]

/-- Two maps out of `(A ⊗ A) ⊗ Y` agree if they agree when both regular-algebra
inputs are their canonical homogeneous basis vectors. -/
theorem regularRegularTensor_hom_ext {Y Z : VecTwisted k G 1}
    {f f' : ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) ⊗ Y ⟶ Z}
    (h : ∀ (i j l p n : Additive G) (hij : i + j = p) (hpl : p + l = n)
      (y : Y.obj l),
      (f.hom n).hom (tmul ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) Y hpl
        (tmul (regularAlgebra k G).X (regularAlgebra k G).X hij
          (regularBasis k G i) (regularBasis k G j)) y) =
      (f'.hom n).hom (tmul ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) Y hpl
        (tmul (regularAlgebra k G).X (regularAlgebra k G).X hij
          (regularBasis k G i) (regularBasis k G j)) y)) : f = f' := by
  refine tensorTensor_hom_ext fun i j l p n hij hpl x y z ↦ ?_
  let fx : (regularAlgebra k G).X.obj i →ₗ[k] Z.obj n :=
    (f.hom n).hom.comp (((tmul ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) Y hpl).flip z).comp
      ((tmul (regularAlgebra k G).X (regularAlgebra k G).X hij).flip y))
  let fx' : (regularAlgebra k G).X.obj i →ₗ[k] Z.obj n :=
    (f'.hom n).hom.comp
      (((tmul ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) Y hpl).flip z).comp
        ((tmul (regularAlgebra k G).X (regularAlgebra k G).X hij).flip y))
  change fx x = fx' x
  apply LinearMap.congr_fun (regularLinearMap_ext k G i ?_) x
  let fy : (regularAlgebra k G).X.obj j →ₗ[k] Z.obj n :=
    (f.hom n).hom.comp (((tmul ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) Y hpl).flip z).comp
      (tmul (regularAlgebra k G).X (regularAlgebra k G).X hij (regularBasis k G i)))
  let fy' : (regularAlgebra k G).X.obj j →ₗ[k] Z.obj n :=
    (f'.hom n).hom.comp
      (((tmul ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) Y hpl).flip z).comp
        (tmul (regularAlgebra k G).X (regularAlgebra k G).X hij (regularBasis k G i)))
  change fy y = fy' y
  apply LinearMap.congr_fun (regularLinearMap_ext k G j ?_) y
  exact h i j l p n hij hpl z

/-- Two maps out of `Y ⊗ (A ⊗ A)` agree if they agree on the two canonical
homogeneous regular-algebra basis vectors. -/
theorem tensorRegularRegular_hom_ext {Y Z : VecTwisted k G 1}
    {f f' : Y ⊗ ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) ⟶ Z}
    (h : ∀ (i j l q n : Additive G) (hjl : j + l = q) (hiq : i + q = n)
      (y : Y.obj i),
      (f.hom n).hom (tmul Y ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) hiq y
        (tmul (regularAlgebra k G).X (regularAlgebra k G).X hjl
          (regularBasis k G j) (regularBasis k G l))) =
      (f'.hom n).hom (tmul Y ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) hiq y
        (tmul (regularAlgebra k G).X (regularAlgebra k G).X hjl
          (regularBasis k G j) (regularBasis k G l)))) : f = f' := by
  refine tensorTensorRight_hom_ext fun i j l q n hjl hiq y x z ↦ ?_
  let fx : (regularAlgebra k G).X.obj j →ₗ[k] Z.obj n :=
    (f.hom n).hom.comp ((tmul Y ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) hiq y).comp
      ((tmul (regularAlgebra k G).X (regularAlgebra k G).X hjl).flip z))
  let fx' : (regularAlgebra k G).X.obj j →ₗ[k] Z.obj n :=
    (f'.hom n).hom.comp ((tmul Y ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) hiq y).comp
      ((tmul (regularAlgebra k G).X (regularAlgebra k G).X hjl).flip z))
  change fx x = fx' x
  apply LinearMap.congr_fun (regularLinearMap_ext k G j ?_) x
  let fz : (regularAlgebra k G).X.obj l →ₗ[k] Z.obj n :=
    (f.hom n).hom.comp ((tmul Y ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) hiq y).comp
      (tmul (regularAlgebra k G).X (regularAlgebra k G).X hjl (regularBasis k G j)))
  let fz' : (regularAlgebra k G).X.obj l →ₗ[k] Z.obj n :=
    (f'.hom n).hom.comp ((tmul Y ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) hiq y).comp
      (tmul (regularAlgebra k G).X (regularAlgebra k G).X hjl (regularBasis k G j)))
  change fz z = fz' z
  apply LinearMap.congr_fun (regularLinearMap_ext k G l ?_) z
  exact h i j l q n hjl hiq y

/-- Two maps out of `Y ⊗ A` agree if they agree on the canonical homogeneous
regular-algebra basis vector. -/
theorem tensorRegular_hom_ext {Y Z : VecTwisted k G 1}
    {f f' : Y ⊗ (regularAlgebra k G).X ⟶ Z}
    (h : ∀ (i j n : Additive G) (hij : i + j = n) (y : Y.obj i),
      (f.hom n).hom (tmul Y (regularAlgebra k G).X hij y (regularBasis k G j)) =
      (f'.hom n).hom (tmul Y (regularAlgebra k G).X hij y (regularBasis k G j))) :
    f = f' := by
  refine tensor_hom_ext fun i j n hij y x ↦ ?_
  let fx : (regularAlgebra k G).X.obj j →ₗ[k] Z.obj n :=
    (f.hom n).hom.comp (tmul Y (regularAlgebra k G).X hij y)
  let fx' : (regularAlgebra k G).X.obj j →ₗ[k] Z.obj n :=
    (f'.hom n).hom.comp (tmul Y (regularAlgebra k G).X hij y)
  change fx x = fx' x
  apply LinearMap.congr_fun (regularLinearMap_ext k G j ?_) x
  exact h i j n hij y

/-- Two maps out of `(A ⊗ Y) ⊗ A` agree if they agree on both canonical
homogeneous regular-algebra basis vectors. -/
theorem regularTensorRegular_hom_ext {Y Z : VecTwisted k G 1}
    {f f' : ((regularAlgebra k G).X ⊗ Y) ⊗ (regularAlgebra k G).X ⟶ Z}
    (h : ∀ (i j l p n : Additive G) (hij : i + j = p) (hpl : p + l = n)
      (y : Y.obj j),
      (f.hom n).hom (tmul ((regularAlgebra k G).X ⊗ Y) (regularAlgebra k G).X hpl
        (tmul (regularAlgebra k G).X Y hij (regularBasis k G i) y)
          (regularBasis k G l)) =
      (f'.hom n).hom (tmul ((regularAlgebra k G).X ⊗ Y) (regularAlgebra k G).X hpl
        (tmul (regularAlgebra k G).X Y hij (regularBasis k G i) y)
          (regularBasis k G l))) : f = f' := by
  refine tensorTensor_hom_ext fun i j l p n hij hpl x y z ↦ ?_
  let fx : (regularAlgebra k G).X.obj i →ₗ[k] Z.obj n :=
    (f.hom n).hom.comp (((tmul ((regularAlgebra k G).X ⊗ Y) (regularAlgebra k G).X hpl).flip z).comp
      ((tmul (regularAlgebra k G).X Y hij).flip y))
  let fx' : (regularAlgebra k G).X.obj i →ₗ[k] Z.obj n :=
    (f'.hom n).hom.comp
      (((tmul ((regularAlgebra k G).X ⊗ Y) (regularAlgebra k G).X hpl).flip z).comp
        ((tmul (regularAlgebra k G).X Y hij).flip y))
  change fx x = fx' x
  apply LinearMap.congr_fun (regularLinearMap_ext k G i ?_) x
  let fz : (regularAlgebra k G).X.obj l →ₗ[k] Z.obj n :=
    (f.hom n).hom.comp
      (tmul ((regularAlgebra k G).X ⊗ Y) (regularAlgebra k G).X hpl
        (tmul (regularAlgebra k G).X Y hij (regularBasis k G i) y))
  let fz' : (regularAlgebra k G).X.obj l →ₗ[k] Z.obj n :=
    (f'.hom n).hom.comp
      (tmul ((regularAlgebra k G).X ⊗ Y) (regularAlgebra k G).X hpl
        (tmul (regularAlgebra k G).X Y hij (regularBasis k G i) y))
  change fz z = fz' z
  apply LinearMap.congr_fun (regularLinearMap_ext k G l ?_) z
  exact h i j l p n hij hpl y

omit [Finite G] [DecidableEq G] in
/-- Multiplication in the regular algebra follows the group law on homogeneous basis vectors. -/
@[simp]
lemma monoidAlgebraMul_regularBasis (g h : Additive G) :
    (monoidAlgebraMul (regularGauge k G) g h).hom
      (TensorProduct.tmul k (regularBasis k G g) (regularBasis k G h)) =
        regularBasis k G (g + h) := by
  simpa [regularGauge, regularBasis, regularIndex, regularGrading] using
    monoidAlgebraMul_single_tmul_single (regularGauge k G)
      (regularIndex G g) (regularIndex G h) (1 : k) (1 : k)

@[simp]
lemma regularAlgebraMul_hom_tmul_regularBasis (g h : Additive G) :
    (μ[(regularAlgebra k G).X].hom (g + h)).hom
      (tmul (regularAlgebra k G).X (regularAlgebra k G).X rfl
        (regularBasis k G g) (regularBasis k G h)) = regularBasis k G (g + h) := by
  rewrite (config := { transparency := .default }) [tmul_def]
  have hμ :
      Monoidal.ιTensorObj (regularAlgebra k G).X.obj (regularAlgebra k G).X.obj
          g h (g + h) rfl ≫ μ[(regularAlgebra k G).X].hom (g + h) =
        monoidAlgebraMul (regularGauge k G) g h := by
    simpa only [regularAlgebra_obj, eqToHom_refl, Category.comp_id] using
      (ιTensorObj_mul_monMonoidAlgebra (regularGauge k G) g h (g + h) rfl)
  have hμ' := congrArg
    (fun f ↦ f.hom (TensorProduct.tmul k (regularBasis k G g) (regularBasis k G h))) hμ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hμ'
  exact hμ'.trans (monoidAlgebraMul_regularBasis k G g h)

/-- The unit of the regular algebra is the degree-zero basis vector, with the scalar read through
the degree-zero component of the tensor unit. -/
@[simp]
lemma one_regularAlgebra_apply
    (r : (𝟙_ (VecTwisted k G 1)).obj 0) :
    (η[(regularAlgebra k G).X].hom 0).hom r =
      unitCoeff r • regularBasis k G 0 := by
  rw [one_monMonoidAlgebra_zero]
  change (monoidAlgebraOne (regularGrading G)).hom
      ((Monoidal.tensorUnit₀ (I := Additive G) (C := ModuleCat.{u} k)).hom.hom r) = _
  have hr :
      (Monoidal.tensorUnit₀ (I := Additive G) (C := ModuleCat.{u} k)).hom.hom r =
        unitCoeff r :=
    rfl
  rw [monoidAlgebraOne_apply, hr]
  simp [regularBasis]

omit [Finite G] [DecidableEq G] in
@[simp]
lemma regularGauge_u (g h : Additive G) : (regularGauge k G).u g h = 1 :=
  by simp [regularGauge]

section RepresentationObject

variable {k G}

/-- The constant graded module with one copy of the carrier of `U` in every degree. -/
abbrev representationGradedObject (U : FDRep k G) :
    TwistedGradedObject (1 : GradedObject.TwistingCocycle (Additive G) k)
      (ModuleCat.{u} k) :=
  fun _ ↦ ModuleCat.of k U

/-- The constant graded carrier associated to a finite-dimensional representation. -/
abbrev representationObject (U : FDRep k G) : VecTwisted k G 1 where
  obj := representationGradedObject U
  property := by
    rw [objects_iff]
    refine ⟨(CategoryTheory.GradedObject.hasFiniteSupport_iff_finite _).2
        (Set.toFinite (support (representationGradedObject U))),
      fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

omit [DecidableEq G] in
@[simp]
lemma representationObject_obj (U : FDRep k G) (g : Additive G) :
    (representationObject U).obj g = ModuleCat.of k U :=
  rfl

/-- A morphism of finite-dimensional representations, copied into every homogeneous degree. -/
@[expose]
def representationObjectMap {U V : FDRep k G} (f : U ⟶ V) :
    representationObject U ⟶ representationObject V :=
  ObjectProperty.homMk fun _ ↦ ModuleCat.ofHom f.hom.hom.hom

omit [DecidableEq G] in
@[simp]
lemma representationObjectMap_hom {U V : FDRep k G} (f : U ⟶ V) (g : Additive G) :
    (representationObjectMap f).hom g = ModuleCat.ofHom f.hom.hom.hom :=
  rfl

omit [DecidableEq G] in
@[simp]
lemma representationObjectMap_id (U : FDRep k G) :
    representationObjectMap (𝟙 U) = 𝟙 (representationObject U) :=
  by
    apply ObjectProperty.hom_ext
    apply CategoryTheory.GradedObject.hom_ext
    intro g
    rfl

omit [DecidableEq G] in
@[simp]
lemma representationObjectMap_comp {U V W : FDRep k G} (f : U ⟶ V) (g : V ⟶ W) :
    representationObjectMap (f ≫ g) = representationObjectMap f ≫ representationObjectMap g :=
  by
    apply ObjectProperty.hom_ext
    apply CategoryTheory.GradedObject.hom_ext
    intro i
    rfl

/-- The homogeneous left action: `e_g ⊗ u ↦ ρ(g)u`. -/
@[expose]
def representationActLeftHomogeneous (U : FDRep k G) (g _h : Additive G) :
    monoidAlgebraObj (R := k) (regularGrading G) g ⊗ ModuleCat.of k U ⟶
      ModuleCat.of k U :=
  (ModuleCat.ofHom (regularCoefficient k G g) ⊗ₘ ModuleCat.ofHom (U.ρ g.toMul)) ≫
    (λ_ (ModuleCat.of k U)).hom

/-- The homogeneous right action: `u ⊗ e_g ↦ u`. -/
@[expose]
def representationActRightHomogeneous (U : FDRep k G) (_g h : Additive G) :
    ModuleCat.of k U ⊗ monoidAlgebraObj (R := k) (regularGrading G) h ⟶
      ModuleCat.of k U :=
  (ModuleCat.ofHom (LinearMap.id : U →ₗ[k] U) ⊗ₘ
      ModuleCat.ofHom (regularCoefficient k G h)) ≫
    (ρ_ (ModuleCat.of k U)).hom

/-- The left regular-algebra action assembled from the homogeneous maps
`e_g ⊗ u ↦ ρ(g)u`. -/
@[expose]
def representationActLeft (U : FDRep k G) :
    (regularAlgebra k G).X ⊗ representationObject U ⟶ representationObject U :=
  ObjectProperty.homMk fun _ ↦ Monoidal.tensorObjDesc fun g h _ ↦
    representationActLeftHomogeneous U g h

/-- The right regular-algebra action assembled from the homogeneous maps
`u ⊗ e_g ↦ u`. -/
@[expose]
def representationActRight (U : FDRep k G) :
    representationObject U ⊗ (regularAlgebra k G).X ⟶ representationObject U :=
  ObjectProperty.homMk fun _ ↦ Monoidal.tensorObjDesc fun g h _ ↦
    representationActRightHomogeneous U g h

/-- The assembled left action restricts to its defining map on every homogeneous summand. -/
@[reassoc (attr := simp)]
lemma ιTensorObj_representationActLeft (U : FDRep k G) (g h n : Additive G)
    (hgh : g + h = n) :
    Monoidal.ιTensorObj (regularAlgebra k G).X.obj (representationObject U).obj g h n hgh ≫
        (representationActLeft U).hom n = representationActLeftHomogeneous U g h :=
  by
    change Monoidal.ιTensorObj _ _ g h n hgh ≫
      Monoidal.tensorObjDesc (fun i j _ ↦ representationActLeftHomogeneous U i j) = _
    exact Monoidal.ι_tensorObjDesc _ _ _ _

/-- The assembled right action restricts to its defining map on every homogeneous summand. -/
@[reassoc (attr := simp)]
lemma ιTensorObj_representationActRight (U : FDRep k G) (g h n : Additive G)
    (hgh : g + h = n) :
    Monoidal.ιTensorObj (representationObject U).obj (regularAlgebra k G).X.obj g h n hgh ≫
        (representationActRight U).hom n = representationActRightHomogeneous U g h :=
  by
    change Monoidal.ιTensorObj _ _ g h n hgh ≫
      Monoidal.tensorObjDesc (fun i j _ ↦ representationActRightHomogeneous U i j) = _
    exact Monoidal.ι_tensorObjDesc _ _ _ _

omit [Finite G] [DecidableEq G] in
@[simp]
lemma representationActLeftHomogeneous_regularBasis (U : FDRep k G) (g h : Additive G) (u : U) :
    (representationActLeftHomogeneous U g h).hom (regularBasis k G g ⊗ₜ[k] u) = U.ρ g.toMul u := by
  change regularCoefficient k G g (regularBasis k G g) • U.ρ g.toMul u = _
  rw [regularCoefficient_regularBasis]
  simp

omit [Finite G] [DecidableEq G] in
@[simp]
lemma representationActRightHomogeneous_regularBasis (U : FDRep k G)
    (g h : Additive G) (u : U) :
    (representationActRightHomogeneous U g h).hom (u ⊗ₜ[k] regularBasis k G h) = u := by
  change regularCoefficient k G h (regularBasis k G h) • u = _
  rw [regularCoefficient_regularBasis]
  simp

/-- The assembled left action has the expected formula on a homogeneous regular basis vector. -/
@[simp]
lemma representationActLeft_hom_tmul_regularBasis (U : FDRep k G)
    (g h n : Additive G) (hgh : g + h = n) (u : (representationObject U).obj h) :
    ((representationActLeft U).hom n).hom
      (tmul (regularAlgebra k G).X (representationObject U) hgh (regularBasis k G g) u) =
        (U.ρ g.toMul u : (representationObject U).obj n) := by
  rewrite (config := { transparency := .default }) [tmul_def]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    (congrArg (fun f ↦ f.hom (TensorProduct.tmul k (regularBasis k G g) u))
      (ιTensorObj_representationActLeft U g h n hgh)).trans
        (representationActLeftHomogeneous_regularBasis U g h u)

/-- The assembled right action has the expected formula on a homogeneous regular basis vector. -/
@[simp]
lemma representationActRight_hom_tmul_regularBasis (U : FDRep k G)
    (g h n : Additive G) (hgh : g + h = n) (u : (representationObject U).obj g) :
    ((representationActRight U).hom n).hom
      (tmul (representationObject U) (regularAlgebra k G).X hgh u (regularBasis k G h)) =
        (u : (representationObject U).obj n) := by
  rewrite (config := { transparency := .default }) [tmul_def]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    (congrArg (fun f ↦ f.hom (TensorProduct.tmul k u (regularBasis k G h)))
      (ιTensorObj_representationActRight U g h n hgh)).trans
        (representationActRightHomogeneous_regularBasis U g h u)

/-- The assembled left action on an arbitrary homogeneous regular-algebra vector. -/
lemma representationActLeft_hom_tmul (U : FDRep k G)
    (g h n : Additive G) (hgh : g + h = n)
    (x : (regularAlgebra k G).X.obj g) (u : (representationObject U).obj h) :
    ((representationActLeft U).hom n).hom
      (tmul (regularAlgebra k G).X (representationObject U) hgh x u) =
        (regularCoefficient k G g x • U.ρ g.toMul u : (representationObject U).obj n) := by
  rw [eq_regularCoefficient_smul_regularBasis k G g x]
  rewrite (config := { transparency := .default })
    [map_smul, LinearMap.smul_apply, map_smul,
      representationActLeft_hom_tmul_regularBasis, map_smul]
  rw [regularCoefficient_regularBasis]
  simp

/-- The assembled right action on an arbitrary homogeneous regular-algebra vector. -/
lemma representationActRight_hom_tmul (U : FDRep k G)
    (g h n : Additive G) (hgh : g + h = n)
    (u : (representationObject U).obj g) (x : (regularAlgebra k G).X.obj h) :
    ((representationActRight U).hom n).hom
      (tmul (representationObject U) (regularAlgebra k G).X hgh u x) =
        (regularCoefficient k G h x • u : (representationObject U).obj n) := by
  rw [eq_regularCoefficient_smul_regularBasis k G h x]
  rewrite (config := { transparency := .default })
    [map_smul, map_smul, representationActRight_hom_tmul_regularBasis, map_smul]
  rw [regularCoefficient_regularBasis]
  simp

/-- Copying an intertwiner degreewise commutes with the reconstructed left action. -/
lemma representationActLeft_natural {U V : FDRep k G} (f : U ⟶ V) :
    representationActLeft U ≫ representationObjectMap f =
      (regularAlgebra k G).X ◁ representationObjectMap f ≫ representationActLeft V := by
  refine tensor_hom_ext fun i j n hij x u ↦ ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply, representationObjectMap_hom]
  rewrite (config := { transparency := .reducible })
    [representationActLeft_hom_tmul, whiskerLeft_hom_tmul,
      representationActLeft_hom_tmul]
  change f.hom.hom.hom (regularCoefficient k G i x • U.ρ i.toMul u) =
    regularCoefficient k G i x • V.ρ i.toMul (f.hom.hom.hom u)
  rw [map_smul, ← LinearMap.comp_apply, FDRep.hom_hom_hom_comm,
    LinearMap.comp_apply]

/-- Copying an intertwiner degreewise commutes with the reconstructed right action. -/
lemma representationActRight_natural {U V : FDRep k G} (f : U ⟶ V) :
    representationActRight U ≫ representationObjectMap f =
      representationObjectMap f ▷ (regularAlgebra k G).X ≫ representationActRight V := by
  refine tensor_hom_ext fun i j n hij u x ↦ ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  rewrite (config := { transparency := .reducible })
    [representationActRight_hom_tmul, whiskerRight_hom_tmul,
      representationActRight_hom_tmul]
  simp

lemma representationActLeft_assoc_lhs_basis (U : FDRep k G) (i j l : Additive G)
    (u : (representationObject U).obj l) :
    ((((μ[(regularAlgebra k G).X] ▷ representationObject U) ≫ representationActLeft U).hom
      ((i + j) + l)).hom
      (tmul ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) (representationObject U) rfl
        (tmul (regularAlgebra k G).X (regularAlgebra k G).X rfl
          (regularBasis k G i) (regularBasis k G j)) u)) =
        (U.ρ (i + j).toMul u : (representationObject U).obj ((i + j) + l)) := by
  rw [comp_hom_hom_apply, whiskerRight_hom_tmul,
    representationActLeft_hom_tmul U (i + j) l ((i + j) + l) rfl]
  rw [regularAlgebraMul_hom_tmul_regularBasis]
  rw [regularCoefficient_regularBasis]
  simp

lemma representationActLeft_assoc_rhs_basis (U : FDRep k G) (i j l : Additive G)
    (u : (representationObject U).obj l) :
    ((((α_ (regularAlgebra k G).X (regularAlgebra k G).X
          (representationObject U)).hom ≫
        (regularAlgebra k G).X ◁ representationActLeft U ≫ representationActLeft U).hom
      ((i + j) + l)).hom
      (tmul ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) (representationObject U) rfl
        (tmul (regularAlgebra k G).X (regularAlgebra k G).X rfl
          (regularBasis k G i) (regularBasis k G j)) u)) =
        (U.ρ (i + j).toMul u : (representationObject U).obj ((i + j) + l)) := by
  rw [comp_hom_hom_apply, comp_hom_hom_apply]
  have ha := associator_hom_hom_tmul (regularAlgebra k G).X (regularAlgebra k G).X
    (representationObject U) rfl rfl rfl (add_assoc i j l).symm
      (regularBasis k G i) (regularBasis k G j) u
  simp only [representationObject_obj, ModuleCat.of_coe, FGModuleCat.obj_carrier,
      ObjectProperty.tensorObj_obj, regularAlgebra_obj, ObjectProperty.homMk_hom,
      ObjectProperty.associator_def, ObjectProperty.isoMk_hom, AddMonoidHom.id_apply] at ha
  rewrite (config := { transparency := .default }) [ha]
  rewrite (config := { transparency := .default }) [map_smul, one_smul]
  have hw := whiskerLeft_hom_tmul (regularAlgebra k G).X (representationActLeft U)
    (add_assoc i j l).symm (regularBasis k G i)
      (tmul (regularAlgebra k G).X (representationObject U) rfl (regularBasis k G j) u)
  rewrite (config := { transparency := .default }) [hw]
  have hj := representationActLeft_hom_tmul_regularBasis U j l (j + l) rfl u
  rewrite (config := { transparency := .default }) [hj]
  have hi := representationActLeft_hom_tmul_regularBasis U i (j + l) ((i + j) + l)
    (add_assoc i j l).symm (U.ρ j.toMul u)
  rewrite (config := { transparency := .default }) [hi]
  simp

/-- The reconstructed left action is associative. -/
lemma representationActLeft_assoc (U : FDRep k G) :
    μ[(regularAlgebra k G).X] ▷ representationObject U ≫ representationActLeft U =
      (α_ (regularAlgebra k G).X (regularAlgebra k G).X (representationObject U)).hom ≫
        (regularAlgebra k G).X ◁ representationActLeft U ≫ representationActLeft U := by
  refine regularRegularTensor_hom_ext k G fun i j l p n hij hpl u ↦ ?_
  subst p
  subst n
  exact (representationActLeft_assoc_lhs_basis U i j l u).trans
    (representationActLeft_assoc_rhs_basis U i j l u).symm

lemma representationActRight_assoc_lhs_basis (U : FDRep k G) (i j l : Additive G)
    (u : (representationObject U).obj i) :
    ((((representationObject U ◁ μ[(regularAlgebra k G).X]) ≫ representationActRight U).hom
      (i + (j + l))).hom
      (tmul (representationObject U) ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) rfl u
        (tmul (regularAlgebra k G).X (regularAlgebra k G).X rfl
          (regularBasis k G j) (regularBasis k G l)))) =
        (u : (representationObject U).obj (i + (j + l))) := by
  rw [comp_hom_hom_apply, whiskerLeft_hom_tmul,
    representationActRight_hom_tmul U i (j + l) (i + (j + l)) rfl]
  rw [regularAlgebraMul_hom_tmul_regularBasis, regularCoefficient_regularBasis]
  simp

lemma representationActRight_assoc_rhs_basis (U : FDRep k G) (i j l : Additive G)
    (u : (representationObject U).obj i) :
    ((((α_ (representationObject U) (regularAlgebra k G).X
          (regularAlgebra k G).X).inv ≫
        representationActRight U ▷ (regularAlgebra k G).X ≫ representationActRight U).hom
      (i + (j + l))).hom
      (tmul (representationObject U) ((regularAlgebra k G).X ⊗ (regularAlgebra k G).X) rfl u
        (tmul (regularAlgebra k G).X (regularAlgebra k G).X rfl
          (regularBasis k G j) (regularBasis k G l)))) =
        (u : (representationObject U).obj (i + (j + l))) := by
  rw [comp_hom_hom_apply, comp_hom_hom_apply]
  have ha := associator_inv_hom_tmul (representationObject U) (regularAlgebra k G).X
    (regularAlgebra k G).X rfl (add_assoc i j l) rfl rfl u
      (regularBasis k G j) (regularBasis k G l)
  simp only [representationObject_obj, ModuleCat.of_coe, FGModuleCat.obj_carrier,
      ObjectProperty.tensorObj_obj, regularAlgebra_obj, ObjectProperty.homMk_hom,
      ObjectProperty.associator_def, ObjectProperty.isoMk_inv, AddMonoidHom.id_apply] at ha
  rewrite (config := { transparency := .default }) [ha]
  rewrite (config := { transparency := .default }) [map_smul, one_smul]
  have hw := whiskerRight_hom_tmul (representationActRight U) (regularAlgebra k G).X
    (add_assoc i j l)
      (tmul (representationObject U) (regularAlgebra k G).X rfl u (regularBasis k G j))
      (regularBasis k G l)
  rewrite (config := { transparency := .default }) [hw]
  have hj := representationActRight_hom_tmul_regularBasis U i j (i + j) rfl u
  rewrite (config := { transparency := .default }) [hj]
  have hl := representationActRight_hom_tmul_regularBasis U (i + j) l (i + (j + l))
    (add_assoc i j l) u
  rewrite (config := { transparency := .default }) [hl]
  rfl

/-- The reconstructed right action is associative. -/
lemma representationActRight_assoc (U : FDRep k G) :
    representationObject U ◁ μ[(regularAlgebra k G).X] ≫ representationActRight U =
      (α_ (representationObject U) (regularAlgebra k G).X (regularAlgebra k G).X).inv ≫
        representationActRight U ▷ (regularAlgebra k G).X ≫ representationActRight U := by
  refine tensorRegularRegular_hom_ext k G fun i j l q n hjl hiq u ↦ ?_
  subst q
  subst n
  exact (representationActRight_assoc_lhs_basis U i j l u).trans
    (representationActRight_assoc_rhs_basis U i j l u).symm

lemma representationAct_middle_assoc_lhs_basis (U : FDRep k G) (i j l : Additive G)
    (u : (representationObject U).obj j) :
    ((((representationActLeft U ▷ (regularAlgebra k G).X) ≫ representationActRight U).hom
      ((i + j) + l)).hom
      (tmul ((regularAlgebra k G).X ⊗ representationObject U) (regularAlgebra k G).X rfl
        (tmul (regularAlgebra k G).X (representationObject U) rfl (regularBasis k G i) u)
        (regularBasis k G l))) =
      (U.ρ i.toMul u : (representationObject U).obj ((i + j) + l)) := by
  rw [comp_hom_hom_apply]
  have hw := whiskerRight_hom_tmul (representationActLeft U) (regularAlgebra k G).X rfl
    (tmul (regularAlgebra k G).X (representationObject U) rfl (regularBasis k G i) u)
    (regularBasis k G l)
  rewrite (config := { transparency := .default }) [hw]
  have hi := representationActLeft_hom_tmul_regularBasis U i j (i + j) rfl u
  rewrite (config := { transparency := .default }) [hi]
  have hl := representationActRight_hom_tmul_regularBasis U (i + j) l ((i + j) + l)
    rfl (U.ρ i.toMul u)
  rewrite (config := { transparency := .default }) [hl]
  rfl

lemma representationAct_middle_assoc_rhs_basis (U : FDRep k G) (i j l : Additive G)
    (u : (representationObject U).obj j) :
    ((((α_ (regularAlgebra k G).X (representationObject U)
          (regularAlgebra k G).X).hom ≫
        (regularAlgebra k G).X ◁ representationActRight U ≫ representationActLeft U).hom
      ((i + j) + l)).hom
      (tmul ((regularAlgebra k G).X ⊗ representationObject U) (regularAlgebra k G).X rfl
        (tmul (regularAlgebra k G).X (representationObject U) rfl (regularBasis k G i) u)
        (regularBasis k G l))) =
      (U.ρ i.toMul u : (representationObject U).obj ((i + j) + l)) := by
  rw [comp_hom_hom_apply, comp_hom_hom_apply]
  have ha := associator_hom_hom_tmul (regularAlgebra k G).X (representationObject U)
    (regularAlgebra k G).X rfl rfl rfl (add_assoc i j l).symm
      (regularBasis k G i) u (regularBasis k G l)
  simp only [representationObject_obj, ModuleCat.of_coe, FGModuleCat.obj_carrier,
      ObjectProperty.tensorObj_obj, regularAlgebra_obj, ObjectProperty.homMk_hom,
      ObjectProperty.associator_def, ObjectProperty.isoMk_hom, AddMonoidHom.id_apply] at ha
  rewrite (config := { transparency := .default }) [ha]
  rewrite (config := { transparency := .default }) [map_smul, one_smul]
  have hw := whiskerLeft_hom_tmul (regularAlgebra k G).X (representationActRight U)
    (add_assoc i j l).symm (regularBasis k G i)
      (tmul (representationObject U) (regularAlgebra k G).X rfl u (regularBasis k G l))
  rewrite (config := { transparency := .default }) [hw]
  have hl := representationActRight_hom_tmul_regularBasis U j l (j + l) rfl u
  rewrite (config := { transparency := .default }) [hl]
  have hi := representationActLeft_hom_tmul_regularBasis U i (j + l) ((i + j) + l)
    (add_assoc i j l).symm u
  rewrite (config := { transparency := .default }) [hi]
  rfl

/-- The reconstructed left and right actions commute. -/
lemma representationAct_middle_assoc (U : FDRep k G) :
    representationActLeft U ▷ (regularAlgebra k G).X ≫ representationActRight U =
      (α_ (regularAlgebra k G).X (representationObject U) (regularAlgebra k G).X).hom ≫
        (regularAlgebra k G).X ◁ representationActRight U ≫ representationActLeft U := by
  refine regularTensorRegular_hom_ext k G fun i j l p n hij hpl u ↦ ?_
  subst p
  subst n
  exact (representationAct_middle_assoc_lhs_basis U i j l u).trans
    (representationAct_middle_assoc_rhs_basis U i j l u).symm

/-- The unit of the regular algebra acts trivially on the left. -/
lemma representationOne_actLeft (U : FDRep k G) :
    η[(regularAlgebra k G).X] ▷ representationObject U ≫ representationActLeft U =
      (λ_ (representationObject U)).hom := by
  refine tensor_hom_ext fun i j n hij r u ↦ ?_
  by_cases hi : i = 0
  · subst i
    have hjn : j = n := (zero_add j).symm.trans hij
    subst j
    rewrite (config := { transparency := .default })
      [comp_hom_hom_apply, whiskerRight_hom_tmul, one_regularAlgebra_apply,
      representationActLeft_hom_tmul]
    have hu := leftUnitor_hom_hom_tmul (representationObject U) r u
    rewrite (config := { transparency := .default }) [hu]
    rw [map_smul, regularCoefficient_regularBasis]
    simp
  · have hsub : Subsingleton ((𝟙_ (VecTwisted k G 1)).obj i) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_tensorUnit_obj hi)
    rw [hsub.elim r 0]
    rewrite (config := { transparency := .default })
      [comp_hom_hom_apply, whiskerRight_hom_tmul]
    simp only [LinearMap.zero_apply, map_zero]

/-- The unit of the regular algebra acts trivially on the right. -/
lemma representationActRight_one (U : FDRep k G) :
    representationObject U ◁ η[(regularAlgebra k G).X] ≫ representationActRight U =
      (ρ_ (representationObject U)).hom := by
  refine tensor_hom_ext fun i j n hij u r ↦ ?_
  by_cases hj : j = 0
  · subst j
    have hin : i = n := (add_zero i).symm.trans hij
    subst i
    rw [comp_hom_hom_apply]
    have hw := whiskerLeft_hom_tmul (representationObject U)
      η[(regularAlgebra k G).X] (add_zero n) u r
    rewrite (config := { transparency := .default }) [hw]
    rw [one_regularAlgebra_apply]
    have ha := representationActRight_hom_tmul U n 0 n (add_zero n) u
      (unitCoeff r • regularBasis k G 0)
    rewrite (config := { transparency := .default }) [ha]
    have hu := rightUnitor_hom_hom_tmul (representationObject U) u r
    rewrite (config := { transparency := .default }) [hu]
    rw [map_smul, regularCoefficient_regularBasis]
    simp
  · have hsub : Subsingleton ((𝟙_ (VecTwisted k G 1)).obj j) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_tensorUnit_obj hj)
    rw [hsub.elim r 0]
    rw [comp_hom_hom_apply]
    have hw := whiskerLeft_hom_tmul (representationObject U)
      η[(regularAlgebra k G).X] hij u (0 : (𝟙_ (VecTwisted k G 1)).obj j)
    rewrite (config := { transparency := .default }) [hw]
    simp only [map_zero]

/-- A finite-dimensional representation reconstructed as a graded regular `A`-`A` bimodule. -/
@[expose]
def representationBimodule (U : FDRep k G) :
    Bimod (regularAlgebra k G) (regularAlgebra k G) where
  X := representationObject U
  actLeft := representationActLeft U
  one_actLeft := representationOne_actLeft U
  left_assoc := representationActLeft_assoc U
  actRight := representationActRight U
  actRight_one := representationActRight_one U
  right_assoc := representationActRight_assoc U
  middle_assoc := representationAct_middle_assoc U

@[simp]
lemma representationBimodule_X (U : FDRep k G) :
    (representationBimodule U).X = representationObject U :=
  rfl

/-- An intertwiner as a morphism of the reconstructed regular bimodules. -/
@[expose]
def representationBimoduleMap {U V : FDRep k G} (f : U ⟶ V) :
    representationBimodule U ⟶ representationBimodule V where
  hom := representationObjectMap f
  left_act_hom := representationActLeft_natural f
  right_act_hom := representationActRight_natural f

@[simp]
lemma representationBimoduleMap_hom {U V : FDRep k G} (f : U ⟶ V) :
    (representationBimoduleMap f).hom = representationObjectMap f :=
  rfl

/-- Reconstruction of a representation as a regular graded bimodule, functorially. -/
@[expose] def representationToBimodule :
    FDRep k G ⥤ Bimod (regularAlgebra k G) (regularAlgebra k G) where
  obj := representationBimodule
  map := representationBimoduleMap
  map_id U := by
    ext
    exact congrArg (fun q ↦ q.hom) (representationObjectMap_id U)
  map_comp f g := by
    ext
    exact congrArg (fun q ↦ q.hom) (representationObjectMap_comp f g)

end RepresentationObject

end TauCeti.VecTwisted.RegularBimoduleRepresentations
