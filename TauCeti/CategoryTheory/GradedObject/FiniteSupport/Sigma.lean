/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Discrete
public import TauCeti.CategoryTheory.GradedObject.FiniteSupport.Monoidal
import TauCeti.CategoryTheory.Limits.Preserves.Finite
import TauCeti.CategoryTheory.Monoidal.Cofan

/-!
# The sum of a finitely supported graded object is a monoidal functor

Let `J : A × Discrete T ⥤ E` be a functor, and write `(M, t)` for `J (M, t)`, which we read as "`M`
in degree `t`". If `E` has finite coproducts and the functors `M ↦ (M, t)` preserve zero morphisms,
then every finitely supported `T`-graded object `X` of `A` has a sum `∐ₜ (X t, t)` in `E`, and
`X ↦ ∐ₜ (X t, t)` is a functor.

Suppose in addition that `T` is an additive monoid, that `J` is a monoidal functor, that `A` has
finite coproducts, and that the tensor products of `A` and `E` and the functors `M ↦ (M, t)`
preserve finite coproducts. Then `X ↦ ∐ₜ (X t, t)` is a monoidal functor from the finitely supported
graded objects of `A`, with the graded tensor product, to `E`. On summands, the comparison of tensor
products is `(X i, i) ⊗ (Y j, j) ≅ (X i ⊗ Y j, i + j) ⟶ ((X ⊗ Y) (i + j), i + j)`.

## Main definitions

* `CategoryTheory.GradedObject.FinitelySupported.sigma`: the functor `X ↦ ∐ₜ (X t, t)`.
* `CategoryTheory.GradedObject.FinitelySupported.sigmaι` and
  `CategoryTheory.GradedObject.FinitelySupported.sigmaDesc`: the inclusions of the summands and the
  morphisms out of the sum.
* `CategoryTheory.GradedObject.FinitelySupported.isColimitSigma`: the sum is a coproduct of the
  objects `(X t, t)`.
* `CategoryTheory.GradedObject.FinitelySupported.sigmaMonoidal`: its monoidal structure,
  characterized by `CategoryTheory.GradedObject.FinitelySupported.sigmaι_tensorHom_sigmaι_μ` and
  `CategoryTheory.GradedObject.FinitelySupported.sigma_ε`, and for the inverses by
  `CategoryTheory.GradedObject.FinitelySupported.map_ι_sigmaι_δ` and
  `CategoryTheory.GradedObject.FinitelySupported.sigmaι_η`.

The total object `CategoryTheory.GradedObject.total` of a graded object of `C` is a lax monoidal
functor to `C` itself, for a category `C` with all coproducts indexed by the grading, preserved by
tensoring on either side. Here the objects are finitely supported, finite coproducts suffice, the
target may be another category `E`, and the functor is strong monoidal.
-/

public section

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.GradedObject.FinitelySupported

variable {T A E : Type*} [Category* A] [Category* E] [HasZeroMorphisms A] [HasZeroMorphisms E]
  [HasFiniteCoproducts E] (J : A × Discrete T ⥤ E)

section Sigma

variable [∀ t : T, (Prod.sectL A (Discrete.mk t) ⋙ J).PreservesZeroMorphisms]

omit [HasFiniteCoproducts E] in
private theorem finite_setOf_not_isZero (X : FinitelySupported T A) :
    {t | ¬ IsZero (J.obj (X.obj t, Discrete.mk t))}.Finite :=
  ((hasFiniteSupport_iff_finite X.obj).mp X.property).subset fun t ht ↦
    (mem_support X.obj t).mpr fun h ↦ ht ((Prod.sectL A (Discrete.mk t) ⋙ J).map_isZero h)

instance hasCoproduct_sigma (X : FinitelySupported T A) :
    HasCoproduct fun t ↦ J.obj (X.obj t, Discrete.mk t) :=
  TauCeti.hasCoproduct_of_finite_setOf_not_isZero _ (finite_setOf_not_isZero J X)

/-- The functor `X ↦ ∐ₜ J (X t, t)` on the finitely supported graded objects. -/
noncomputable def sigma : FinitelySupported T A ⥤ E where
  obj X := ∐ fun t ↦ J.obj (X.obj t, Discrete.mk t)
  map f := Limits.Sigma.map fun t ↦ J.map (Prod.mkHom (f.hom t) (𝟙 (Discrete.mk t)))
  -- Identities and composition of graded objects and in `A × Discrete T` are componentwise by
  -- definition, so that `J.map_id` and `J.map_comp` apply in each degree `t`.
  map_id X := (congrArg Limits.Sigma.map
    (funext fun t ↦ J.map_id (X.obj t, Discrete.mk t))).trans Limits.Sigma.map_id
  map_comp {X Y Z} f g := (congrArg Limits.Sigma.map (funext fun t ↦
    J.map_comp (X := (X.obj t, Discrete.mk t)) (Y := (Y.obj t, Discrete.mk t))
      (Z := (Z.obj t, Discrete.mk t)) (Prod.mkHom (f.hom t) (𝟙 _))
      (Prod.mkHom (g.hom t) (𝟙 _)))).trans (Limits.Sigma.map_comp_map _ _).symm

/-- The inclusion of the summand of degree `t`. -/
noncomputable def sigmaι (X : FinitelySupported T A) (t : T) :
    J.obj (X.obj t, Discrete.mk t) ⟶ (sigma J).obj X :=
  Sigma.ι (fun t ↦ J.obj (X.obj t, Discrete.mk t)) t

/-- The sum of `X`, with the inclusions `sigmaι J X t`, is a coproduct of the objects
`J (X t, t)`. -/
noncomputable def isColimitSigma (X : FinitelySupported T A) :
    IsColimit (Cofan.mk ((sigma J).obj X) (sigmaι J X)) :=
  coproductIsCoproduct _

@[reassoc (attr := simp)]
theorem sigmaι_map {X Y : FinitelySupported T A} (f : X ⟶ Y) (t : T) :
    sigmaι J X t ≫ (sigma J).map f =
      J.map (Prod.mkHom (f.hom t) (𝟙 (Discrete.mk t))) ≫ sigmaι J Y t :=
  Limits.Sigma.ι_map (fun t ↦ J.map (Prod.mkHom (f.hom t) (𝟙 (Discrete.mk t)))) t

omit [HasFiniteCoproducts E] in
/-- A functor which preserves finite coproducts preserves the coproduct of the objects `J (X t, t)`,
since only finitely many of them are nonzero. -/
instance preservesColimit_sigma {E' : Type*} [Category* E'] (F : E ⥤ E')
    [PreservesFiniteCoproducts F] (X : FinitelySupported T A) :
    PreservesColimit (Discrete.functor fun t ↦ J.obj (X.obj t, Discrete.mk t)) F :=
  preservesColimit_of_finite_setOf_not_isZero F _ (finite_setOf_not_isZero J X)

variable {J} in
/-- The morphism from the sum of `X` given by morphisms from the summands. -/
noncomputable def sigmaDesc {X : FinitelySupported T A} {Z : E}
    (f : ∀ t, J.obj (X.obj t, Discrete.mk t) ⟶ Z) : (sigma J).obj X ⟶ Z :=
  Sigma.desc f

@[reassoc (attr := simp)]
theorem sigmaι_desc {X : FinitelySupported T A} {Z : E}
    (f : ∀ t, J.obj (X.obj t, Discrete.mk t) ⟶ Z) (t : T) : sigmaι J X t ≫ sigmaDesc f = f t :=
  Sigma.ι_comp_desc f t

variable {J} in
/-- Morphisms from the sum of `X` are determined by their restrictions to the summands. -/
@[ext (iff := false)]
theorem sigma_hom_ext {X : FinitelySupported T A} {Z : E} {f g : (sigma J).obj X ⟶ Z}
    (h : ∀ t, sigmaι J X t ≫ f = sigmaι J X t ≫ g) : f = g :=
  Sigma.hom_ext _ _ h

/-- If `X` is concentrated in degree `t`, then the inclusion of the summand of degree `t` is an
isomorphism. -/
theorem isIso_sigmaι {X : FinitelySupported T A} {t : T} (h : ∀ s ≠ t, IsZero (X.obj s)) :
    IsIso (sigmaι J X t) :=
  Cofan.IsColimit.isIso_inj_of_isInitial (isColimitSigma J X) t fun s hs ↦
    ((Prod.sectL A (Discrete.mk s) ⋙ J).map_isZero (h s hs)).isInitial

section Tensor

variable [MonoidalCategory E]

private theorem whiskerLeft_sigma_hom_ext (V : E) [PreservesFiniteCoproducts (tensorLeft V)]
    {X : FinitelySupported T A} {Z : E} {f g : V ⊗ (sigma J).obj X ⟶ Z}
    (h : ∀ t, V ◁ sigmaι J X t ≫ f = V ◁ sigmaι J X t ≫ g) : f = g :=
  (isColimitSigma J X).hom_ext_whiskerLeft fun ⟨t⟩ ↦ h t

private theorem whiskerRight_sigma_hom_ext (V : E) [PreservesFiniteCoproducts (tensorRight V)]
    {X : FinitelySupported T A} {Z : E} {f g : (sigma J).obj X ⊗ V ⟶ Z}
    (h : ∀ t, sigmaι J X t ▷ V ≫ f = sigmaι J X t ▷ V ≫ g) : f = g :=
  (isColimitSigma J X).hom_ext_whiskerRight fun ⟨t⟩ ↦ h t

variable [∀ V : E, PreservesFiniteCoproducts (tensorLeft V)]
  [∀ V : E, PreservesFiniteCoproducts (tensorRight V)]

variable {J} in
/-- Morphisms from the tensor product of two sums are determined by their restrictions to the tensor
products of the summands. -/
theorem sigma_tensor_hom_ext {X Y : FinitelySupported T A} {Z : E}
    {f g : (sigma J).obj X ⊗ (sigma J).obj Y ⟶ Z}
    (h : ∀ i j, (sigmaι J X i ⊗ₘ sigmaι J Y j) ≫ f = (sigmaι J X i ⊗ₘ sigmaι J Y j) ≫ g) :
    f = g :=
  Cofan.tensor_hom_ext (isColimitSigma J X) (isColimitSigma J Y) h

private theorem sigma_tensor₃_hom_ext {X Y Z : FinitelySupported T A} {W : E}
    {f g : ((sigma J).obj X ⊗ (sigma J).obj Y) ⊗ (sigma J).obj Z ⟶ W}
    (h : ∀ i j k, ((sigmaι J X i ⊗ₘ sigmaι J Y j) ⊗ₘ sigmaι J Z k) ≫ f =
      ((sigmaι J X i ⊗ₘ sigmaι J Y j) ⊗ₘ sigmaι J Z k) ≫ g) : f = g :=
  Cofan.tensor₃_hom_ext (isColimitSigma J X) (isColimitSigma J Y) (isColimitSigma J Z) h

end Tensor

end Sigma

section Monoidal

-- With the zero objects, Mathlib finds that the functors `M ↦ J (M, t)` preserve zero morphisms.
attribute [local instance] hasZeroObject_of_hasInitial_object

variable [HasFiniteCoproducts A]
  [∀ t : T, PreservesFiniteCoproducts (Prod.sectL A (Discrete.mk t) ⋙ J)]
  [MonoidalCategory E] [∀ V : E, PreservesFiniteCoproducts (tensorLeft V)]
  [∀ V : E, PreservesFiniteCoproducts (tensorRight V)]
  [AddMonoid T] [DecidableEq T] [MonoidalCategory A]
  [∀ V : A, PreservesFiniteCoproducts (tensorLeft V)]
  [∀ V : A, PreservesFiniteCoproducts (tensorRight V)] [J.Monoidal]

open finiteSupportMonoidalCategory

/-- The inclusion of the summand `X i ⊗ Y j` in degree `n = i + j`, as a morphism of
`A × Discrete T`. -/
private noncomputable def summand (X Y : FinitelySupported T A) (i j n : T) (h : i + j = n) :
    ((X.obj i, Discrete.mk i) : A × Discrete T) ⊗ (Y.obj j, Discrete.mk j) ⟶
      ((X ⊗ Y).obj n, Discrete.mk n) :=
  Prod.mkHom (ι X Y i j n h) (Discrete.eqToHom h)

/-! The compatibilities of `summand` with the structure morphisms. Each is an equality of morphisms
of `A × Discrete T`, whose composition and tensor product are componentwise by definition: the first
components are a lemma on the graded tensor product, and the second ones are equal because
`Discrete T` has at most one morphism between two objects. -/

private theorem summand_naturality {X X' Y Y' : FinitelySupported T A} (f : X ⟶ X') (g : Y ⟶ Y')
    (i j n : T) (h : i + j = n) :
    ((Prod.mkHom (f.hom i) (𝟙 (Discrete.mk i)) :
        ((X.obj i, Discrete.mk i) : A × Discrete T) ⟶ (X'.obj i, Discrete.mk i)) ⊗ₘ
      (Prod.mkHom (g.hom j) (𝟙 (Discrete.mk j)) :
        ((Y.obj j, Discrete.mk j) : A × Discrete T) ⟶ (Y'.obj j, Discrete.mk j))) ≫
        summand X' Y' i j n h =
      summand X Y i j n h ≫ Prod.mkHom ((f ⊗ₘ g).hom n) (𝟙 (Discrete.mk n)) :=
  Prod.ext (ι_tensorHom f g i j n h).symm (Subsingleton.elim _ _)

private theorem summand_associator (X Y Z : FinitelySupported T A) (i j k : T) :
    summand X Y i j _ rfl ▷ (Z.obj k, Discrete.mk k) ≫ summand (X ⊗ Y) Z (i + j) k _ rfl ≫
        Prod.mkHom ((α_ X Y Z).hom.hom (i + j + k)) (𝟙 (Discrete.mk (i + j + k))) =
      (α_ _ _ _).hom ≫ (X.obj i, Discrete.mk i) ◁ summand Y Z j k _ rfl ≫
        summand X (Y ⊗ Z) i (j + k) (i + j + k) (add_assoc i j k).symm :=
  Prod.ext (ι_associator_hom X Y Z i j k (i + j) (j + k) (i + j + k) rfl rfl rfl)
    (Subsingleton.elim _ _)

/-- The unit object of the graded objects, in degree `0`. -/
private noncomputable def degreeZeroUnitIso : 𝟙_ (A × Discrete T) ≅
    ((𝟙_ (FinitelySupported T A)).obj 0, Discrete.mk 0) :=
  Iso.prod (tensorUnit₀ T A).symm (Iso.refl _)

private theorem summand_leftUnitor (X : FinitelySupported T A) (i : T) :
    degreeZeroUnitIso.hom ▷ (X.obj i, Discrete.mk i) ≫ summand (𝟙_ _) X 0 i i (zero_add i) ≫
        Prod.mkHom ((λ_ X).hom.hom i) (𝟙 (Discrete.mk i)) =
      (λ_ ((X.obj i, Discrete.mk i) : A × Discrete T)).hom :=
  Prod.ext ((congrArg (_ ≫ ·) (ι_leftUnitor_hom X i)).trans
    (inv_hom_whiskerRight_assoc (tensorUnit₀ T A) _ _)) (Subsingleton.elim _ _)

private theorem summand_rightUnitor (X : FinitelySupported T A) (i : T) :
    (X.obj i, Discrete.mk i) ◁ degreeZeroUnitIso.hom ≫ summand X (𝟙_ _) i 0 i (add_zero i) ≫
        Prod.mkHom ((ρ_ X).hom.hom i) (𝟙 (Discrete.mk i)) =
      (ρ_ ((X.obj i, Discrete.mk i) : A × Discrete T)).hom :=
  Prod.ext ((congrArg (_ ≫ ·) (ι_rightUnitor_hom X i)).trans
    (whiskerLeft_inv_hom_assoc _ (tensorUnit₀ T A) _)) (Subsingleton.elim _ _)

/-- The comparison of the tensor product of the sums with the sum of the tensor product. -/
private noncomputable def sigmaμ (X Y : FinitelySupported T A) :
    (sigma J).obj X ⊗ (sigma J).obj Y ⟶ (sigma J).obj (X ⊗ Y) :=
  Cofan.IsColimit.desc (Cofan.isColimitTensor (isColimitSigma J X) (isColimitSigma J Y)) fun p ↦
    μ J _ _ ≫ J.map (summand X Y p.1 p.2 _ rfl) ≫ sigmaι J (X ⊗ Y) (p.1 + p.2)

@[reassoc]
private theorem tensorHom_sigmaμ (X Y : FinitelySupported T A) (i j n : T) (h : i + j = n) :
    (sigmaι J X i ⊗ₘ sigmaι J Y j) ≫ sigmaμ J X Y =
      μ J _ _ ≫ J.map (summand X Y i j n h) ≫ sigmaι J (X ⊗ Y) n := by
  subst h
  exact Cofan.IsColimit.fac
    (Cofan.isColimitTensor (isColimitSigma J X) (isColimitSigma J Y)) _ (i, j)

private theorem sigmaμ_natural {X X' Y Y' : FinitelySupported T A} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((sigma J).map f ⊗ₘ (sigma J).map g) ≫ sigmaμ J X' Y' =
      sigmaμ J X Y ≫ (sigma J).map (f ⊗ₘ g) := by
  refine sigma_tensor_hom_ext fun i j ↦ ?_
  rw [tensorHom_comp_tensorHom_assoc, sigmaι_map, sigmaι_map, ← tensorHom_comp_tensorHom_assoc,
    tensorHom_sigmaμ J X' Y' i j _ rfl, tensorHom_sigmaμ_assoc J X Y i j _ rfl, sigmaι_map,
    Functor.LaxMonoidal.μ_natural_assoc, ← J.map_comp_assoc, ← J.map_comp_assoc,
    summand_naturality]

private theorem sigmaμ_associativity (X Y Z : FinitelySupported T A) :
    sigmaμ J X Y ▷ (sigma J).obj Z ≫ sigmaμ J (X ⊗ Y) Z ≫ (sigma J).map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ (sigma J).obj X ◁ sigmaμ J Y Z ≫ sigmaμ J X (Y ⊗ Z) := by
  refine sigma_tensor₃_hom_ext J fun i j k ↦ ?_
  have h₁ : ((sigmaι J X i ⊗ₘ sigmaι J Y j) ⊗ₘ sigmaι J Z k) ≫ sigmaμ J X Y ▷ (sigma J).obj Z =
      (μ J _ _ ≫ J.map (summand X Y i j _ rfl)) ▷ _ ≫
        (sigmaι J (X ⊗ Y) (i + j) ⊗ₘ sigmaι J Z k) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_sigmaμ J X Y i j _ rfl,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Category.assoc]
  have h₂ : (sigmaι J X i ⊗ₘ (sigmaι J Y j ⊗ₘ sigmaι J Z k)) ≫ (sigma J).obj X ◁ sigmaμ J Y Z =
      _ ◁ (μ J _ _ ≫ J.map (summand Y Z j k _ rfl)) ≫
        (sigmaι J X i ⊗ₘ sigmaι J (Y ⊗ Z) (j + k)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_sigmaμ J Y Z j k _ rfl,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Category.assoc]
  rw [reassoc_of% h₁, associator_naturality_assoc, reassoc_of% h₂,
    tensorHom_sigmaμ_assoc J (X ⊗ Y) Z (i + j) k _ rfl,
    tensorHom_sigmaμ J X (Y ⊗ Z) i (j + k) (i + j + k) (add_assoc i j k).symm, sigmaι_map,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← J.map_comp_assoc, ← J.map_comp_assoc, ← J.map_comp_assoc,
    ← Functor.LaxMonoidal.associativity_assoc, ← J.map_comp_assoc, Category.assoc,
    summand_associator]

/-- The coproduct decomposition of `((X ⊗ Y) n, n)`. -/
private noncomputable def isColimitSummand (X Y : FinitelySupported T A) (n : T) :
    IsColimit (Cofan.mk (J.obj ((X ⊗ Y).obj n, Discrete.mk n))
      fun ij : {ij : T × T // ij.1 + ij.2 = n} ↦
        J.map (Prod.mkHom (ι X Y ij.val.1 ij.val.2 n ij.property) (𝟙 (Discrete.mk n)))) :=
  have hc : IsColimit (Cofan.mk ((X ⊗ Y).obj n)
      fun ij : {ij : T × T // ij.1 + ij.2 = n} ↦ ι X Y ij.val.1 ij.val.2 n ij.property) :=
    Cofan.IsColimit.mk _ (fun s ↦ finiteSupportMonoidalCategory.desc
        fun i j h ↦ s.inj ⟨(i, j), h⟩)
      (fun _ ij ↦ ι_desc X Y _ ij.val.1 ij.val.2 ij.property)
      fun s _ hm ↦ finiteSupportMonoidalCategory.hom_ext fun i j h ↦
        (hm ⟨(i, j), h⟩).trans (ι_desc X Y (fun i j h ↦ s.inj ⟨(i, j), h⟩) i j h).symm
  have hfin : {ij : {ij : T × T // ij.1 + ij.2 = n} |
      ¬ IsZero (X.obj ij.val.1 ⊗ Y.obj ij.val.2)}.Finite :=
    (X.property.mapBifunctor (curriedTensor A) Y.property).finite_setOf_not_isZero_comp
      Subtype.val_injective
  have := preservesColimit_of_finite_setOf_not_isZero
    (Prod.sectL A (Discrete.mk n) ⋙ J) _ hfin
  isColimitCofanMkObjOfIsColimit (Prod.sectL A (Discrete.mk n) ⋙ J) _ _ hc

/-- The degree `i + j` of `X i ⊗ Y j`, written as `n`. -/
private noncomputable def relabel (X Y : FinitelySupported T A) (i j n : T) (h : i + j = n) :
    ((X.obj i ⊗ Y.obj j, Discrete.mk n) : A × Discrete T) ⟶
      (X.obj i, Discrete.mk i) ⊗ (Y.obj j, Discrete.mk j) :=
  Prod.mkHom (𝟙 _) (Discrete.eqToHom h.symm)

/-- The inverse of `sigmaμ`. -/
private noncomputable def sigmaδ (X Y : FinitelySupported T A) :
    (sigma J).obj (X ⊗ Y) ⟶ (sigma J).obj X ⊗ (sigma J).obj Y :=
  sigmaDesc fun n ↦ Cofan.IsColimit.desc (isColimitSummand J X Y n) fun ij ↦
    J.map (relabel X Y ij.val.1 ij.val.2 n ij.property) ≫ δ J _ _ ≫
      (sigmaι J X ij.val.1 ⊗ₘ sigmaι J Y ij.val.2)

omit [∀ V : E, PreservesFiniteCoproducts (tensorLeft V)]
  [∀ V : E, PreservesFiniteCoproducts (tensorRight V)] in
private theorem map_ι_sigmaι_sigmaδ (X Y : FinitelySupported T A) (i j n : T) (h : i + j = n) :
    J.map (Prod.mkHom (ι X Y i j n h) (𝟙 (Discrete.mk n))) ≫ sigmaι J (X ⊗ Y) n ≫ sigmaδ J X Y =
      J.map (relabel X Y i j n h) ≫ δ J _ _ ≫ (sigmaι J X i ⊗ₘ sigmaι J Y j) := by
  rw [sigmaδ, sigmaι_desc]
  exact Cofan.IsColimit.fac (isColimitSummand J X Y n) _ ⟨(i, j), h⟩

/-- The comparison of tensor products is an isomorphism. -/
private noncomputable def sigmaμIso (X Y : FinitelySupported T A) :
    (sigma J).obj X ⊗ (sigma J).obj Y ≅ (sigma J).obj (X ⊗ Y) where
  hom := sigmaμ J X Y
  inv := sigmaδ J X Y
  hom_inv_id := sigma_tensor_hom_ext fun i j ↦ by
    have e : summand X Y i j (i + j) rfl =
        Prod.mkHom (𝟙 _) (Discrete.eqToHom rfl) ≫
          Prod.mkHom (ι X Y i j (i + j) rfl) (𝟙 (Discrete.mk (i + j))) :=
      Prod.ext (Category.id_comp _).symm (Subsingleton.elim _ _)
    have e' : (Prod.mkHom (𝟙 _) (Discrete.eqToHom rfl) :
          ((X.obj i, Discrete.mk i) : A × Discrete T) ⊗ (Y.obj j, Discrete.mk j) ⟶
            (X.obj i ⊗ Y.obj j, Discrete.mk (i + j))) ≫ relabel X Y i j (i + j) rfl =
            𝟙 (((X.obj i, Discrete.mk i) : A × Discrete T) ⊗ (Y.obj j, Discrete.mk j)) :=
      Prod.ext (Category.id_comp _) (Subsingleton.elim _ _)
    rw [tensorHom_sigmaμ_assoc J X Y i j _ rfl, e, J.map_comp_assoc, map_ι_sigmaι_sigmaδ,
      ← J.map_comp_assoc, e', J.map_id, Category.id_comp, Functor.Monoidal.μ_δ_assoc,
      Category.comp_id]
  inv_hom_id := sigma_hom_ext fun n ↦
    Cofan.IsColimit.hom_ext (isColimitSummand J X Y n) _ _ fun ij ↦ by
      have e : relabel X Y ij.val.1 ij.val.2 n ij.property ≫
            summand X Y ij.val.1 ij.val.2 n ij.property =
          Prod.mkHom (ι X Y ij.val.1 ij.val.2 n ij.property) (𝟙 (Discrete.mk n)) :=
        Prod.ext (Category.id_comp _) (Subsingleton.elim _ _)
      -- Restate the inclusions of the summands, which are the maps of the cofan `isColimitSummand`.
      change J.map (Prod.mkHom (ι X Y ij.val.1 ij.val.2 n ij.property) (𝟙 (Discrete.mk n))) ≫ _ =
        J.map (Prod.mkHom (ι X Y ij.val.1 ij.val.2 n ij.property) (𝟙 (Discrete.mk n))) ≫ _
      rw [← Category.assoc (sigmaι J (X ⊗ Y) n), ← Category.assoc, map_ι_sigmaι_sigmaδ,
        Category.assoc, Category.assoc, tensorHom_sigmaμ J X Y _ _ n ij.property,
        Functor.Monoidal.δ_μ_assoc, ← J.map_comp_assoc, e, Category.comp_id]

/-- The comparison of the unit objects. -/
private noncomputable def sigmaεIso : 𝟙_ E ≅ (sigma J).obj (𝟙_ (FinitelySupported T A)) :=
  have : IsIso (sigmaι J (𝟙_ (FinitelySupported T A)) 0) :=
    isIso_sigmaι J fun _ ht ↦ isZero_tensorUnit_obj ht
  Functor.Monoidal.εIso J ≪≫ J.mapIso degreeZeroUnitIso ≪≫
    asIso (sigmaι J (𝟙_ (FinitelySupported T A)) 0)

omit [∀ V : E, PreservesFiniteCoproducts (tensorLeft V)]
  [∀ V : E, PreservesFiniteCoproducts (tensorRight V)] in
private theorem sigmaεIso_hom : (sigmaεIso J).hom =
    ε J ≫ J.map (degreeZeroUnitIso (T := T) (A := A)).hom ≫
      sigmaι J (𝟙_ (FinitelySupported T A)) 0 :=
  -- The composite of the three isomorphisms that define `sigmaεIso`.
  rfl

omit [∀ V : E, PreservesFiniteCoproducts (tensorLeft V)]
  [∀ V : E, PreservesFiniteCoproducts (tensorRight V)] in
private theorem sigmaι_sigmaεIso_inv : sigmaι J (𝟙_ (FinitelySupported T A)) 0 ≫ (sigmaεIso J).inv =
    J.map (degreeZeroUnitIso (T := T) (A := A)).inv ≫ η J := by
  rw [Iso.comp_inv_eq, sigmaεIso_hom, Category.assoc, Functor.Monoidal.η_ε_assoc,
    ← J.map_comp_assoc, Iso.inv_hom_id, J.map_id, Category.id_comp]

private theorem sigma_left_unitality (X : FinitelySupported T A) :
    (λ_ ((sigma J).obj X)).hom =
      (sigmaεIso J).hom ▷ (sigma J).obj X ≫ sigmaμ J (𝟙_ _) X ≫ (sigma J).map (λ_ X).hom := by
  refine whiskerLeft_sigma_hom_ext J (𝟙_ E) fun i ↦ ?_
  have h : 𝟙_ E ◁ sigmaι J X i ≫ (sigmaεIso J).hom ▷ (sigma J).obj X =
      (ε J ≫ J.map degreeZeroUnitIso.hom) ▷ _ ≫ (sigmaι J (𝟙_ _) 0 ⊗ₘ sigmaι J X i) := by
    rw [sigmaεIso_hom, ← Category.assoc, whisker_exchange, comp_whiskerRight, tensorHom_def,
      Category.assoc]
  rw [reassoc_of% h, leftUnitor_naturality, tensorHom_sigmaμ_assoc J _ X 0 i i (zero_add i),
    sigmaι_map, comp_whiskerRight, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, ← J.map_comp_assoc, ← J.map_comp_assoc,
    Functor.LaxMonoidal.left_unitality J (X.obj i, Discrete.mk i), Category.assoc,
    Category.assoc, Category.assoc, summand_leftUnitor]

private theorem sigma_right_unitality (X : FinitelySupported T A) :
    (ρ_ ((sigma J).obj X)).hom =
      (sigma J).obj X ◁ (sigmaεIso J).hom ≫ sigmaμ J X (𝟙_ _) ≫ (sigma J).map (ρ_ X).hom := by
  refine whiskerRight_sigma_hom_ext J (𝟙_ E) fun i ↦ ?_
  have h : sigmaι J X i ▷ 𝟙_ E ≫ (sigma J).obj X ◁ (sigmaεIso J).hom =
      _ ◁ (ε J ≫ J.map degreeZeroUnitIso.hom) ≫ (sigmaι J X i ⊗ₘ sigmaι J (𝟙_ _) 0) := by
    rw [sigmaεIso_hom, ← Category.assoc, ← whisker_exchange,
      MonoidalCategory.whiskerLeft_comp, tensorHom_def', Category.assoc]
  rw [reassoc_of% h, rightUnitor_naturality, tensorHom_sigmaμ_assoc J X _ i 0 i (add_zero i),
    sigmaι_map, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← J.map_comp_assoc, ← J.map_comp_assoc,
    Functor.LaxMonoidal.right_unitality J (X.obj i, Discrete.mk i), Category.assoc,
    Category.assoc, Category.assoc, summand_rightUnitor]

/-- **The sum `X ↦ ∐ₜ (X t, t)` is a monoidal functor** on the finitely supported graded objects. -/
@[no_expose]
noncomputable instance sigmaMonoidal : (sigma J).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := sigmaεIso J
      μIso := sigmaμIso J
      μIso_hom_natural_left := fun f X' ↦ by
        have h := sigmaμ_natural J f (𝟙 X')
        rw [(sigma J).map_id, tensorHom_id, tensorHom_id] at h
        exact h
      μIso_hom_natural_right := fun X' f ↦ by
        have h := sigmaμ_natural J (𝟙 X') f
        rw [(sigma J).map_id, id_tensorHom, id_tensorHom] at h
        exact h
      associativity := sigmaμ_associativity J
      left_unitality := sigma_left_unitality J
      right_unitality := sigma_right_unitality J }

/-- On the summand `J (X i, i) ⊗ J (Y j, j)`, the comparison of tensor products is that of `J`,
followed by the inclusion of `X i ⊗ Y j` into the component of `X ⊗ Y` of degree `n = i + j`. -/
@[reassoc (attr := simp)]
theorem sigmaι_tensorHom_sigmaι_μ (X Y : FinitelySupported T A) (i j n : T) (h : i + j = n) :
    (sigmaι J X i ⊗ₘ sigmaι J Y j) ≫ μ (sigma J) X Y =
      μ J (X.obj i, Discrete.mk i) (Y.obj j, Discrete.mk j) ≫
        J.map (Prod.mkHom (ι X Y i j n h) (Discrete.eqToHom h)) ≫ sigmaι J (X ⊗ Y) n :=
  tensorHom_sigmaμ J X Y i j n h

/-- The inverse of the comparison of tensor products, on the summand `J (X i ⊗ Y j, n)` of
`J ((X ⊗ Y) n, n)` with `i + j = n`: it is that of `J`, followed by the inclusions of the summands
of degrees `i` and `j`. -/
@[reassoc (attr := simp)]
theorem map_ι_sigmaι_δ (X Y : FinitelySupported T A) (i j n : T) (h : i + j = n) :
    J.map (Prod.mkHom (ι X Y i j n h) (𝟙 (Discrete.mk n))) ≫ sigmaι J (X ⊗ Y) n ≫
        δ (sigma J) X Y =
      J.map (Prod.mkHom (𝟙 _) (Discrete.eqToHom h.symm)) ≫
        δ J (X.obj i, Discrete.mk i) (Y.obj j, Discrete.mk j) ≫
          (sigmaι J X i ⊗ₘ sigmaι J Y j) :=
  map_ι_sigmaι_sigmaδ J X Y i j n h

/-- The comparison of the unit objects is that of `J`, followed by the inclusion of the summand of
degree `0`. -/
@[reassoc (attr := simp)]
theorem sigma_ε : ε (sigma J) =
    ε J ≫ J.map (Prod.mkHom (tensorUnit₀ T A).inv (𝟙 (Discrete.mk 0))) ≫
      sigmaι J (𝟙_ (FinitelySupported T A)) 0 :=
  sigmaεIso_hom J

/-- The inverse of the comparison of the unit objects, on the summand of degree `0`, is that of
`J`. -/
@[reassoc (attr := simp)]
theorem sigmaι_η : sigmaι J (𝟙_ (FinitelySupported T A)) 0 ≫ η (sigma J) =
    J.map (Prod.mkHom (tensorUnit₀ T A).hom (𝟙 (Discrete.mk 0))) ≫ η J :=
  sigmaι_sigmaεIso_inv J

end Monoidal

end CategoryTheory.GradedObject.FinitelySupported
