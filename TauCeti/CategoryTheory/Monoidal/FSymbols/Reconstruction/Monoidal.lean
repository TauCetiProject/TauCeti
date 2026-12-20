/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reconstruction.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Linear
public import TauCeti.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.Functor

/-!
# Monoidal reconstruction from extracted fusion bases

The chosen fusion vectors define the tensor and unit comparisons of the linear reconstruction
functor from Reconstruction.Basic. The general tensorator is invertible and satisfies naturality
and both unit laws. For the actual extracted datum, its associativity gives extractedMonoidal
and the original linear equivalence's forward monoidal structure. Mathlib's
Equivalence.inverseMonoidal supplies the original inverse and unit/counit compatibilities.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.7.3, Definition E.25, for the tensor functor.
-/

/-!
# Canonical tensor and unit comparisons

The general tensorator on arbitrary model objects is the sum of chosen fusion vectors followed
by native model inclusions. Its inclusion formula
`incl_tensorHom_incl_comp_tensorator` identifies each pair of model
summands with those fusion vectors. On simple pairs, comparison with the actual functor matrix
realizes every standard channel. The unit comparison uses the actual model unit and simple-object
identifications. These comparisons do not assume a monoidal-functor instance or an independent
basis compatibility.
-/

public section

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  (S : ι → C) (φ : FusionBasis R S N)

/-- Chosen fusion vectors and native projections define the general reconstruction tensorator. -/
def tensorator (X Y : Model P) :
    (functor P S).obj X ⊗ (functor P S).obj Y ⟶ (functor P S).obj (Model.tensorObj X Y) :=
  ∑ a, ∑ x : X.basis a, ∑ b, ∑ y : Y.basis b, ∑ c, ∑ i : Fin (N.N a b c),
    (proj P S X a x ⊗ₘ proj P S Y b y) ≫ φ.basis a b c i ≫
      incl P S (Model.tensorObj X Y) c ⟨a, b, x, y, i⟩

variable [MonoidalPreadditive C]

/-- Each native pair of realized summands is sent through the chosen fusion channels. -/
@[reassoc]
theorem incl_tensorHom_incl_comp_tensorator (X Y : Model P) (a b : ι)
    (x : X.basis a) (y : Y.basis b) :
    (incl P S X a x ⊗ₘ incl P S Y b y) ≫ tensorator P S φ X Y =
      ∑ c, ∑ i : Fin (N.N a b c), φ.basis a b c i ≫
        incl P S (Model.tensorObj X Y) c ⟨a, b, x, y, i⟩ := by
  classical
  simp only [tensorator, Preadditive.comp_sum, ← Category.assoc, tensorHom_comp_tensorHom]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single y]
        · simp only [incl_comp_proj, ite_true, tensorHom_id, id_whiskerRight, Category.id_comp]
        · intro y' _ hne
          simp only [incl_comp_proj, ite_eq_right (Ne.symm hne),
            MonoidalPreadditive.tensor_zero, zero_comp, Finset.sum_const_zero]
        · simp
      · intro b' _ hne
        simp only [incl_comp_proj_of_ne P S Y (Ne.symm hne),
          MonoidalPreadditive.tensor_zero, zero_comp, Finset.sum_const_zero]
      · simp
    · intro x' _ hne
      simp only [incl_comp_proj, ite_eq_right (Ne.symm hne),
        MonoidalPreadditive.zero_tensor, zero_comp, Finset.sum_const_zero]
    · simp
  · intro a' _ hne
    simp only [incl_comp_proj_of_ne P S X (Ne.symm hne),
      MonoidalPreadditive.zero_tensor, zero_comp, Finset.sum_const_zero]
  · simp

omit [MonoidalPreadditive C] in
/-- A simple pair has one basis vector in each of its two supported grades. -/
private theorem tensorator_simple_pair (a b : ι) :
    tensorator P S φ (Model.simple P a) (Model.simple P b) =
      ∑ c, ∑ i : Fin (N.N a b c),
        (proj P S (Model.simple P a) a default ⊗ₘ
          proj P S (Model.simple P b) b default) ≫ φ.basis a b c i ≫
            incl P S (Model.tensorObj (Model.simple P a) (Model.simple P b)) c
              ⟨a, b, default, default, i⟩ := by
  classical
  rw [tensorator, Finset.sum_eq_single a]
  · simp only [Fintype.sum_unique]
    rw [Finset.sum_eq_single b]
    · simp only [Fintype.sum_unique]
    · intro b' _ hne
      let := Model.isEmpty_simple_basis (P := P) hne
      simp
    · simp
  · intro a' _ hne
    let := Model.isEmpty_simple_basis (P := P) hne
    simp
  · simp

omit [MonoidalPreadditive C] in
/-- The native matrix action of reconstruction sends each chosen channel to its fusion vector. -/
theorem tensorator_comp_simpleTensorBasis (a b c : ι) (i : Fin (N.N a b c)) :
    tensorator P S φ (Model.simple P a) (Model.simple P b) ≫
      (functor P S).map (Model.simpleTensorBasis a b c i) ≫ (simpleIso P S c).hom =
    ((simpleIso P S a).hom ⊗ₘ (simpleIso P S b).hom) ≫ φ.basis a b c i := by
  classical
  apply (cancel_epi ((simpleIso P S a).inv ⊗ₘ (simpleIso P S b).inv)).1
  simp only [← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
    tensorHom_id, id_whiskerRight, Category.id_comp]
  rw [tensorator_simple_pair]
  simp only [Preadditive.comp_sum, ← Category.assoc, simpleIso_inv,
    tensorHom_comp_tensorHom, incl_comp_proj, ite_true, tensorHom_id,
    id_whiskerRight, Category.id_comp]
  simp only [Preadditive.sum_comp, Category.assoc, simpleIso_hom]
  have hentry (j : Fin (N.N a b c)) :
      incl P S (Model.tensorObj (Model.simple P a) (Model.simple P b)) c
        (Model.simpleTensorIndexEquiv a b c j) ≫
          (functor P S).map (Model.simpleTensorBasis a b c i) ≫
            proj P S (Model.simple P c) c default =
      (if j = i then 1 else 0 : R) • 𝟙 (S c) := by
    rw [functor_map_entry]
    have h := congrFun (Model.homSimpleEquiv_simpleTensorBasis (P := P) a b c i)
      (Model.simpleTensorIndexEquiv a b c j)
    rw [Model.homSimpleEquiv_apply] at h
    rw [h]
    simp only [Pi.single_apply, Equiv.apply_eq_iff_eq, eq_comm]
  have hoff (d : ι) (hd : d ≠ c) (j : Fin (N.N a b d)) :
      incl P S (Model.tensorObj (Model.simple P a) (Model.simple P b)) d
        (Model.simpleTensorIndexEquiv a b d j) ≫
          (functor P S).map (Model.simpleTensorBasis a b c i) ≫
            proj P S (Model.simple P c) c default = 0 :=
    functor_map_entry_of_ne P S _ hd _ _
  simp only [Model.simpleTensorIndexEquiv_apply (P := P)] at hentry hoff
  rw [Finset.sum_eq_single c]
  · simp only [hentry, ite_smul, one_smul, zero_smul, comp_ite,
      Category.comp_id, comp_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro d _ hd
    simp only [hoff d hd, comp_zero, Finset.sum_const_zero]
  · intro h
    exact (h (Finset.mem_univ c)).elim

/-- The chosen fusion-family unit identifies the realized model unit. -/
def unitComparisonIso : 𝟙_ C ≅ (functor P S).obj (𝟙_ (Model P)) :=
  φ.unitIso ≪≫ (simpleIso P S N.unit).symm

omit [MonoidalPreadditive C] in
/-- The chosen unit comparison cancels its inverse before component formulas expand. -/
@[simp↓, reassoc (attr := simp↓)]
theorem unitComparisonIso_hom_inv :
    (unitComparisonIso P S φ).hom ≫ (unitComparisonIso P S φ).inv = 𝟙 (𝟙_ C) := by
  exact Iso.hom_inv_id _

omit [MonoidalPreadditive C] in
/-- The inverse chosen unit comparison cancels the unit map before component formulas expand. -/
@[simp↓, reassoc (attr := simp↓)]
theorem unitComparisonIso_inv_hom :
    (unitComparisonIso P S φ).inv ≫ (unitComparisonIso P S φ).hom =
      𝟙 ((functor P S).obj (𝟙_ (Model P))) := by
  exact Iso.inv_hom_id _

omit [MonoidalPreadditive C] in
/-- An incoming morphism followed by the chosen unit map and inverse reduces before expansion. -/
@[simp↓, reassoc (attr := simp↓)]
theorem comp_unitComparisonIso_hom_inv {X : C} (f : X ⟶ 𝟙_ C) :
    (f ≫ (unitComparisonIso P S φ).hom) ≫ (unitComparisonIso P S φ).inv = f := by
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [MonoidalPreadditive C] in
/-- An incoming morphism followed by the inverse chosen unit map reduces before expansion. -/
@[simp↓, reassoc (attr := simp↓)]
theorem comp_unitComparisonIso_inv_hom {X : C}
    (f : X ⟶ (functor P S).obj (𝟙_ (Model P))) :
    (f ≫ (unitComparisonIso P S φ).inv) ≫ (unitComparisonIso P S φ).hom = f := by
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

omit [MonoidalPreadditive C] in
/-- A left-parenthesized incoming unit map cancels its inverse before an outgoing map. -/
@[simp↓]
theorem comp_unitComparisonIso_hom_inv_comp {X Y : C}
    (f : X ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ Y) :
    (f ≫ (unitComparisonIso P S φ).hom) ≫ (unitComparisonIso P S φ).inv ≫ g = f ≫ g := by
  rw [← Category.assoc, comp_unitComparisonIso_hom_inv]

omit [MonoidalPreadditive C] in
/-- A left-parenthesized incoming inverse unit map cancels before an outgoing map. -/
@[simp↓]
theorem comp_unitComparisonIso_inv_hom_comp {X Y : C}
    (f : X ⟶ (functor P S).obj (𝟙_ (Model P)))
    (g : (functor P S).obj (𝟙_ (Model P)) ⟶ Y) :
    (f ≫ (unitComparisonIso P S φ).inv) ≫ (unitComparisonIso P S φ).hom ≫ g = f ≫ g := by
  rw [← Category.assoc, comp_unitComparisonIso_inv_hom]

omit [MonoidalPreadditive C] in
/-- The left normalized channel compares the actual model and family unitors. -/
theorem tensorator_simple_unitLeft (a : ι) :
    tensorator P S φ (Model.simple P N.unit) (Model.simple P a) ≫
       (functor P S).map (λ_ (Model.simple P a)).hom ≫
      (simpleIso P S a).hom =
    ((simpleIso P S N.unit).hom ⊗ₘ (simpleIso P S a).hom) ≫
      (φ.unitIso.inv ▷ S a) ≫ (λ_ (S a)).hom := by
  rw [← Model.simpleTensorBasis_unitLeft (P := P) a, tensorator_comp_simpleTensorBasis,
    φ.basis_unitLeft]

omit [MonoidalPreadditive C] in
/-- The right normalized channel compares the actual model and family unitors. -/
theorem tensorator_simple_unitRight (a : ι) :
    tensorator P S φ (Model.simple P a) (Model.simple P N.unit) ≫
       (functor P S).map (ρ_ (Model.simple P a)).hom ≫
      (simpleIso P S a).hom =
    ((simpleIso P S a).hom ⊗ₘ (simpleIso P S N.unit).hom) ≫
      (S a ◁ φ.unitIso.inv) ≫ (ρ_ (S a)).hom := by
  rw [← Model.simpleTensorBasis_unitRight (P := P) a, tensorator_comp_simpleTensorBasis,
    φ.basis_unitRight]

end TauCeti.FSymbols.Reconstruction

/-!
# Invertibility of the canonical simple-pair tensorator

The realized native basis and the chosen category basis identify precomposition
by the actual simple-pair tensorator with a linear equivalence on morphisms to
each simple object. The split-family decomposition then constructs a two-sided
inverse. No monoidal-functor instance, field or nontriviality is assumed.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  (S : ι → C) (φ : FusionBasis R S N)
  (hEnd : ∀ c, Function.Bijective (algebraMap R (End (S c))))
  (hOrth : HomOrthogonal S) (hS : IsSplitSimpleFamily R S)

omit [MonoidalCategory C] in
/-- The actual reconstruction functor realizes the standard simple tensor hom basis. -/
def realizedSimpleTensorBasis (a b c : ι) :
    Module.Basis (Fin (N.N a b c)) R
      ((functor P S).obj (Model.tensorObj (Model.simple P a) (Model.simple P b)) ⟶ S c) :=
  letI := (fullyFaithful P S hEnd hOrth).full
  letI := (fullyFaithful P S hEnd hOrth).faithful
  (Model.simpleTensorBasis a b c).map
    (((functor P S).homLinearEquiv R _ _).trans
      (Linear.homCongr R (Iso.refl _) (simpleIso P S c)))

omit [MonoidalCategory C] in
/-- Realization uses the actual functor map and simple-object identification. -/
@[simp]
theorem realizedSimpleTensorBasis_apply (a b c : ι) (i : Fin (N.N a b c)) :
    realizedSimpleTensorBasis P S hEnd hOrth a b c i =
      (functor P S).map (Model.simpleTensorBasis a b c i) ≫ (simpleIso P S c).hom := by
  simp only [realizedSimpleTensorBasis, Module.Basis.map_apply, LinearEquiv.trans_apply,
    Functor.homLinearEquiv_apply, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]

/-- Standard model and category fusion coordinates identify the two actual hom spaces. -/
private def tensoratorSimpleHomEquiv (a b c : ι) :
    ((functor P S).obj (Model.tensorObj (Model.simple P a) (Model.simple P b)) ⟶ S c) ≃ₗ[R]
      ((functor P S).obj (Model.simple P a) ⊗ (functor P S).obj (Model.simple P b) ⟶ S c) :=
  (realizedSimpleTensorBasis P S hEnd hOrth a b c).equiv
    ((φ.basis a b c).map (Linear.homCongr R
      (tensorIso (simpleIso P S a) (simpleIso P S b)).symm (Iso.refl _))) (Equiv.refl _)

/-- The coordinate identification is precomposition by the actual canonical tensorator. -/
private theorem tensoratorSimpleHomEquiv_apply (a b c : ι)
    (g : (functor P S).obj (Model.tensorObj (Model.simple P a) (Model.simple P b)) ⟶ S c) :
    tensoratorSimpleHomEquiv P S φ hEnd hOrth a b c g = tensorator P S φ
        (Model.simple P a) (Model.simple P b) ≫
       g := by
  have h : (tensoratorSimpleHomEquiv P S φ hEnd hOrth a b c).toLinearMap =
      Linear.leftComp R (S c) (tensorator P S φ (Model.simple P a) (Model.simple P b)) := by
    apply (realizedSimpleTensorBasis P S hEnd hOrth a b c).ext
    intro i
    simp only [LinearEquiv.coe_toLinearMap, tensoratorSimpleHomEquiv,
      Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.map_apply,
      Linear.homCongr_apply, Iso.symm_inv, tensorIso_hom, Iso.refl_hom, Category.comp_id,
      Linear.leftComp_apply]
    rw [realizedSimpleTensorBasis_apply, tensorator_comp_simpleTensorBasis]
  exact congrArg (fun f ↦ f g) h

include hS
/-- A split simple family makes the actual simple-pair tensorator an isomorphism. -/
theorem isIso_tensorator_simple (a b : ι) : IsIso (tensorator P S φ
       (Model.simple P a) (Model.simple P b)) := by
  classical
  let U := (functor P S).obj (Model.simple P a) ⊗ (functor P S).obj (Model.simple P b)
  let V := (functor P S).obj (Model.simple P a ⊗ Model.simple P b)
  let m : U ⟶ V := tensorator P S φ (Model.simple P a) (Model.simple P b)
  have hf (c : ι) : Function.Bijective (fun x : V ⟶ S c ↦ m ≫ x) := by
    have hfun : (fun x : V ⟶ S c ↦ m ≫ x) =
        (tensoratorSimpleHomEquiv P S φ hS.bijective_algebraMap hS.homOrthogonal a b c) := by
      funext x
      exact (tensoratorSimpleHomEquiv_apply P S φ
        hS.bijective_algebraMap hS.homOrthogonal a b c x).symm
    rw [hfun]
    exact (tensoratorSimpleHomEquiv P S φ hS.bijective_algebraMap hS.homOrthogonal a b c).bijective
  obtain ⟨K, _, s, p, q, hpq⟩ := hS.exists_sum_comp_eq_id U
  choose t ht using fun k : K ↦ (hf (s k)).surjective (p k)
  let g : V ⟶ U := ∑ k : K, t k ≫ q k
  have hleft : m ≫ g = 𝟙 U := by
    simp only [g, Preadditive.comp_sum, ← Category.assoc, ht]
    exact hpq
  have hright : g ≫ m = 𝟙 V := by
    obtain ⟨L, _, s', p', q', hpq'⟩ := hS.exists_sum_comp_eq_id V
    have hc (k : L) : (g ≫ m) ≫ p' k = p' k := by
      apply (hf (s' k)).injective
      simp only [← Category.assoc, hleft, Category.id_comp]
    calc
      g ≫ m = (g ≫ m) ≫ 𝟙 V := (Category.comp_id _).symm
      _ = ∑ k : L, p' k ≫ q' k := by
        rw [← hpq']
        simp only [Preadditive.comp_sum, ← Category.assoc, hc]
      _ = 𝟙 V := hpq'
  exact ⟨g, hleft, hright⟩


end TauCeti.FSymbols.Reconstruction

/-!
# Tensor-map extensionality and naturality

The lemmas `tensor_hom_ext` and `tensor_triple_hom_ext` determine maps from tensor products of
realized model objects, using `mapped_incl_hom_ext` from `Reconstruction.Basic`.
The formula `incl_comp_functor_map_tensorHom` computes the entry action of a mapped model tensor
morphism. These results prove `tensorator_naturality` on arbitrary model objects.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  (S : ι → C) (φ : FusionBasis R S N)

variable [MonoidalPreadditive C]

/-- Maps out of the realized tensor product are determined by native pairs of inclusions. -/
@[ext]
theorem tensor_hom_ext {X Y : Model P} {Z : C}
    {f g : (functor P S).obj X ⊗ (functor P S).obj Y ⟶ Z}
    (h : ∀ a b (x : X.basis a) (y : Y.basis b),
      (incl P S X a x ⊗ₘ incl P S Y b y) ≫ f =
        (incl P S X a x ⊗ₘ incl P S Y b y) ≫ g) : f = g := by
  apply mapped_incl_hom_ext P S (tensorLeft ((functor P S).obj X))
  intro b y
  apply mapped_incl_hom_ext P S (tensorRight (S b))
  intro a x
  -- Tensor-left/right maps are whiskerings; tensorHom_def expands their composition.
  simpa only [tensorLeft, tensorRight, curriedTensor_obj_map, curriedTensor_map_app,
    Functor.flip_obj_map,
    tensorHom_def, Category.assoc] using
    h a b x y

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- Realization acts on a native tensor inclusion by the product of the two matrix rows. -/
theorem incl_comp_functor_map_tensorHom {X X' Y Y' : Model P} (f : X ⟶ X') (g : Y ⟶ Y')
    (a b c : ι) (x : X.basis a) (y : Y.basis b) (i : Fin (N.N a b c)) :
    incl P S (Model.tensorObj X Y) c ⟨a, b, x, y, i⟩ ≫ (functor P S).map (f ⊗ₘ g) =
      ∑ x' : X'.basis a, ∑ y' : Y'.basis b, (f a x x' * g b y y') •
        incl P S (Model.tensorObj X' Y') c ⟨a, b, x', y', i⟩ := by
  classical
  have h_basis_incl (x' : X'.basis a) (y' : Y'.basis b) :
      incl P S (X' ⊗ Y') c ⟨a, b, x', y', i⟩ =
        incl P S (Model.tensorObj X' Y') c ⟨a, b, x', y', i⟩ := by
    -- The tensor instance has exactly tensorObj's nested sigma basis labels.
    rfl
  rw [incl_comp_functor_map, Model.sum_tensorObj_basis]
  simp only [Model.tensorHom_entry_delta, dite_smul, zero_smul]
  simp only [Finset.sum_dite_irrel, Finset.sum_const_zero, Finset.sum_dite_eq,
    Finset.mem_univ, ↓reduceIte, dite_smul, zero_smul, ite_smul, Finset.sum_ite_eq,
    h_basis_incl]

variable [MonoidalLinear R C]

/-- The canonical tensorator is natural for arbitrary graded matrices in both variables. -/
theorem tensorator_naturality {X X' Y Y' : Model P} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((functor P S).map f ⊗ₘ (functor P S).map g) ≫ tensorator P S φ X' Y' =
      tensorator P S φ X Y ≫ (functor P S).map (f ⊗ₘ g) := by
  classical
  apply tensor_hom_ext P S
  intro a b x y
  rw [← Category.assoc, tensorHom_comp_tensorHom,
    incl_comp_functor_map, incl_comp_functor_map, incl_tensorHom_incl_comp_tensorator_assoc]
  simp only [sum_tensor, tensor_sum, smul_tensorHom, tensorHom_smul,
    Preadditive.sum_comp, Linear.smul_comp, incl_tensorHom_incl_comp_tensorator,
    Preadditive.comp_sum, Category.assoc, incl_comp_functor_map_tensorHom,
    Linear.comp_smul]
  simp_rw [Finset.smul_sum, smul_smul, mul_comm]
  conv_lhs =>
    arg 2
    ext x'
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  conv_lhs =>
    arg 2
    ext x'
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

end TauCeti.FSymbols.Reconstruction

/-!
# Invertibility of the tensor comparison on arbitrary model objects

Native tensor pairs of projections and inclusions resolve the identity without
using the pentagon or a full monoidal category structure on the model. Together
with the actual comparison's naturality and simple-pair inverses, this constructs
the inverse comparison for all model objects over an arbitrary commutative ring.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)

variable {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear R C] (S : ι → C) (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)

omit [MonoidalLinear R C] in
/-- The actual inverse comparison uses native summands and the simple-pair inverses. -/
def tensoratorInv (X Y : Model P) :
    (functor P S).obj (Model.tensorObj X Y) ⟶ (functor P S).obj X ⊗ (functor P S).obj Y :=
  ∑ p : Σ a, X.basis a, ∑ q : Σ b, Y.basis b,
    haveI := isIso_tensorator_simple P S φ hS p.1 q.1
    (functor P S).map (Model.proj X p ⊗ₘ Model.proj Y q) ≫
      inv (tensorator P S φ (Model.simple P p.1) (Model.simple P q.1)) ≫
        ((functor P S).map (Model.incl X p) ⊗ₘ (functor P S).map (Model.incl Y q))

/-- The comparison followed by its native-summand inverse is the identity. -/
@[simp, reassoc (attr := simp)]
theorem tensorator_comp_tensoratorInv (X Y : Model P) :
    tensorator P S φ X Y ≫ tensoratorInv P S φ hS X Y =
      𝟙 ((functor P S).obj X ⊗ (functor P S).obj Y) := by
  classical
  have (a b : ι) : IsIso (tensorator P S φ (Model.simple P a) (Model.simple P b)) :=
    isIso_tensorator_simple P S φ hS a b
  dsimp only [tensoratorInv]
  simp only [Preadditive.comp_sum, ← Category.assoc]
  simp_rw [← tensorator_naturality P S φ]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
  simp_rw [← tensor_sum]
  simp only [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_sum,
    Model.sum_proj_comp_incl, CategoryTheory.Functor.map_id]
  rw [← sum_tensor]
  simp only [← CategoryTheory.Functor.map_sum, Model.sum_proj_comp_incl,
    CategoryTheory.Functor.map_id, tensorHom_id, id_whiskerRight]

/-- The native-summand inverse followed by the comparison is the identity. -/
@[simp, reassoc (attr := simp)]
theorem tensoratorInv_comp_tensorator (X Y : Model P) :
    tensoratorInv P S φ hS X Y ≫ tensorator P S φ X Y =
      𝟙 ((functor P S).obj (Model.tensorObj X Y)) := by
  classical
  have (a b : ι) : IsIso (tensorator P S φ (Model.simple P a) (Model.simple P b)) :=
    isIso_tensorator_simple P S φ hS a b
  dsimp only [tensoratorInv]
  simp only [Preadditive.sum_comp, Category.assoc]
  simp_rw [tensorator_naturality P S φ]
  simp only [IsIso.inv_hom_id_assoc,
    ← Functor.map_comp]
  conv_rhs =>
    rw [← (functor P S).map_id (Model.tensorObj X Y),
      ← Model.sum_tensorHom_proj_comp_tensorHom_incl (P := P) X Y]
  simp only [Functor.map_sum]

/-- The canonical tensor comparison is an isomorphism with the native-summand inverse. -/
def tensoratorIso (X Y : Model P) :
    (functor P S).obj X ⊗ (functor P S).obj Y ≅ (functor P S).obj (Model.tensorObj X Y) where
  hom := tensorator P S φ X Y
  inv := tensoratorInv P S φ hS X Y
  hom_inv_id := tensorator_comp_tensoratorInv P S φ hS X Y
  inv_hom_id := tensoratorInv_comp_tensorator P S φ hS X Y

/-- The isomorphism's forward map is the canonical tensorator. -/
@[simp]
theorem tensoratorIso_hom (X Y : Model P) :
    (tensoratorIso P S φ hS X Y).hom = tensorator P S φ X Y := (rfl)

/-- The isomorphism's inverse is the native-summand comparison. -/
@[simp]
theorem tensoratorIso_inv (X Y : Model P) :
    (tensoratorIso P S φ hS X Y).inv = tensoratorInv P S φ hS X Y := (rfl)

end TauCeti.FSymbols.Reconstruction

/-!
# Associativity of the comparison for the actual extracted datum

The native model associator acts by its actual inverse F-symbol matrix. For the
extracted datum this matrix expresses the target category associator in the chosen
fusion bases; this yields the associativity law for the general tensorator.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] (S : ι → C)

/-- Realizing the native associator reads its actual inverse F-symbol matrix row. -/
theorem incl_comp_functor_map_associator (X Y Z : Model P) (a b c d : ι)
    (x : X.basis a) (y : Y.basis b) (z : Z.basis c) (t : N.Left a b c d) :
    incl P S (Model.tensorObj (Model.tensorObj X Y) Z) d
      ((Model.leftEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), t⟩) ≫
        (functor P S).map (α_ X Y Z).hom =
      ∑ r : N.Right a b c d, P.Finv a b c d r t •
        incl P S (Model.tensorObj X (Model.tensorObj Y Z)) d
          ((Model.rightEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), r⟩) := by
  classical
  rw [incl_comp_functor_map]
  -- `erw` unfolds the tensor basis sigma type so rightEquiv's sum bijection matches.
  erw [← (Model.rightEquiv X Y Z d).symm.sum_comp, Fintype.sum_sigma]
  conv_lhs =>
    arg 2
    ext abc
    rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (a, b, c)]
  · rw [Fintype.sum_eq_single (x, y, z)]
    · apply Finset.sum_congr rfl; intro r _
      simp only [Model.associator_hom_apply, Matrix.submatrix_apply,
        Equiv.apply_symm_apply, Matrix.blockDiagonal'_apply_eq,
        Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, Matrix.transpose_apply]
      -- leftEquiv/rightEquiv reconstruct these fixed grades, vectors and channel indices.
      rfl
    · intro v hv
      simp only [Model.associator_hom_apply, Matrix.submatrix_apply,
        Equiv.apply_symm_apply, Matrix.blockDiagonal'_apply_eq,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hv, ite_false,
        zero_mul, zero_smul, Finset.sum_const_zero]
  · intro abc habc
    simp only [Model.associator_hom_apply, Matrix.submatrix_apply,
      Equiv.apply_symm_apply, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm habc),
      zero_smul, Finset.sum_const_zero]

variable [MonoidalCategory C] [MonoidalPreadditive C] (φ : FusionBasis R S N)

/-- The two left-associated comparisons realize the actual left fusion family. -/
@[reassoc]
theorem incl_tensorHom_comp_whiskerRight_tensorator_comp_tensorator (X Y Z : Model P) (a b c : ι)
    (x : X.basis a) (y : Y.basis b) (z : Z.basis c) :
    ((incl P S X a x ⊗ₘ incl P S Y b y) ⊗ₘ incl P S Z c z) ≫
      (tensorator P S φ X Y ▷ (functor P S).obj Z) ≫
        tensorator P S φ (Model.tensorObj X Y) Z =
      ∑ d, ∑ t : N.Left a b c d, φ.left a b c d t ≫
        incl P S (Model.tensorObj (Model.tensorObj X Y) Z) d
          ((Model.leftEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), t⟩) := by
  classical
  simp only [← Category.assoc, tensorHom_comp_whiskerRight, incl_tensorHom_incl_comp_tensorator,
    sum_tensor, Preadditive.sum_comp]
  simp only [← whiskerRight_comp_tensorHom, Category.assoc, incl_tensorHom_incl_comp_tensorator,
    Preadditive.comp_sum]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, FusionBasis.left_mk, Category.assoc]
  conv_lhs =>
    arg 2
    ext e
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Model.leftEquiv_symm_apply (P := P)]

/-- The two right-associated comparisons realize the actual right fusion family. -/
@[reassoc]
theorem incl_tensorHom_comp_whiskerLeft_tensorator_comp_tensorator (X Y Z : Model P) (a b c : ι)
    (x : X.basis a) (y : Y.basis b) (z : Z.basis c) :
    (incl P S X a x ⊗ₘ (incl P S Y b y ⊗ₘ incl P S Z c z)) ≫
      ((functor P S).obj X ◁ tensorator P S φ Y Z) ≫
        tensorator P S φ X (Model.tensorObj Y Z) =
      ∑ d, ∑ r : N.Right a b c d, φ.right a b c d r ≫
        incl P S (Model.tensorObj X (Model.tensorObj Y Z)) d
          ((Model.rightEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), r⟩) := by
  classical
  simp only [← Category.assoc, tensorHom_comp_whiskerLeft, incl_tensorHom_incl_comp_tensorator,
    tensor_sum, Preadditive.sum_comp]
  simp only [← whiskerLeft_comp_tensorHom, Category.assoc, incl_tensorHom_incl_comp_tensorator,
    Preadditive.comp_sum]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, FusionBasis.right_mk, Category.assoc]
  conv_lhs =>
    arg 2
    ext f
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Model.rightEquiv_symm_apply (P := P)]

/-- Threefold realized tensor maps are determined by their native inclusion triples. -/
@[ext]
theorem tensor_triple_hom_ext {X Y Z : Model P} {W : C}
    {f g : ((functor P S).obj X ⊗ (functor P S).obj Y) ⊗ (functor P S).obj Z ⟶ W}
    (h : ∀ a b c (x : X.basis a) (y : Y.basis b) (z : Z.basis c),
      ((incl P S X a x ⊗ₘ incl P S Y b y) ⊗ₘ incl P S Z c z) ≫ f =
        ((incl P S X a x ⊗ₘ incl P S Y b y) ⊗ₘ incl P S Z c z) ≫ g) : f = g := by
  apply mapped_incl_hom_ext P S
    (tensorLeft ((functor P S).obj X ⊗ (functor P S).obj Y))
  intro c z
  apply mapped_incl_hom_ext P S
    ((tensorLeft ((functor P S).obj X)).comp (tensorRight (S c)))
  intro b y
  apply mapped_incl_hom_ext P S ((tensorRight (S b)).comp (tensorRight (S c)))
  intro a x
  -- Tensor-left/right maps are whiskerings; tensorHom_def expands their composition.
  simpa only [Functor.comp_map, tensorLeft, tensorRight, curriedTensor_obj_map,
    curriedTensor_map_app,
    Functor.flip_obj_map,
    tensorHom_def, comp_whiskerRight, Category.assoc] using h a b c x y z

variable [MonoidalLinear R C] (hS : IsSplitSimpleFamily R S)

/-- A left fusion sum followed by the realized associator is the target associator and right sum. -/
theorem sum_left_comp_incl_comp_functor_map_associator
    (X Y Z : Model (φ.fSymbols hS).toPreFSymbols) (a b c : ι)
    (x : X.basis a) (y : Y.basis b) (z : Z.basis c) :
    (∑ d, ∑ t : N.Left a b c d, φ.left a b c d t ≫
      incl (φ.fSymbols hS).toPreFSymbols S (Model.tensorObj (Model.tensorObj X Y) Z) d
        ((Model.leftEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), t⟩)) ≫
          (functor (φ.fSymbols hS).toPreFSymbols S).map (α_ X Y Z).hom =
      (α_ (S a) (S b) (S c)).hom ≫
        ∑ d, ∑ r : N.Right a b c d, φ.right a b c d r ≫
          incl (φ.fSymbols hS).toPreFSymbols S (Model.tensorObj X (Model.tensorObj Y Z)) d
            ((Model.rightEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), r⟩) := by
  classical
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  apply Finset.sum_congr rfl
  intro d _
  conv_lhs =>
    arg 2
    ext t
    rw [incl_comp_functor_map_associator (φ.fSymbols hS).toPreFSymbols
      S X Y Z a b c d x y z t]
    simp only [Preadditive.comp_sum, Linear.comp_smul]
  conv_rhs =>
    arg 2
    ext r
    rw [← Category.assoc, φ.associator_comp_right_eq_fSymbols hS]
    simp only [Preadditive.sum_comp, Linear.smul_comp]
  exact Finset.sum_comm

/-- Reconstruction of the actual extracted datum has an associative tensor comparison. -/
theorem tensorator_associativity
    (X Y Z : Model (φ.fSymbols hS).toPreFSymbols) :
    (tensorator (φ.fSymbols hS).toPreFSymbols S φ X Y ▷
      (functor (φ.fSymbols hS).toPreFSymbols S).obj Z) ≫
      tensorator (φ.fSymbols hS).toPreFSymbols S φ (Model.tensorObj X Y) Z ≫
      (functor (φ.fSymbols hS).toPreFSymbols S).map (α_ X Y Z).hom =
    (α_ ((functor (φ.fSymbols hS).toPreFSymbols S).obj X)
      ((functor (φ.fSymbols hS).toPreFSymbols S).obj Y)
      ((functor (φ.fSymbols hS).toPreFSymbols S).obj Z)).hom ≫
      ((functor (φ.fSymbols hS).toPreFSymbols S).obj X ◁
        tensorator (φ.fSymbols hS).toPreFSymbols S φ Y Z) ≫
        tensorator (φ.fSymbols hS).toPreFSymbols S φ X (Model.tensorObj Y Z) := by
  apply tensor_triple_hom_ext _ S
  intro a b c x y z
  rw [incl_tensorHom_comp_whiskerRight_tensorator_comp_tensorator_assoc,
    associator_naturality_assoc, incl_tensorHom_comp_whiskerLeft_tensorator_comp_tensorator]
  exact sum_left_comp_incl_comp_functor_map_associator S φ hS X Y Z a b c x y z

end TauCeti.FSymbols.Reconstruction

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  (S : ι → C) (φ : FusionBasis R S N)
/-- The unit comparison followed by the canonical unit projection is the chosen unit map. -/
@[simp, reassoc (attr := simp)]
theorem unitComparisonIso_hom_comp_proj :
    (unitComparisonIso P S φ).hom ≫ proj P S (Model.simple P N.unit) N.unit default =
      φ.unitIso.hom := by
  simp [unitComparisonIso]

/-- The inverse unit comparison is the canonical unit projection followed by the unit inverse. -/
@[simp]
theorem unitComparisonIso_inv :
    (unitComparisonIso P S φ).inv =
      proj P S (Model.simple P N.unit) N.unit default ≫ φ.unitIso.inv := by
  simp only [unitComparisonIso, Iso.trans_inv, Iso.symm_inv, simpleIso_hom]

variable [MonoidalPreadditive C]

omit [MonoidalPreadditive C] in
/-- The actual left unit axiom on a simple model object. -/
@[reassoc]
theorem tensorator_simple_left_unitality (a : ι) :
    ((unitComparisonIso P S φ).hom ▷ (functor P S).obj (Model.simple P a)) ≫
      tensorator P S φ (𝟙_ (Model P)) (Model.simple P a) ≫
       (functor P S).map (λ_ (Model.simple P a)).hom =
        (λ_ ((functor P S).obj (Model.simple P a))).hom := by
  -- Model.tensorUnit_eq is rfl; change the whole carrier without abstracting unitComparisonIso.
  change ((unitComparisonIso P S φ).hom ▷ (functor P S).obj (Model.simple P a)) ≫
    tensorator P S φ (Model.simple P N.unit) (Model.simple P a) ≫
      (functor P S).map (λ_ (Model.simple P a)).hom =
        (λ_ ((functor P S).obj (Model.simple P a))).hom
  apply (cancel_mono (simpleIso P S a).hom).mp
  simp only [Category.assoc]
  rw [tensorator_simple_unitLeft]
  simp only [tensorHom_def, Category.assoc]
  rw [← comp_whiskerRight_assoc, simpleIso_hom P S N.unit,
    unitComparisonIso_hom_comp_proj,
    ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id]
  simpa only [id_whiskerRight, Category.id_comp] using
    (leftUnitor_naturality (simpleIso P S a).hom)
omit [MonoidalPreadditive C] in
/-- The actual right unit axiom on a simple model object. -/
@[reassoc]
theorem tensorator_simple_right_unitality (a : ι) :
    ((functor P S).obj (Model.simple P a) ◁ (unitComparisonIso P S φ).hom) ≫
      tensorator P S φ (Model.simple P a) (𝟙_ (Model P)) ≫
       (functor P S).map (ρ_ (Model.simple P a)).hom =
        (ρ_ ((functor P S).obj (Model.simple P a))).hom := by
  -- Model.tensorUnit_eq is rfl; change the whole carrier without abstracting unitComparisonIso.
  change ((functor P S).obj (Model.simple P a) ◁ (unitComparisonIso P S φ).hom) ≫
    tensorator P S φ (Model.simple P a) (Model.simple P N.unit) ≫
      (functor P S).map (ρ_ (Model.simple P a)).hom =
        (ρ_ ((functor P S).obj (Model.simple P a))).hom
  apply (cancel_mono (simpleIso P S a).hom).mp
  simp only [Category.assoc]
  rw [tensorator_simple_unitRight]
  simp only [tensorHom_def, Category.assoc]
  -- The normalized simple-unit endpoint is definitionally the model unit (Model.tensorUnit_eq).
  erw [whisker_exchange_assoc (simpleIso P S a).hom (unitComparisonIso P S φ).hom,
    ← whiskerLeft_comp_assoc, simpleIso_hom P S N.unit,
    unitComparisonIso_hom_comp_proj,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id]
  simpa only [whiskerLeft_id, Category.id_comp] using
    (rightUnitor_naturality (simpleIso P S a).hom)
end TauCeti.FSymbols.Reconstruction

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι} (P : PreFSymbols R N)
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  (S : ι → C) (φ : FusionBasis R S N)



variable [MonoidalPreadditive C] [MonoidalLinear R C]
/-- The left-unit composite is natural in every native model map. -/
@[reassoc]
theorem tensorator_left_unit_naturality {X Y : Model P} (f : X ⟶ Y) :
    (𝟙_ C ◁ (functor P S).map f) ≫
      ((unitComparisonIso P S φ).hom ▷ (functor P S).obj Y) ≫
      tensorator P S φ (𝟙_ (Model P)) Y ≫ (functor P S).map (λ_ Y).hom =
    ((unitComparisonIso P S φ).hom ▷ (functor P S).obj X) ≫
      tensorator P S φ (𝟙_ (Model P)) X ≫ (functor P S).map (λ_ X).hom ≫
        (functor P S).map f := by
  have hn := tensorator_naturality P S φ (𝟙 (𝟙_ (Model P))) f
  have hu := congrArg ((functor P S).map) (Model.leftUnitor_naturality f)
  simp only [Functor.map_comp] at hu
  have hn' : ((functor P S).obj (𝟙_ (Model P)) ◁ (functor P S).map f) ≫
      tensorator P S φ (𝟙_ (Model P)) Y =
      tensorator P S φ (𝟙_ (Model P)) X ≫
        (functor P S).map (𝟙 (𝟙_ (Model P)) ⊗ₘ f) := by
    simpa only [(functor P S).map_id, id_tensorHom] using hn
  have hex : (𝟙_ C ◁ (functor P S).map f) ≫
      ((unitComparisonIso P S φ).hom ▷ (functor P S).obj Y) =
      ((unitComparisonIso P S φ).hom ▷ (functor P S).obj X) ≫
        ((functor P S).obj (𝟙_ (Model P)) ◁ (functor P S).map f) :=
    whisker_exchange ((unitComparisonIso P S φ).hom) ((functor P S).map f)
  rw [← Category.assoc, ← Category.assoc, hex]
  simp only [Category.assoc]
  rw [← Category.assoc _ _ ((functor P S).map (λ_ Y).hom), hn',
    Category.assoc, hu]
/-- The actual left unit axiom holds on every native model object. -/
@[reassoc (attr := simp)]
theorem tensorator_left_unitality (X : Model P) :
    ((unitComparisonIso P S φ).hom ▷ (functor P S).obj X) ≫
      tensorator P S φ (𝟙_ (Model P)) X ≫ (functor P S).map (λ_ X).hom =
        (λ_ ((functor P S).obj X)).hom := by
  apply (cancel_epi (λ_ ((functor P S).obj X)).inv).mp
  apply functor_incl_hom_ext P S
  intro p
  rw [leftUnitor_inv_naturality_assoc, tensorator_left_unit_naturality,
    tensorator_simple_left_unitality_assoc]
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
/-- The right-unit composite is natural in every native model map. -/
@[reassoc]
theorem tensorator_right_unit_naturality {X Y : Model P} (f : X ⟶ Y) :
    ((functor P S).map f ▷ 𝟙_ C) ≫
      ((functor P S).obj Y ◁ (unitComparisonIso P S φ).hom) ≫
      tensorator P S φ Y (𝟙_ (Model P)) ≫ (functor P S).map (ρ_ Y).hom =
    ((functor P S).obj X ◁ (unitComparisonIso P S φ).hom) ≫
      tensorator P S φ X (𝟙_ (Model P)) ≫ (functor P S).map (ρ_ X).hom ≫
        (functor P S).map f := by
  have hn := tensorator_naturality P S φ f (𝟙 (𝟙_ (Model P)))
  have hu := congrArg ((functor P S).map) (Model.rightUnitor_naturality f)
  simp only [Functor.map_comp] at hu
  have hn' : ((functor P S).map f ▷ (functor P S).obj (𝟙_ (Model P))) ≫
      tensorator P S φ Y (𝟙_ (Model P)) =
      tensorator P S φ X (𝟙_ (Model P)) ≫
        (functor P S).map (f ⊗ₘ 𝟙 (𝟙_ (Model P))) := by
    simpa only [(functor P S).map_id, tensorHom_id] using hn
  have hex : ((functor P S).map f ▷ 𝟙_ C) ≫
      ((functor P S).obj Y ◁ (unitComparisonIso P S φ).hom) =
      ((functor P S).obj X ◁ (unitComparisonIso P S φ).hom) ≫
        ((functor P S).map f ▷ (functor P S).obj (𝟙_ (Model P))) :=
    (whisker_exchange ((functor P S).map f) ((unitComparisonIso P S φ).hom)).symm
  rw [← Category.assoc, ← Category.assoc, hex]
  simp only [Category.assoc]
  rw [← Category.assoc _ _ ((functor P S).map (ρ_ Y).hom), hn',
    Category.assoc, hu]
/-- The actual right unit axiom holds on every native model object. -/
@[reassoc (attr := simp)]
theorem tensorator_right_unitality (X : Model P) :
    ((functor P S).obj X ◁ (unitComparisonIso P S φ).hom) ≫
      tensorator P S φ X (𝟙_ (Model P)) ≫ (functor P S).map (ρ_ X).hom =
        (ρ_ ((functor P S).obj X)).hom := by
  apply (cancel_epi (ρ_ ((functor P S).obj X)).inv).mp
  apply functor_incl_hom_ext P S
  intro p
  rw [rightUnitor_inv_naturality_assoc, tensorator_right_unit_naturality,
    tensorator_simple_right_unitality_assoc]
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
end TauCeti.FSymbols.Reconstruction

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Reconstruction
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι}
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear R C]
  (S : ι → C) (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)
/-- The proved comparison data forms the actual native monoidal core. -/
def extractedCoreMonoidal : (functor (φ.fSymbols hS).toPreFSymbols S).CoreMonoidal where
  εIso := unitComparisonIso _ S φ
  μIso := tensoratorIso _ S φ hS
  μIso_hom_natural_left {X Y} f Z := by
    simp only [tensoratorIso_hom]
    have hn := tensorator_naturality (φ.fSymbols hS).toPreFSymbols S φ f (𝟙 Z)
    simpa only [(functor (φ.fSymbols hS).toPreFSymbols S).map_id, tensorHom_id] using hn
  μIso_hom_natural_right {X Y} Z f := by
    simp only [tensoratorIso_hom]
    have hn := tensorator_naturality (φ.fSymbols hS).toPreFSymbols S φ (𝟙 Z) f
    simpa only [(functor (φ.fSymbols hS).toPreFSymbols S).map_id, id_tensorHom] using hn
  associativity X Y Z := by
    simp only [tensoratorIso_hom]
    exact tensorator_associativity S φ hS X Y Z
  left_unitality X := by
    simp only [tensoratorIso_hom]
    exact (tensorator_left_unitality _ S φ X).symm
  right_unitality X := by
    simp only [tensoratorIso_hom]
    exact (tensorator_right_unitality _ S φ X).symm
/-- Realization of the actual extracted datum has a proved monoidal structure. -/
@[instance_reducible]
def extractedMonoidal : (functor (φ.fSymbols hS).toPreFSymbols S).Monoidal :=
  (extractedCoreMonoidal S φ hS).toMonoidal
/-- The native monoidal unit map is the proved reconstruction comparison. -/
@[simp]
theorem extractedMonoidal_ε :
    letI := extractedMonoidal S φ hS
    CategoryTheory.Functor.LaxMonoidal.ε (functor (φ.fSymbols hS).toPreFSymbols S) =
      (unitComparisonIso (φ.fSymbols hS).toPreFSymbols S φ).hom := by
  simp only [extractedCoreMonoidal,
    CategoryTheory.Functor.CoreMonoidal.toLaxMonoidal_ε]
/-- The native monoidal tensor map is the proved general reconstruction tensorator. -/
@[simp]
theorem extractedMonoidal_μ (X Y : Model (φ.fSymbols hS).toPreFSymbols) :
    letI := extractedMonoidal S φ hS
    CategoryTheory.Functor.LaxMonoidal.μ (functor (φ.fSymbols hS).toPreFSymbols S) X Y =
      tensorator (φ.fSymbols hS).toPreFSymbols S φ X Y := by
  simp only [CategoryTheory.Functor.CoreMonoidal.toLaxMonoidal_μ]
  exact tensoratorIso_hom _ S φ hS X Y
/-- The native oplax unit map is the inverse reconstruction unit comparison. -/
@[simp]
theorem extractedMonoidal_η :
    letI := extractedMonoidal S φ hS
    CategoryTheory.Functor.OplaxMonoidal.η (functor (φ.fSymbols hS).toPreFSymbols S) =
      (unitComparisonIso (φ.fSymbols hS).toPreFSymbols S φ).inv := by
  simp only [extractedCoreMonoidal,
    CategoryTheory.Functor.CoreMonoidal.toOplaxMonoidal_η]
/-- The native oplax tensor map is the inverse general reconstruction tensorator. -/
@[simp]
theorem extractedMonoidal_δ (X Y : Model (φ.fSymbols hS).toPreFSymbols) :
    letI := extractedMonoidal S φ hS
    CategoryTheory.Functor.OplaxMonoidal.δ (functor (φ.fSymbols hS).toPreFSymbols S) X Y =
      tensoratorInv (φ.fSymbols hS).toPreFSymbols S φ hS X Y := by
  simp only [CategoryTheory.Functor.CoreMonoidal.toOplaxMonoidal_δ]
  exact tensoratorIso_inv _ S φ hS X Y
end TauCeti.FSymbols.Reconstruction

namespace TauCeti.FSymbols.Reconstruction

open CategoryTheory CategoryTheory.Limits
universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι}
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear R C]
  (S : ι → C) (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)

/-- The actual reconstruction equivalence has the proved forward monoidal structure. -/
@[instance_reducible]
instance extractedEquivalenceMonoidal :
    (equivalence (φ.fSymbols hS).toPreFSymbols S hS).functor.Monoidal :=
  letI := extractedMonoidal S φ hS
  CategoryTheory.Functor.Monoidal.transport
    (eqToIso (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS).symm)

/-- The reconstruction equivalence's unit map is the native unit comparison. -/
@[simp]
theorem extractedEquivalenceMonoidal_ε :
    letI := extractedEquivalenceMonoidal S φ hS
    CategoryTheory.Functor.LaxMonoidal.ε
      (equivalence (φ.fSymbols hS).toPreFSymbols S hS).functor =
        (unitComparisonIso (φ.fSymbols hS).toPreFSymbols S φ).hom ≫
          eqToHom (congrArg (fun F => F.obj (𝟙_ (Model (φ.fSymbols hS).toPreFSymbols)))
            (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS)).symm := by
  let := extractedMonoidal S φ hS
  rw [CategoryTheory.Functor.Monoidal.transport_ε, extractedMonoidal_ε]
  simp only [eqToIso.hom, eqToHom_app]

/-- The reconstruction equivalence's tensor map is the native general tensorator. -/
@[simp]
theorem extractedEquivalenceMonoidal_μ (X Y : Model (φ.fSymbols hS).toPreFSymbols) :
    letI := extractedEquivalenceMonoidal S φ hS
    CategoryTheory.Functor.LaxMonoidal.μ
      (equivalence (φ.fSymbols hS).toPreFSymbols S hS).functor X Y =
        (eqToHom (congrArg (fun F => F.obj X)
          (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS)) ⊗ₘ
          eqToHom (congrArg (fun F => F.obj Y)
            (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS))) ≫
          tensorator (φ.fSymbols hS).toPreFSymbols S φ X Y ≫
            eqToHom (congrArg (fun F => F.obj (X ⊗ Y))
              (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS)).symm := by
  let := extractedMonoidal S φ hS
  rw [CategoryTheory.Functor.Monoidal.transport_μ, extractedMonoidal_μ]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_app]

/-- The equivalence's oplax unit map is the inverse comparison with its explicit object cast. -/
@[simp]
theorem extractedEquivalenceMonoidal_η :
    letI := extractedEquivalenceMonoidal S φ hS
    CategoryTheory.Functor.OplaxMonoidal.η
      (equivalence (φ.fSymbols hS).toPreFSymbols S hS).functor =
        eqToHom (congrArg (fun F => F.obj (𝟙_ (Model (φ.fSymbols hS).toPreFSymbols)))
          (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS)) ≫
            (unitComparisonIso (φ.fSymbols hS).toPreFSymbols S φ).inv := by
  let := extractedMonoidal S φ hS
  rw [CategoryTheory.Functor.Monoidal.transport_η, extractedMonoidal_η]
  simp only [eqToIso.inv, eqToHom_app]

/-- The equivalence's oplax tensor map retains the inverse tensorator and all object casts. -/
@[simp]
theorem extractedEquivalenceMonoidal_δ (X Y : Model (φ.fSymbols hS).toPreFSymbols) :
    letI := extractedEquivalenceMonoidal S φ hS
    CategoryTheory.Functor.OplaxMonoidal.δ
      (equivalence (φ.fSymbols hS).toPreFSymbols S hS).functor X Y =
        eqToHom (congrArg (fun F => F.obj (X ⊗ Y))
          (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS)) ≫
            tensoratorInv (φ.fSymbols hS).toPreFSymbols S φ hS X Y ≫
              (eqToHom (congrArg (fun F => F.obj X)
                (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS)).symm ⊗ₘ
                eqToHom (congrArg (fun F => F.obj Y)
                  (equivalence_functor (φ.fSymbols hS).toPreFSymbols S hS)).symm) := by
  let := extractedMonoidal S φ hS
  rw [CategoryTheory.Functor.Monoidal.transport_δ, extractedMonoidal_δ]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_app]

end TauCeti.FSymbols.Reconstruction
