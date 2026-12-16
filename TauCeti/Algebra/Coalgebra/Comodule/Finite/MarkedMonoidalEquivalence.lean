/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Tensor.Intertwiner
public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction

/-!
# Marked monoidal equivalences with finite comodules

A comparison with a strong monoidal fibre functor specifies the underlying tensor and unit
comparisons of a functor into finite comodules. Tensor colinearity is the substantive
hypothesis. Essential surjectivity then forces the marked unit comparison to be colinear.
This permits lifting the monoidal structure while retaining the given fibre comparison.
The construction works over a commutative semiring. The comparison of underlying spaces,
`CategoryTheory.Functor.fiberTensorEquiv`, needs only a coalgebra, with no multiplication; it
carries the associator, left unitor and (for a braided fibre functor) braiding of `C` to the
ordinary ones, with the unit identified with the base by `CategoryTheory.Functor.fiberUnitEquiv`.
For a commutative bialgebra the construction also preserves a braided fibre marking. Scalar
markings of the identity compute the effect of rescaling the chosen fibre comparison.

The tensor lift uses `TauCeti.FGComoduleCat.isoOfLinearEquiv`; the coherence proofs use
Mathlib's `Functor.Monoidal.transport` through the faithful forgetful functor. Applied to an
equivalence, `markedMonoidal` combines with `Equivalence.inverseMonoidal` to make both
functors monoidal. The argument follows Deligne–Milne, *Tannakian categories*, Proposition 2.16.

Tensor colinearity is detected by matrix coefficients: when the fibres are projective, for
instance over a field, `CategoryTheory.Functor.markedTensorColinear_iff_markedTensorCoefficientMul`
identifies it with the multiplication identity `Functor.MarkedTensorCoefficientMul` on the pure
matrix coefficients of the fibre tensor; this specializes
`LinearEquiv.map_coact_tensor_iff_matrixCoefficient` to `Functor.fiberTensorEquiv`. Given
projective fibres and this identity, the reverse implication supplies tensor colinearity to
`Functor.markedMonoidal` for an essentially surjective marked functor, and to
`Functor.markedBraided` for a commutative bialgebra and a braided fibre functor. For an equivalence
`E : C ≌ FGComoduleCat k B`, tensor colinearity gives `Equivalence.markedInverseMonoidal`, and for
a commutative bialgebra and a braided fibre functor it gives `Equivalence.markedInverseBraided`.
The tensor and unit maps keep the formulas prescribed by the marking. The theorem
`Functor.markedMonoidal_ext` shows that any two monoidal structures on a marked functor `E`
making the marking monoidal coincide.
-/

public section

attribute [local instance] TauCeti.Comodule.tensor

open CategoryTheory MonoidalCategory
open TauCeti TauCeti.FGComoduleCat
open scoped TensorProduct

namespace CategoryTheory.Functor

universe u v w w'

section Coalgebra

variable {k : Type u} [CommSemiring k] {B : Type v} [AddCommMonoid B] [Module k B] [Coalgebra k B]
variable {C : Type w} [Category.{w'} C] [MonoidalCategory C]
variable (E : C ⥤ FGComoduleCat.{u, v, u} k B)
variable (ω : C ⥤ SemimoduleCat.{u} k) [ω.Monoidal]
variable (θ : E ⋙ forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k) ≅ ω)

/-- The identification of the ordinary tensor product of the spaces underlying `E X` and `E Y`
with the space underlying `E (X ⊗ Y)`, prescribed by a marking `θ` of a monoidal fibre
functor `ω`. -/
noncomputable def fiberTensorEquiv (X Y : C) : E.obj X ⊗[k] E.obj Y ≃ₗ[k] E.obj (X ⊗ Y) :=
  (tensorIso (θ.app X) (θ.app Y) ≪≫ Functor.Monoidal.μIso ω X Y ≪≫
    (θ.app (X ⊗ Y)).symm).toLinearEquivₛ

/-- On pure tensors, the prescribed identification is the fibre tensorator conjugated by the
marking. -/
theorem fiberTensorEquiv_tmul (X Y : C) (m : E.obj X) (n : E.obj Y) :
    E.fiberTensorEquiv ω θ X Y (m ⊗ₜ[k] n) =
      (θ.inv.app (X ⊗ Y)).hom ((Functor.LaxMonoidal.μ ω X Y).hom
        ((θ.hom.app X).hom m ⊗ₜ[k] (θ.hom.app Y).hom n)) :=
  (rfl)

/-- The prescribed identification is natural in both variables. -/
theorem map_fiberTensorEquiv {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (E.map (f ⊗ₘ g)).hom.toLinearMap ∘ₗ (E.fiberTensorEquiv ω θ X Y).toLinearMap =
      (E.fiberTensorEquiv ω θ X' Y').toLinearMap ∘ₗ
        TensorProduct.map (E.map f).hom.toLinearMap (E.map g).hom.toLinearMap := by
  let U := forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)
  have h : ((θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ Functor.LaxMonoidal.μ ω X Y ≫ θ.inv.app (X ⊗ Y)) ≫
        U.map (E.map (f ⊗ₘ g)) =
      (U.map (E.map f) ⊗ₘ U.map (E.map g)) ≫
        (θ.hom.app X' ⊗ₘ θ.hom.app Y') ≫ Functor.LaxMonoidal.μ ω X' Y' ≫
          θ.inv.app (X' ⊗ Y') := by
    have h₁ := θ.inv.naturality (f ⊗ₘ g)
    have h₂ := θ.hom.naturality f
    have h₃ := θ.hom.naturality g
    simp only [Functor.comp_map] at h₁ h₂ h₃
    rw [Category.assoc, Category.assoc, ← h₁, ← Functor.LaxMonoidal.μ_natural_assoc,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h₂, h₃]
  have h' := congrArg SemimoduleCat.Hom.hom h
  rw [SemimoduleCat.hom_comp, SemimoduleCat.hom_comp] at h'
  -- What remains is definitional: the underlying maps of `fiberTensorEquiv` and of `U.map`.
  exact h'

/-- The naturality of the prescribed identification, evaluated at a pure tensor. -/
theorem map_fiberTensorEquiv_tmul {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (x : E.obj X) (y : E.obj Y) :
    (E.map (f ⊗ₘ g)).hom.toLinearMap (E.fiberTensorEquiv ω θ X Y (x ⊗ₜ[k] y)) =
      E.fiberTensorEquiv ω θ X' Y'
        ((E.map f).hom.toLinearMap x ⊗ₜ[k] (E.map g).hom.toLinearMap y) :=
  LinearMap.congr_fun (E.map_fiberTensorEquiv ω θ f g) (x ⊗ₜ[k] y)

omit [MonoidalCategory C] [ω.Monoidal] in
private theorem marking_hom_map_apply {X Y : C} (f : X ⟶ Y) (x : E.obj X) :
    (θ.hom.app Y).hom ((E.map f).hom.toLinearMap x) = (ω.map f).hom ((θ.hom.app X).hom x) :=
  congrArg (fun g => g.hom x) (θ.hom.naturality f)

omit [MonoidalCategory C] [ω.Monoidal] in
private theorem marking_hom_app_injective (X : C) : Function.Injective (θ.hom.app X).hom :=
  fun a b h => by simpa using congrArg (θ.inv.app X).hom h

omit [MonoidalCategory C] [ω.Monoidal] in
private theorem marking_hom_inv_app_apply (X : C) (v : ω.obj X) :
    (θ.hom.app X).hom ((θ.inv.app X).hom v) = v :=
  SemimoduleCat.hom_inv_apply (θ.app X) v

/-- Under the marking, the prescribed identification is the tensorator of `ω`. -/
theorem marking_hom_fiberTensorEquiv_tmul (X Y : C) (x : E.obj X) (y : E.obj Y) :
    (θ.hom.app (X ⊗ Y)).hom (E.fiberTensorEquiv ω θ X Y (x ⊗ₜ[k] y)) =
      (Functor.LaxMonoidal.μ ω X Y).hom ((θ.hom.app X).hom x ⊗ₜ[k] (θ.hom.app Y).hom y) := by
  rw [fiberTensorEquiv_tmul, marking_hom_inv_app_apply]

/-- The prescribed identifications carry the associator of `C` to the ordinary associator. -/
theorem map_associator_fiberTensorEquiv (X Y Z : C) (x : E.obj X) (y : E.obj Y)
    (z : E.obj Z) :
    (E.map (α_ X Y Z).hom).hom.toLinearMap (E.fiberTensorEquiv ω θ (X ⊗ Y) Z
        (E.fiberTensorEquiv ω θ X Y (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      E.fiberTensorEquiv ω θ X (Y ⊗ Z) (x ⊗ₜ[k] E.fiberTensorEquiv ω θ Y Z (y ⊗ₜ[k] z)) := by
  apply marking_hom_app_injective E ω θ
  rw [marking_hom_map_apply, marking_hom_fiberTensorEquiv_tmul,
    marking_hom_fiberTensorEquiv_tmul, marking_hom_fiberTensorEquiv_tmul,
    marking_hom_fiberTensorEquiv_tmul]
  -- Evaluate the associativity axiom of `ω` at a pure tensor; composites, whiskerings and the
  -- associator of semimodules act on pure tensors by definition.
  exact congrArg (fun g => g.hom (((θ.hom.app X).hom x ⊗ₜ[k] (θ.hom.app Y).hom y) ⊗ₜ[k]
    (θ.hom.app Z).hom z)) (Functor.LaxMonoidal.associativity ω X Y Z)

/-- The identification of the space underlying `E (𝟙_ C)` with the base semiring, prescribed
by a marking `θ` of a monoidal fibre functor `ω`. -/
noncomputable def fiberUnitEquiv : E.obj (𝟙_ C) ≃ₗ[k] k :=
  (θ.app (𝟙_ C) ≪≫ (Functor.Monoidal.εIso ω).symm).toLinearEquivₛ

/-- The unit identification is the marking followed by the inverse unit map of `ω`. -/
theorem fiberUnitEquiv_apply (u : E.obj (𝟙_ C)) :
    E.fiberUnitEquiv ω θ u = (Functor.OplaxMonoidal.η ω).hom ((θ.hom.app (𝟙_ C)).hom u) :=
  (rfl)

/-- The inverse unit identification is the unit map of `ω` followed by the inverse marking. -/
theorem fiberUnitEquiv_symm_apply (r : k) :
    (E.fiberUnitEquiv ω θ).symm r = (θ.inv.app (𝟙_ C)).hom ((Functor.LaxMonoidal.ε ω).hom r) :=
  (rfl)

/-- The prescribed identifications carry the left unitor of `C` to scalar multiplication. -/
theorem map_leftUnitor_fiberTensorEquiv (X : C) (u : E.obj (𝟙_ C)) (x : E.obj X) :
    (E.map (λ_ X).hom).hom.toLinearMap (E.fiberTensorEquiv ω θ (𝟙_ C) X (u ⊗ₜ[k] x)) =
      E.fiberUnitEquiv ω θ u • x := by
  obtain ⟨r, rfl⟩ := (E.fiberUnitEquiv ω θ).symm.surjective u
  apply marking_hom_app_injective E ω θ
  rw [marking_hom_map_apply, marking_hom_fiberTensorEquiv_tmul, LinearEquiv.apply_symm_apply,
    LinearMap.map_smul_of_tower, fiberUnitEquiv_symm_apply, marking_hom_inv_app_apply]
  -- Evaluate the left unitality axiom of `ω` at a pure tensor; composites, whiskerings and the
  -- left unitor of semimodules act on pure tensors by definition.
  exact (congrArg (fun g => g.hom (r ⊗ₜ[k] (θ.hom.app X).hom x))
    (Functor.LaxMonoidal.left_unitality ω X)).symm

end Coalgebra

section Braided

variable {k : Type u} [CommSemiring k] {B : Type v} [AddCommMonoid B] [Module k B] [Coalgebra k B]
variable {C : Type w} [Category.{w'} C] [MonoidalCategory C] [BraidedCategory C]
variable (E : C ⥤ FGComoduleCat.{u, v, u} k B)
variable (ω : C ⥤ SemimoduleCat.{u} k) [ω.Braided]
variable (θ : E ⋙ forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k) ≅ ω)

/-- For a braided fibre functor, the prescribed identifications carry the braiding of `C` to the
ordinary flip. -/
theorem map_braiding_fiberTensorEquiv (X Y : C) (x : E.obj X) (y : E.obj Y) :
    (E.map (β_ X Y).hom).hom.toLinearMap (E.fiberTensorEquiv ω θ X Y (x ⊗ₜ[k] y)) =
      E.fiberTensorEquiv ω θ Y X (y ⊗ₜ[k] x) := by
  apply marking_hom_app_injective E ω θ
  rw [marking_hom_map_apply, marking_hom_fiberTensorEquiv_tmul, marking_hom_fiberTensorEquiv_tmul]
  -- Evaluate the braiding axiom of `ω` at a pure tensor; composites and the braiding of
  -- semimodules act on pure tensors by definition.
  exact congrArg (fun g => g.hom ((θ.hom.app X).hom x ⊗ₜ[k] (θ.hom.app Y).hom y))
    (Functor.LaxBraided.braided (F := ω) X Y)

end Braided

variable {k : Type u} [CommSemiring k] {B : Type v} [Semiring B] [Bialgebra k B]
variable {C : Type w} [Category.{w'} C] [MonoidalCategory C]
variable (E : C ⥤ FGComoduleCat.{u, v, u} k B)
variable (ω : C ⥤ SemimoduleCat.{u} k) [ω.Monoidal]

variable (θ : E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)) ≅ ω)

/-- The tensor comparison specified by a marking of the underlying fibre functor. -/
noncomputable def markedTensorIso (X Y : C) :
    (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).obj (E.obj X ⊗ E.obj Y)
    ≅ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).obj (E.obj (X ⊗ Y)) :=
  (Functor.Monoidal.μIso (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)) (E.obj X)
    (E.obj Y)).symm ≪≫
    tensorIso (θ.app X) (θ.app Y) ≪≫ Functor.Monoidal.μIso ω X Y ≪≫ (θ.app (X ⊗ Y)).symm

/-- The marked tensor map is the fibre tensorator conjugated by the marking. -/
theorem markedTensorIso_hom (X Y : C) :
    (markedTensorIso E ω θ X Y).hom =
      Functor.OplaxMonoidal.δ
          (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)) (E.obj X) (E.obj Y) ≫
        (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ Functor.LaxMonoidal.μ ω X Y ≫
          θ.inv.app (X ⊗ Y) :=
  (rfl)

/-- Over a bialgebra, the marked tensor comparison is the identification of underlying spaces
prescribed by the marking. -/
theorem markedTensorIso_hom_hom (X Y : C) :
    (E.markedTensorIso ω θ X Y).hom.hom = (E.fiberTensorEquiv ω θ X Y).toLinearMap := by
  rw [markedTensorIso_hom, FGComoduleCat.forget₂_semimoduleCat_δ]
  -- The forgetful comparison is the identity, so both sides are the same composite.
  rfl

/-- Over a bialgebra, the inverse marked tensor comparison is the inverse of the identification
of underlying spaces prescribed by the marking. -/
theorem markedTensorIso_inv_hom (X Y : C) :
    (E.markedTensorIso ω θ X Y).inv.hom = (E.fiberTensorEquiv ω θ X Y).symm.toLinearMap := by
  refine LinearMap.ext fun z => (E.fiberTensorEquiv ω θ X Y).injective ?_
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, ← LinearEquiv.coe_toLinearMap,
    ← markedTensorIso_hom_hom]
  exact SemimoduleCat.hom_inv_apply (E.markedTensorIso ω θ X Y) z

/-- The unit comparison specified by the same marking. -/
noncomputable def markedUnitIso : (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).obj
      (𝟙_ (FGComoduleCat.{u, v, u} k B)) ≅
    (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).obj (E.obj (𝟙_ C)) :=
  (Functor.Monoidal.εIso (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k))).symm
    ≪≫ Functor.Monoidal.εIso ω ≪≫ (θ.app (𝟙_ C)).symm

/-- The marked unit map is the fibre unit map followed by the inverse marking. -/
theorem markedUnitIso_hom :
    (markedUnitIso E ω θ).hom =
      Functor.OplaxMonoidal.η
          (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)) ≫
        Functor.LaxMonoidal.ε ω ≫ θ.inv.app (𝟙_ C) :=
  (rfl)

/-- Over a bialgebra, the marked unit comparison is the inverse of the unit identification
prescribed by the marking. -/
theorem markedUnitIso_hom_hom :
    (E.markedUnitIso ω θ).hom.hom = (E.fiberUnitEquiv ω θ).symm.toLinearMap := by
  rw [markedUnitIso_hom, FGComoduleCat.forget₂_semimoduleCat_η, Category.id_comp]
  -- Both sides are the unit map of `ω` followed by the inverse marking.
  rfl

/-- Over a bialgebra, the inverse marked unit comparison is the unit identification prescribed by
the marking. -/
theorem markedUnitIso_inv_hom :
    (E.markedUnitIso ω θ).inv.hom = (E.fiberUnitEquiv ω θ).toLinearMap := by
  refine LinearMap.ext fun z => (E.fiberUnitEquiv ω θ).symm.injective ?_
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, ← LinearEquiv.coe_toLinearMap,
    ← markedUnitIso_hom_hom]
  exact SemimoduleCat.hom_inv_apply (E.markedUnitIso ω θ) z

/-- Tensor colinearity for the comparisons prescribed by the marking. -/
def MarkedTensorColinear : Prop :=
  ∀ X Y : C,
    TensorProduct.map (markedTensorIso E ω θ X Y).hom.hom LinearMap.id ∘ₗ
        Comodule.coact (R := k) (C := B) (M := ↥(E.obj X) ⊗[k] ↥(E.obj Y)) =
      Comodule.coact (R := k) (C := B) (M := E.obj (X ⊗ Y)) ∘ₗ
        (markedTensorIso E ω θ X Y).hom.hom

/-- Construct or use tensor colinearity through the underlying coaction equation. -/
theorem markedTensorColinear_iff : MarkedTensorColinear E ω θ ↔
    ∀ X Y : C,
      TensorProduct.map (markedTensorIso E ω θ X Y).hom.hom LinearMap.id ∘ₗ
          Comodule.coact (R := k) (C := B) (M := ↥(E.obj X) ⊗[k] ↥(E.obj Y)) =
        Comodule.coact (R := k) (C := B) (M := E.obj (X ⊗ Y)) ∘ₗ
          (markedTensorIso E ω θ X Y).hom.hom :=
  Iff.rfl

/-- The multiplication identity on the pure matrix coefficients of the marked fibre tensor: at
the image of `m ⊗ₜ n` in `E (X ⊗ Y)`, the coefficient of the pure dual `α ⊗ β`, transported by
the marking, is the product of the coefficients of `α` at `m` and of `β` at `n`. -/
def MarkedTensorCoefficientMul : Prop :=
  ∀ (X Y : C) (m : E.obj X) (n : E.obj Y) (α : Module.Dual k (E.obj X))
    (β : Module.Dual k (E.obj Y)),
    Comodule.matrixCoefficient (C := B)
        ((TensorProduct.dualDistrib k (E.obj X) (E.obj Y) (α ⊗ₜ[k] β)).comp
          (E.fiberTensorEquiv ω θ X Y).symm.toLinearMap)
        (E.fiberTensorEquiv ω θ X Y (m ⊗ₜ[k] n)) =
      Comodule.matrixCoefficient (C := B) α m * Comodule.matrixCoefficient (C := B) β n

/-- Construct or use the coefficient multiplication identity through its pointwise equation. -/
theorem markedTensorCoefficientMul_iff : MarkedTensorCoefficientMul E ω θ ↔
    ∀ (X Y : C) (m : E.obj X) (n : E.obj Y) (α : Module.Dual k (E.obj X))
      (β : Module.Dual k (E.obj Y)),
      Comodule.matrixCoefficient (C := B)
          ((TensorProduct.dualDistrib k (E.obj X) (E.obj Y) (α ⊗ₜ[k] β)).comp
            (E.fiberTensorEquiv ω θ X Y).symm.toLinearMap)
          (E.fiberTensorEquiv ω θ X Y (m ⊗ₜ[k] n)) =
        Comodule.matrixCoefficient (C := B) α m * Comodule.matrixCoefficient (C := B) β n :=
  Iff.rfl

variable {E ω θ} in
/-- Colinear marked tensor comparisons multiply pure matrix coefficients. No projectivity of the
fibres is needed in this direction. -/
theorem MarkedTensorColinear.markedTensorCoefficientMul (h : MarkedTensorColinear E ω θ) :
    MarkedTensorCoefficientMul E ω θ := by
  intro X Y m n α β
  have hc := h X Y
  rw [markedTensorIso_hom_hom] at hc
  exact (E.fiberTensorEquiv ω θ X Y).matrixCoefficient_of_map_coact_tensor hc m n α β

/-- **Tensor colinearity by matrix coefficients.** When the fibres are projective, for instance
over a field, the marked tensor comparisons are colinear exactly when they multiply pure matrix
coefficients. This is `LinearEquiv.map_coact_tensor_iff_matrixCoefficient` applied to each
fibre identification `fiberTensorEquiv`. -/
theorem markedTensorColinear_iff_markedTensorCoefficientMul
    [∀ X : C, Module.Projective k (E.obj X)] :
    MarkedTensorColinear E ω θ ↔ MarkedTensorCoefficientMul E ω θ := by
  refine forall₂_congr fun X Y => ?_
  rw [markedTensorIso_hom_hom]
  exact LinearEquiv.map_coact_tensor_iff_matrixCoefficient (E.fiberTensorEquiv ω θ X Y)

variable (h : MarkedTensorColinear E ω θ)

/-- Lift the marked tensor comparison to a comodule isomorphism. -/
noncomputable def markedTensorComoduleIso (X Y : C) :
    E.obj X ⊗ E.obj Y ≅ E.obj (X ⊗ Y) :=
  isoOfLinearEquiv (markedTensorIso E ω θ X Y).toLinearEquivₛ (h X Y)

@[simp]
theorem markedTensorComoduleIso_hom_toLinearMap (X Y : C) :
    (markedTensorComoduleIso E ω θ h X Y).hom.hom.toLinearMap =
      (markedTensorIso E ω θ X Y).hom.hom :=
  (rfl)

/-- Forgetting the inverse tensor lift recovers the inverse marked comparison. -/
@[simp]
theorem markedTensorComoduleIso_inv_toLinearMap (X Y : C) :
    (markedTensorComoduleIso E ω θ h X Y).inv.hom.toLinearMap =
      (markedTensorIso E ω θ X Y).inv.hom :=
  (rfl)

-- The transport comparisons and the marked comparisons agree after the forgetful
-- functor's identity comparisons have been removed.
private theorem transport_μ_eq_markedTensorIso_hom (X Y : C) :
    letI := Functor.Monoidal.transport θ.symm
    Functor.LaxMonoidal.μ
      (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k))) X Y =
      (markedTensorIso E ω θ X Y).hom := by
  rw [Functor.Monoidal.transport_μ, markedTensorIso_hom, forget₂_semimoduleCat_δ]
  exact (Category.id_comp _).symm

private theorem transport_ε_eq_markedUnitIso_hom :
    letI := Functor.Monoidal.transport θ.symm
    Functor.LaxMonoidal.ε
      (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k))) =
      (markedUnitIso E ω θ).hom := by
  rw [Functor.Monoidal.transport_ε, markedUnitIso_hom, forget₂_semimoduleCat_η]
  exact (Category.id_comp _).symm

-- A preimage of the native tensor unit turns the left unit comparison into an isomorphism
-- from the image of the source unit to the native unit.
private noncomputable def unitCandidate (X : C) (e : E.obj X ≅ 𝟙_ _) :
    E.obj (𝟙_ C) ≅ 𝟙_ (FGComoduleCat.{u, v, u} k B) :=
  (ρ_ (E.obj (𝟙_ C))).symm ≪≫ tensorIso (Iso.refl _) e.symm ≪≫
    markedTensorComoduleIso E ω θ h (𝟙_ C) X ≪≫ E.mapIso (λ_ X) ≪≫ e

private theorem map_unitCandidate_hom (X : C) (e : E.obj X ≅ 𝟙_ _) :
    (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map
      (unitCandidate E ω θ h X e).hom = (markedUnitIso E ω θ).inv := by
  let : (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k))).Monoidal :=
    Functor.Monoidal.transport θ.symm
  apply (cancel_epi (markedUnitIso E ω θ).hom).mp
  rw [Iso.hom_inv_id]
  have hu := Functor.LaxMonoidal.tensorUnit_whiskerLeft_comp_leftUnitor_hom
    (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)))
      ((forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map e.inv)
  simp only [unitCandidate, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    Functor.map_comp, Functor.mapIso_hom]
  simp only [Functor.Monoidal.map_rightUnitor_inv, Functor.Monoidal.map_tensor]
  -- Apply the monoidal map laws before forgetting to linear maps, so the categorical
  -- coherence maps remain visible. The existing linear-map API identifies the tensor lift.
  simp only [forget₂_semimoduleCat_map, ComoduleCat.forget₂_map,
    markedTensorComoduleIso_hom_toLinearMap,
    ← transport_μ_eq_markedTensorIso_hom E ω θ, ← transport_ε_eq_markedUnitIso_hom E ω θ]
  -- The induced tensor/unit objects have the same carriers as their semimodule counterparts.
  -- change removes the identity comparisons and their bundled-object wrappers together;
  -- the categorical rewrites below then use these definitionally equal objects.
  change Functor.LaxMonoidal.ε (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B)
      (SemimoduleCat.{u} k))) ≫
      (ρ_ ((forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).obj
        (E.obj (𝟙_ C)))).inv ≫
      (𝟙 _ ⊗ₘ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map e.inv) ≫
      Functor.LaxMonoidal.μ (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B)
        (SemimoduleCat.{u} k))) (𝟙_ C) X ≫ _ ≫ _ = 𝟙 _
  -- Naturality moves the chosen preimage inverse past the right unitor; erw matches
  -- the native unit carrier with the semimodule tensor unit.
  erw [rightUnitor_inv_naturality_assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc]
  -- The tensor-hom identities have definitionally equal bundled tensor sources.
  erw [Category.comp_id, Category.id_comp]
  -- Apply the transported left unit law and move the preimage map past the left unitor;
  -- their objects still use the induced tensor/unit wrappers.
  erw [← reassoc_of% hu, leftUnitor_naturality_assoc]
  -- Cancel the preimage isomorphism after identifying composite-functor object wrappers.
  erw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  simp only [Category.comp_id]
  apply SemimoduleCat.hom_ext
  apply LinearMap.ext
  intro r
  -- On the base semiring, the remaining left/right unitors send r to r * 1.
  exact mul_one r

variable [E.EssSurj]

/-- The marked unit comparison is a comodule isomorphism; tensor colinearity and essential
surjectivity suffice, without an additional hypothesis on the unit coaction. -/
noncomputable def markedUnitComoduleIso : 𝟙_ (FGComoduleCat.{u, v, u} k B) ≅ E.obj (𝟙_ C) :=
  (unitCandidate E ω θ h (E.objPreimage (𝟙_ _)) (E.objObjPreimageIso (𝟙_ _))).symm

/-- Forgetting the lifted unit recovers the prescribed marking. -/
@[simp]
theorem markedUnitComoduleIso_hom_toLinearMap :
    (markedUnitComoduleIso E ω θ h).hom.hom.toLinearMap =
      (markedUnitIso E ω θ).hom.hom := by
  have hi : (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).mapIso
      (unitCandidate E ω θ h (E.objPreimage (𝟙_ _)) (E.objObjPreimageIso (𝟙_ _))) =
      (markedUnitIso E ω θ).symm := Iso.ext
    (map_unitCandidate_hom E ω θ h _ _)
  exact congrArg (fun i => i.inv.hom) hi

/-- Forgetting the inverse unit lift recovers the inverse marked comparison. -/
@[simp]
theorem markedUnitComoduleIso_inv_toLinearMap :
    (markedUnitComoduleIso E ω θ h).inv.hom.toLinearMap =
      (markedUnitIso E ω θ).inv.hom :=
  congrArg (fun f => f.hom) (map_unitCandidate_hom E ω θ h _ _)

omit [E.EssSurj] in
private theorem markedTensor_natural_left {X Y : C} (f : X ⟶ Y) (Z : C) :
    E.map f ▷ E.obj Z ≫ (markedTensorComoduleIso E ω θ h Y Z).hom =
      (markedTensorComoduleIso E ω θ h X Z).hom ≫ E.map (f ▷ Z) := by
  let : (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k))).Monoidal :=
    Functor.Monoidal.transport θ.symm
  apply (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map_injective
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight]
  convert Functor.LaxMonoidal.μ_natural_left
    (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k))) f Z using 1 <;>
    rfl

omit [E.EssSurj] in
private theorem markedTensor_natural_right {X Y : C} (Z : C) (f : X ⟶ Y) :
    E.obj Z ◁ E.map f ≫ (markedTensorComoduleIso E ω θ h Z Y).hom =
      (markedTensorComoduleIso E ω θ h Z X).hom ≫ E.map (Z ◁ f) := by
  let : (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k))).Monoidal :=
    Functor.Monoidal.transport θ.symm
  apply (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map_injective
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft]
  convert Functor.LaxMonoidal.μ_natural_right
    (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k))) Z f using 1 <;>
    rfl

omit [E.EssSurj] in
private theorem markedTensor_associativity (X Y Z : C) :
    (markedTensorComoduleIso E ω θ h X Y).hom ▷ E.obj Z ≫
        (markedTensorComoduleIso E ω θ h (X ⊗ Y) Z).hom ≫ E.map (α_ X Y Z).hom =
      (α_ (E.obj X) (E.obj Y) (E.obj Z)).hom ≫
        E.obj X ◁ (markedTensorComoduleIso E ω θ h Y Z).hom ≫
          (markedTensorComoduleIso E ω θ h X (Y ⊗ Z)).hom := by
  let : (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k))).Monoidal :=
    Functor.Monoidal.transport θ.symm
  apply (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map_injective
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator]
  -- Transport gives the same tensor maps; the remaining heterogeneous equalities only
  -- compare the induced tensor objects with their underlying semimodule tensor products.
  -- Normalize those object wrappers before removing the identity comparisons.
  convert Functor.LaxMonoidal.associativity
    (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k))) X Y Z using 1 <;>
    first
    | rfl
    | apply heq_of_eq
      simp_all only [forget₂_semimoduleCat_δ, forget₂_semimoduleCat_μ,
        forget₂_semimoduleCat_obj, ComoduleCat.forget₂_obj,
        SemimoduleCat.of_coe, forget₂_semimoduleCat_map, ComoduleCat.forget₂_map,
        Functor.comp_obj]
      (repeat' first | erw [Category.id_comp] | erw [Category.comp_id] |
          erw [id_whiskerRight] | erw [MonoidalCategory.whiskerLeft_id])
      rfl

private theorem markedUnit_left_unitality (X : C) :
    (λ_ (E.obj X)).hom = (markedUnitComoduleIso E ω θ h).hom ▷ E.obj X ≫
      (markedTensorComoduleIso E ω θ h (𝟙_ C) X).hom ≫ E.map (λ_ X).hom := by
  let : (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k))).Monoidal :=
    Functor.Monoidal.transport θ.symm
  apply (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map_injective
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_leftUnitor]
  simp only [forget₂_semimoduleCat_map, ComoduleCat.forget₂_map,
    markedUnitComoduleIso_hom_toLinearMap, markedTensorComoduleIso_hom_toLinearMap,
    SemimoduleCat.ofHom_hom]
  -- The source objects differ syntactically by forgetting the native unit and tensor.
  -- After normalizing these wrappers, the transported unit/tensor maps agree by definition;
  -- the remaining identity whiskering is removed with erw across those equal objects.
  convert Functor.LaxMonoidal.left_unitality
    (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k))) X
    using 1 <;>
    first
    | rfl
    | apply heq_of_eq
      simp_all only [forget₂_semimoduleCat_δ, forget₂_semimoduleCat_η,
        forget₂_semimoduleCat_obj, ComoduleCat.forget₂_obj,
        SemimoduleCat.of_coe, Functor.comp_obj]
      erw [Category.id_comp, id_whiskerRight, Category.id_comp]

private theorem markedUnit_right_unitality (X : C) :
    (ρ_ (E.obj X)).hom = E.obj X ◁ (markedUnitComoduleIso E ω θ h).hom ≫
      (markedTensorComoduleIso E ω θ h X (𝟙_ C)).hom ≫ E.map (ρ_ X).hom := by
  let : (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k))).Monoidal :=
    Functor.Monoidal.transport θ.symm
  apply (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map_injective
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_rightUnitor]
  simp only [forget₂_semimoduleCat_map, ComoduleCat.forget₂_map,
    markedUnitComoduleIso_hom_toLinearMap, markedTensorComoduleIso_hom_toLinearMap,
    SemimoduleCat.ofHom_hom]
  -- As on the left, convert separates the transported maps from the induced object wrappers.
  -- The heterogeneous goal normalizes to identity whiskering on semimodules.
  convert Functor.LaxMonoidal.right_unitality
    (E ⋙ (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k))) X
    using 1 <;>
    first
    | rfl
    | apply heq_of_eq
      simp_all only [forget₂_semimoduleCat_δ, forget₂_semimoduleCat_η,
        forget₂_semimoduleCat_obj, ComoduleCat.forget₂_obj,
        SemimoduleCat.of_coe, Functor.comp_obj]
      erw [Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The monoidal structure on an essentially surjective marked functor to finite comodules.
Only compatibility of the marked tensor comparison with coactions is assumed. -/
noncomputable def markedCoreMonoidal : E.CoreMonoidal where
  εIso := markedUnitComoduleIso E ω θ h
  μIso := markedTensorComoduleIso E ω θ h
  μIso_hom_natural_left f Z := markedTensor_natural_left E ω θ h f Z
  μIso_hom_natural_right Z f := markedTensor_natural_right E ω θ h Z f
  associativity := markedTensor_associativity E ω θ h
  left_unitality := markedUnit_left_unitality E ω θ h
  right_unitality := markedUnit_right_unitality E ω θ h

/-- Equip the marked functor with its lifted strong monoidal structure. -/
@[instance_reducible]
noncomputable def markedMonoidal : E.Monoidal :=
  (markedCoreMonoidal E ω θ h).toMonoidal

/-- The lifted unit has exactly the underlying unit map specified by the marking. -/
@[simp]
theorem markedMonoidal_ε : letI := markedMonoidal E ω θ h
    (Functor.LaxMonoidal.ε E).hom.toLinearMap = (markedUnitIso E ω θ).hom.hom :=
  markedUnitComoduleIso_hom_toLinearMap E ω θ h

/-- The lifted tensorator has exactly the underlying tensor map specified by the marking. -/
@[simp]
theorem markedMonoidal_μ (X Y : C) : letI := markedMonoidal E ω θ h
    (Functor.LaxMonoidal.μ E X Y).hom.toLinearMap =
      (markedTensorIso E ω θ X Y).hom.hom :=
  markedTensorComoduleIso_hom_toLinearMap E ω θ h X Y

/-- The lifted inverse tensorator has the inverse tensor map specified by the marking. -/
@[simp]
theorem markedMonoidal_δ (X Y : C) : letI := markedMonoidal E ω θ h
    (Functor.OplaxMonoidal.δ E X Y).hom.toLinearMap =
      (markedTensorIso E ω θ X Y).inv.hom :=
  markedTensorComoduleIso_inv_toLinearMap E ω θ h X Y

/-- The lifted inverse unit has the inverse unit map specified by the marking. -/
@[simp]
theorem markedMonoidal_η : letI := markedMonoidal E ω θ h
    (Functor.OplaxMonoidal.η E).hom.toLinearMap = (markedUnitIso E ω θ).inv.hom :=
  markedUnitComoduleIso_inv_toLinearMap E ω θ h

/-- The original fibre comparison becomes monoidal for the lifted structure. -/
theorem markedMonoidal_isMonoidal : letI := markedMonoidal E ω θ h
    θ.hom.IsMonoidal := by
  let := markedMonoidal E ω θ h
  have hε : (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map
      (Functor.LaxMonoidal.ε E) = (markedUnitIso E ω θ).hom := by
    apply SemimoduleCat.hom_ext
    exact markedMonoidal_ε E ω θ h
  have hμ (X Y : C) :
      (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map
        (Functor.LaxMonoidal.μ E X Y) = (markedTensorIso E ω θ X Y).hom := by
    apply SemimoduleCat.hom_ext
    exact markedMonoidal_μ E ω θ h X Y
  constructor
  · simp only [Functor.LaxMonoidal.comp_ε, hε]
    simp [markedUnitIso]
  · intro X Y
    simp only [Functor.LaxMonoidal.comp_μ, hμ]
    simp [markedTensorIso]

omit [E.EssSurj] in
/-- Every monoidal structure preserving the marking has this unit comparison. -/
theorem map_ε_eq_markedUnitIso_hom [E.Monoidal] [θ.hom.IsMonoidal] :
    (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map
      (Functor.LaxMonoidal.ε E) = (markedUnitIso E ω θ).hom := by
  apply (cancel_epi (Functor.LaxMonoidal.ε
    (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)))).mp
  apply (cancel_mono (θ.app (𝟙_ C)).hom).mp
  simp [markedUnitIso, Functor.LaxMonoidal.comp_ε, Category.assoc]

omit [E.EssSurj] in
/-- Every monoidal structure preserving the marking has this tensor comparison. -/
theorem map_μ_eq_markedTensorIso_hom [E.Monoidal] [θ.hom.IsMonoidal] (X Y : C) :
    (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map
      (Functor.LaxMonoidal.μ E X Y) = (markedTensorIso E ω θ X Y).hom := by
  apply (cancel_epi (Functor.LaxMonoidal.μ
    (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)) (E.obj X) (E.obj Y))).mp
  apply (cancel_mono (θ.app (X ⊗ Y)).hom).mp
  simp [markedTensorIso, Functor.LaxMonoidal.comp_μ, Category.assoc]

/-- Faithfulness makes the marked unit lift unique among monoidal lifts. -/
theorem ε_eq_markedUnitComoduleIso_hom [E.Monoidal] [θ.hom.IsMonoidal] :
    Functor.LaxMonoidal.ε E = (markedUnitComoduleIso E ω θ h).hom := by
  apply (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map_injective
  rw [map_ε_eq_markedUnitIso_hom E ω θ]
  simp only [forget₂_semimoduleCat_map, ComoduleCat.forget₂_map,
    markedUnitComoduleIso_hom_toLinearMap, SemimoduleCat.ofHom_hom]

omit [E.EssSurj] in
/-- Faithfulness makes each marked tensor lift unique among monoidal lifts. -/
theorem μ_eq_markedTensorComoduleIso_hom [E.Monoidal] [θ.hom.IsMonoidal] (X Y : C) :
    Functor.LaxMonoidal.μ E X Y = (markedTensorComoduleIso E ω θ h X Y).hom := by
  apply (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map_injective
  rw [map_μ_eq_markedTensorIso_hom E ω θ]
  simp only [forget₂_semimoduleCat_map, ComoduleCat.forget₂_map,
    markedTensorComoduleIso_hom_toLinearMap, SemimoduleCat.ofHom_hom]

omit [E.EssSurj] in
/-- A monoidal fibre marking supplies the tensor-colinearity hypothesis. -/
theorem markedTensorColinear_of_isMonoidal [E.Monoidal] [θ.hom.IsMonoidal] :
    MarkedTensorColinear E ω θ := by
  intro X Y
  rw [← map_μ_eq_markedTensorIso_hom E ω θ]
  exact (Functor.LaxMonoidal.μ E X Y).hom.map_coact

omit [E.EssSurj] in
/-- Two monoidal structures on `E` for which the marking `θ` is a monoidal natural
transformation coincide. No essential surjectivity or colinearity hypothesis is needed. -/
theorem markedMonoidal_ext (inst₁ inst₂ : E.Monoidal)
    (h₁ : letI := inst₁; θ.hom.IsMonoidal) (h₂ : letI := inst₂; θ.hom.IsMonoidal) :
    inst₁ = inst₂ := by
  apply Functor.Monoidal.toLaxMonoidal_injective
  ext1
  · apply (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map_injective
    exact (letI := inst₁; letI := h₁; map_ε_eq_markedUnitIso_hom E ω θ).trans
      (letI := inst₂; letI := h₂; map_ε_eq_markedUnitIso_hom E ω θ).symm
  · funext X Y
    apply (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map_injective
    exact (letI := inst₁; letI := h₁; map_μ_eq_markedTensorIso_hom E ω θ X Y).trans
      (letI := inst₂; letI := h₂; map_μ_eq_markedTensorIso_hom E ω θ X Y).symm

/-- The marked monoidal structure is the only monoidal structure on `E` for which the marking
`θ` is a monoidal natural transformation. -/
theorem markedMonoidal_unique [inst : E.Monoidal] [θ.hom.IsMonoidal] :
    inst = markedMonoidal E ω θ (markedTensorColinear_of_isMonoidal E ω θ) :=
  markedMonoidal_ext E ω θ _ _ inferInstance (markedMonoidal_isMonoidal E ω θ _)

end CategoryTheory.Functor

namespace Units

open CategoryTheory.Functor

universe u v

variable {k : Type u} [CommSemiring k] {B : Type v} [Semiring B] [Bialgebra k B]

/-- Mark the underlying identity functor on finite comodules by multiplying every fibre by
an invertible scalar. -/
noncomputable def fgComoduleScalarMarking (a : kˣ) :
    (𝟭 (FGComoduleCat.{u, v, u} k B)) ⋙ forget₂ _ (SemimoduleCat.{u} k) ≅
      forget₂ _ (SemimoduleCat.{u} k) :=
  NatIso.ofComponents (fun M => (LinearEquiv.smulOfUnit a : M ≃ₗ[k] M).toModuleIsoₛ) (by
    intro M N f
    ext m
    exact (map_smul f.hom.toLinearMap (a : k) m).symm)

/-- The forward scalar marking acts on each fibre by the chosen scalar. -/
@[simp]
theorem fgComoduleScalarMarking_hom_app_apply (a : kˣ)
    (M : FGComoduleCat.{u, v, u} k B) (m : M) :
    @DFunLike.coe (M →ₗ[k] M) M (fun _ => M) _
      ((a.fgComoduleScalarMarking (B := B)).hom.app M).hom m =
      (a : k) • m :=
  (rfl)

/-- The inverse scalar marking acts on each fibre by the inverse scalar. -/
@[simp]
theorem fgComoduleScalarMarking_inv_app_apply (a : kˣ)
    (M : FGComoduleCat.{u, v, u} k B) (m : M) :
    @DFunLike.coe (M →ₗ[k] M) M (fun _ => M) _
      ((a.fgComoduleScalarMarking (B := B)).inv.app M).hom m =
      ((a⁻¹ : kˣ) : k) • m :=
  (rfl)

/-- Rescaling the identity marking multiplies its tensorator by the same scalar. -/
@[simp]
theorem markedTensorIso_fgComoduleScalarMarking_hom_apply (a : kˣ)
    (M N : FGComoduleCat.{u, v, u} k B) (m : M) (n : N) :
    @DFunLike.coe (M ⊗[k] N →ₗ[k] M ⊗[k] N) (M ⊗[k] N) (fun _ => M ⊗[k] N) _
      (markedTensorIso (𝟭 _) (forget₂ _ (SemimoduleCat k))
        (fgComoduleScalarMarking a) M N).hom.hom (m ⊗ₜ[k] n) = (a : k) • (m ⊗ₜ[k] n) := by
  -- The comparisons of the forgetful functor are identities. Expressing the remaining
  -- linear equivalences as scalar actions avoids unfolding their categorical wrappers.
  change (a⁻¹ : kˣ) • (((a : k) • m) ⊗ₜ[k] ((a : k) • n)) =
    (a : k) • (m ⊗ₜ[k] n)
  simp [Units.smul_def, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]

/-- Rescaling the identity marking multiplies its unit comparison by the inverse scalar. -/
@[simp]
theorem markedUnitIso_fgComoduleScalarMarking_hom_apply (a : kˣ) (r : k) :
    @DFunLike.coe (k →ₗ[k] k) k (fun _ => k) _
      (markedUnitIso (𝟭 _) (forget₂ _ (SemimoduleCat k))
        (fgComoduleScalarMarking (B := B) a)).hom.hom r =
        ((a⁻¹ : kˣ) : k) • r := by
  -- As above, the unit of the forgetful functor has the identity linear map underneath.
  change (a⁻¹ : kˣ) • r = _
  simp [Units.smul_def]

/-- Scalar markings satisfy tensor colinearity, so they give monoidal lifts even when the
scalar differs from one. -/
theorem markedTensorColinear_fgComoduleScalarMarking (a : kˣ) :
    MarkedTensorColinear (𝟭 (FGComoduleCat.{u, v, u} k B))
      (forget₂ _ (SemimoduleCat.{u} k)) (fgComoduleScalarMarking a) := by
  intro M N
  have ht : (markedTensorIso (𝟭 _) (forget₂ _ (SemimoduleCat k))
      (fgComoduleScalarMarking a) M N).hom.hom = (a : k) • LinearMap.id := by
    apply TensorProduct.ext'
    intro m n
    exact markedTensorIso_fgComoduleScalarMarking_hom_apply a M N m n
  rw [ht, TensorProduct.map_smul_left]
  -- The identity functor's tensor object has the same carrier and coaction as M ⊗ N;
  -- erw crosses that bundled-object wrapper to use the concrete coaction formula.
  erw [FGComoduleCat.tensor_coact k B M N]
  ext z
  simp

end Units

namespace CategoryTheory.Functor

universe u v w w'

variable {k : Type u} [CommSemiring k] {B : Type v} [CommSemiring B] [Bialgebra k B]
variable {C : Type w} [Category.{w'} C] [MonoidalCategory C] [BraidedCategory C]
variable (E : C ⥤ FGComoduleCat.{u, v, u} k B) [E.EssSurj]
variable (ω : C ⥤ SemimoduleCat.{u} k) [ω.Braided]
variable (θ : E ⋙ forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k) ≅ ω)
variable (h : MarkedTensorColinear E ω θ)

/-- A braided fibre marking lifts to a braided functor when the bialgebra is commutative. The
body is exposed so that its monoidal structure is definitionally `markedMonoidal`. -/
@[instance_reducible, expose]
noncomputable def markedBraided : letI := markedMonoidal E ω θ h
    E.Braided := by
  letI := markedMonoidal E ω θ h
  letI : θ.hom.IsMonoidal := markedMonoidal_isMonoidal E ω θ h
  letI : θ.symm.hom.IsMonoidal := inferInstanceAs θ.inv.IsMonoidal
  letI : (E ⋙ forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).LaxBraided :=
    Functor.LaxBraided.ofNatIso θ.symm
  refine { braided := fun X Y => ?_ }
  apply (forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)).map_injective
  have hb := Functor.LaxBraided.braided
    (F := E ⋙ forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k)) X Y
  simp only [Functor.map_comp, Functor.map_braiding]
  simp only [Functor.LaxMonoidal.comp_μ, forget₂_semimoduleCat_μ] at hb
  simp only [forget₂_semimoduleCat_δ, forget₂_semimoduleCat_μ]
  -- Forgetting the tensor object and tensoring the forgotten objects give the same
  -- semimodule only definitionally; erw removes the identities at those two presentations.
  erw [Category.id_comp, Category.comp_id]
  -- The composite tensorator has one additional identity comparison at the same carrier.
  erw [Category.id_comp, Category.id_comp] at hb
  exact hb

end CategoryTheory.Functor

namespace CategoryTheory.Equivalence

open Functor.LaxMonoidal

universe u v w w'

section Monoidal

variable {k : Type u} [CommSemiring k] {B : Type v} [Semiring B] [Bialgebra k B]
variable {C : Type w} [Category.{w'} C] [MonoidalCategory C]
variable (E : C ≌ FGComoduleCat.{u, v, u} k B)
variable (ω : C ⥤ SemimoduleCat.{u} k) [ω.Monoidal]
variable (θ : E.functor ⋙ forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k) ≅ ω)
variable (h : E.functor.MarkedTensorColinear ω θ)

/-- The strong monoidal structure on the inverse of `E` corresponding to
`Functor.markedMonoidal` on `E.functor` for the colinear marking. The body is exposed so that it
is definitionally `Equivalence.inverseMonoidal`, as instance search for `E.IsMonoidal` requires. -/
@[instance_reducible, expose]
noncomputable def markedInverseMonoidal : E.inverse.Monoidal :=
  letI := E.functor.markedMonoidal ω θ h
  E.inverseMonoidal

/-- The tensorator of the inverse of `E`, followed by `E`, sends the transported identification
of `M ⊗ N` (the inverse counits followed by the fibre identification) to the inverse counit
of `M ⊗ N`. -/
@[simp]
theorem markedInverseMonoidal_map_μ_comp (M N : FGComoduleCat.{u, v, u} k B) :
    letI := E.functor.markedMonoidal ω θ h
    letI := E.markedInverseMonoidal ω θ h
    (E.functor.map (μ E.inverse M N)).hom.toLinearMap ∘ₗ
        (E.functor.fiberTensorEquiv ω θ (E.inverse.obj M) (E.inverse.obj N)).toLinearMap ∘ₗ
          TensorProduct.map (E.counitInv.app M).hom.toLinearMap
            (E.counitInv.app N).hom.toLinearMap =
      (E.counitInv.app (M ⊗ N)).hom.toLinearMap := by
  let := E.functor.markedMonoidal ω θ h
  let := E.markedInverseMonoidal ω θ h
  have key := congrArg (fun f => f.hom.toLinearMap)
    (NatTrans.IsMonoidal.tensor (τ := E.counitIso.inv) M N).symm
  simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, Category.id_comp,
    FGComoduleCat.toLinearMap_comp, FGComoduleCat.tensorHom_toLinearMap,
    Functor.markedMonoidal_μ, Functor.markedTensorIso_hom_hom] at key
  rw [← key, LinearMap.comp_assoc]

/-- The unit of the inverse of `E`, followed by `E`, sends the prescribed unit comparison to the
inverse counit of the unit. -/
@[simp]
theorem markedInverseMonoidal_map_ε_comp :
    letI := E.functor.markedMonoidal ω θ h
    letI := E.markedInverseMonoidal ω θ h
    (E.functor.map (ε E.inverse)).hom.toLinearMap ∘ₗ (E.functor.markedUnitIso ω θ).hom.hom =
      (E.counitInv.app (𝟙_ _)).hom.toLinearMap := by
  let := E.functor.markedMonoidal ω θ h
  let := E.markedInverseMonoidal ω θ h
  have key := congrArg (fun f => f.hom.toLinearMap)
    (NatTrans.IsMonoidal.unit (τ := E.counitIso.inv)).symm
  simp only [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε, Category.id_comp,
    FGComoduleCat.toLinearMap_comp, Functor.markedMonoidal_ε] at key
  exact key

end Monoidal

section Braided

variable {k : Type u} [CommSemiring k] {B : Type v} [CommSemiring B] [Bialgebra k B]
variable {C : Type w} [Category.{w'} C] [MonoidalCategory C] [BraidedCategory C]
variable (E : C ≌ FGComoduleCat.{u, v, u} k B)
variable (ω : C ⥤ SemimoduleCat.{u} k) [ω.Braided]
variable (θ : E.functor ⋙ forget₂ (FGComoduleCat.{u, v, u} k B) (SemimoduleCat.{u} k) ≅ ω)
variable (h : E.functor.MarkedTensorColinear ω θ)

/-- For a commutative bialgebra, a braided fibre functor and a colinear marking, the inverse
of `E` is braided for `markedInverseMonoidal`. The braiding is the one that
`Adjunction.rightAdjointLaxBraided` gives the right adjoint in the adjunction of `E`. The body is
exposed so that its monoidal structure is definitionally `markedInverseMonoidal`. -/
@[instance_reducible, expose]
noncomputable def markedInverseBraided : E.inverse.Braided :=
  letI := E.functor.markedBraided ω θ h
  letI := E.markedInverseMonoidal ω θ h
  { E.markedInverseMonoidal ω θ h with
    braided := E.toAdjunction.rightAdjointLaxBraided.braided }

/-- The braided structure `markedInverseBraided` has the monoidal structure
`markedInverseMonoidal`. -/
@[simp]
theorem markedInverseBraided_toMonoidal :
    (E.markedInverseBraided ω θ h).toMonoidal = E.markedInverseMonoidal ω θ h :=
  (rfl)

end Braided

end CategoryTheory.Equivalence
