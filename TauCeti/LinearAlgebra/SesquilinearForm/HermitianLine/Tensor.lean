/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.HermitianLine.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Map
import TauCeti.RingTheory.PicardGroup.PerfectPairing

/-!
# Tensor products of hermitian lines

Let `R` be a commutative ring with involution. If `X` and `Y` are hermitian lines with values in the
coefficient lines `(ω, ι)` and `(η, κ)`, then `X ⊗ Y` is a hermitian line with values in
`(ω ⊗ η, ι ⊗ κ)`, with the pairing `b (x ⊗ y) (x' ⊗ y') = b x x' ⊗ b y y'`. For three hermitian
lines the associativity isomorphism of the modules is an isometry over that of the coefficient
lines.

If `X` has values in `(R, star)`, then the isomorphism `R ⊗ η ≃ η` turns `X ⊗ Y` into a hermitian
line with values in `(η, κ)` again. In this way the hermitian lines with values in `(R, star)` form
a monoidal category, `TauCeti.ScalarHermitianLine R`, which acts on the groupoid of hermitian lines
with values in any coefficient line.

## Main definitions

* `TauCeti.HermitianLine.tensorObj`, `TauCeti.HermitianLine.tensorFunctor`: the tensor product of
  hermitian lines, and the corresponding functor of two variables.
* `TauCeti.HermitianLine.tensorAssoc`: the associativity isometry.
* `TauCeti.ScalarHermitianLine`: the hermitian lines with values in `(R, star)`.
* `TauCeti.ScalarHermitianLine.ofUnit`: the hermitian line `R` with the pairing `r * (x * star y)`.
* `TauCeti.ScalarHermitianLine.act`: the tensor product of a scalar-valued hermitian line and a
  hermitian line, with values in the coefficient line of the latter. It is the tensor product of the
  `MonoidalCategory` instance on `ScalarHermitianLine R` and the action of the `MonoidalLeftAction`
  instance of `ScalarHermitianLine R` on `HermitianLine ι`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), §4.2.
-/

public section

open CategoryTheory Module TensorProduct

universe v v' v'' u w w' w''

namespace TauCeti

variable {R : Type u} [CommRing R] [StarRing R]
  {ω : Type w} [AddCommGroup ω] [Module R ω] {ι : ω →ₗ⋆[R] ω}
  {η : Type w'} [AddCommGroup η] [Module R η] {κ : η →ₗ⋆[R] η}
  {ζ : Type w''} [AddCommGroup ζ] [Module R ζ] {μ : ζ →ₗ⋆[R] ζ}

namespace HermitianLine

section Tmul

/-! ### Isometries out of tensor products

A linear equivalence from a tensor product to a hermitian line can be checked to preserve the
pairings on pure tensors. -/

variable {M N L : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L]

private theorem form_map_of_tmul {X : HermitianLine.{v} ι} (e : M ⊗[R] N ≃ₗ[R] X)
    (B : M ⊗[R] N →ₗ[R] M ⊗[R] N →ₗ⋆[R] ω)
    (h : ∀ x y x' y', X.form (e (x ⊗ₜ y)) (e (x' ⊗ₜ y')) = B (x ⊗ₜ y) (x' ⊗ₜ y'))
    (z z' : M ⊗[R] N) : X.form (e z) (e z') = B z z' :=
  LinearMap.congr_fun₂ (f := (X.form.comp e.toLinearMap).compl₂ e.toLinearMap) (g := B)
    (TensorProduct.ext' fun x y ↦ TensorProduct.ext' fun x' y' ↦ h x y x' y') z z'

private theorem form_map_of_tmul_tmul {X : HermitianLine.{v} ι} (e : M ⊗[R] N ⊗[R] L ≃ₗ[R] X)
    (B : M ⊗[R] N ⊗[R] L →ₗ[R] M ⊗[R] N ⊗[R] L →ₗ⋆[R] ω)
    (h : ∀ x y z x' y' z', X.form (e (x ⊗ₜ y ⊗ₜ z)) (e (x' ⊗ₜ y' ⊗ₜ z')) =
      B (x ⊗ₜ y ⊗ₜ z) (x' ⊗ₜ y' ⊗ₜ z')) (z z' : M ⊗[R] N ⊗[R] L) :
    X.form (e z) (e z') = B z z' :=
  LinearMap.congr_fun₂ (f := (X.form.comp e.toLinearMap).compl₂ e.toLinearMap) (g := B)
    (TensorProduct.ext_threefold fun x y z ↦ TensorProduct.ext_threefold fun x' y' z' ↦
      h x y z x' y' z') z z'

end Tmul

/-- The tensor product of hermitian lines with values in `(ω, ι)` and `(η, κ)`: the module
`X ⊗ Y` with the pairing `b (x ⊗ y) (x' ⊗ y') = b x x' ⊗ b y y'`, with values in
`(ω ⊗ η, ι ⊗ κ)`. -/
abbrev tensorObj (X : HermitianLine.{v} ι) (Y : HermitianLine.{v'} κ) :
    HermitianLine.{max v v'} (TensorProduct.map ι κ) where
  carrier := X ⊗[R] Y
  form := TensorProduct.map₂ X.form Y.form
  form_swap x y := by
    have h : (TensorProduct.map₂ X.form Y.form).flip =
        (TensorProduct.map₂ X.form Y.form).compr₂ₛₗ (TensorProduct.map ι κ) :=
      TensorProduct.ext' fun x y ↦ TensorProduct.ext' fun x' y' ↦ by simp [← form_swap]
    simpa only [LinearMap.flip_apply, LinearMap.compr₂ₛₗ_apply] using congr($h x y)
  bijective_form := by
    have := X.invertible_coeff
    have := Y.invertible_coeff
    rw [LinearMap.bijective_iff_span_eq_top, eq_top_iff, ← TensorProduct.map₂_mk_top_top_eq_top,
      ← X.span_form_eq_top, ← Y.span_form_eq_top, Submodule.map₂_span_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨x, x', rfl⟩, _, ⟨y, y', rfl⟩, rfl⟩
    exact ⟨x ⊗ₜ y, x' ⊗ₜ y', by simp⟩

/-- The tensor product of isometries. -/
def tensorHom {X X' : HermitianLine.{v} ι} {Y Y' : HermitianLine.{v'} κ} (f : X ⟶ X')
    (g : Y ⟶ Y') : X.tensorObj Y ⟶ X'.tensorObj Y' where
  toLinearEquiv := TensorProduct.congr f.toLinearEquiv g.toLinearEquiv
  form_map := form_map_of_tmul _ _ fun _ _ _ _ ↦ by simp

@[simp]
theorem tensorHom_toLinearEquiv {X X' : HermitianLine.{v} ι} {Y Y' : HermitianLine.{v'} κ}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorHom f g).toLinearEquiv = TensorProduct.congr f.toLinearEquiv g.toLinearEquiv :=
  (rfl)

-- `tensorFunctor` is exposed because the statement of `tensorFunctor_map` typechecks only by
-- unfolding `(tensorFunctor ι κ).obj`.
/-- The tensor product of hermitian lines, as a functor of two variables. -/
@[expose, simps obj map]
def tensorFunctor (ι : ω →ₗ⋆[R] ω) (κ : η →ₗ⋆[R] η) :
    HermitianLine.{v} ι × HermitianLine.{v'} κ ⥤
      HermitianLine.{max v v'} (TensorProduct.map ι κ) where
  obj X := X.1.tensorObj X.2
  map f := tensorHom f.1 f.2
  map_id X := by ext : 1; simp
  map_comp f g := by ext : 1; simp [TensorProduct.congr_trans]

/-- The associativity isometry `(X ⊗ Y) ⊗ Z ≃ X ⊗ (Y ⊗ Z)`, over the associativity isomorphism of
the coefficient lines. -/
def tensorAssoc (X : HermitianLine.{v} ι) (Y : HermitianLine.{v'} κ) (Z : HermitianLine.{v''} μ) :
    ((X.tensorObj Y).tensorObj Z).mapCoeffObj (TensorProduct.assoc R ω η ζ)
      (TensorProduct.assoc_map_map ι κ μ) ≅ X.tensorObj (Y.tensorObj Z) :=
  isoMk (TensorProduct.assoc R X Y Z) <|
    form_map_of_tmul_tmul _ _ fun _ _ _ _ _ _ ↦ by simp

@[simp]
theorem tensorAssoc_hom_toLinearEquiv (X : HermitianLine.{v} ι) (Y : HermitianLine.{v'} κ)
    (Z : HermitianLine.{v''} μ) :
    (tensorAssoc X Y Z).hom.toLinearEquiv = TensorProduct.assoc R X Y Z :=
  isoMk_hom_toLinearEquiv _ _

end HermitianLine

variable (R) in
/-- The *scalar-valued hermitian lines* over `R`: the hermitian lines with values in the
coefficient line `(R, star)`. -/
abbrev ScalarHermitianLine := HermitianLine.{u} (starLinearEquiv R (A := R)).toLinearMap

namespace ScalarHermitianLine

open HermitianLine

/-- The hermitian line `(R, r)` for a unit `r` of `R` with `star r = r`: the module `R` with the
pairing `b x y = r * (x * star y)`. -/
abbrev ofUnit (r : Rˣ) (hr : star (r : R) = r) : ScalarHermitianLine R where
  carrier := R
  form := (r : R) • (LinearMap.mul R R).compl₂ (starLinearEquiv R (A := R)).toLinearMap
  form_swap x y := by simp [hr]; ring
  bijective_form := by
    rw [LinearMap.bijective_iff_span_eq_top, Ideal.eq_top_iff_one]
    exact Submodule.subset_span ⟨(r⁻¹ : Rˣ), 1, by simp⟩

/-- The tensor product `X ⊗ Y` of a scalar-valued hermitian line `X` and a hermitian line `Y` with
values in `(ω, ι)`, as a hermitian line with values in `(ω, ι)`: the pairing is
`b (x ⊗ y) (x' ⊗ y') = b x x' • b y y'`. -/
abbrev act (X : ScalarHermitianLine R) (Y : HermitianLine.{u} ι) : HermitianLine.{u} ι :=
  (X.tensorObj Y).mapCoeffObj (TensorProduct.lid R ω) fun z ↦ by simp [TensorProduct.lid_map]

/-- The pairing of `act X Y` on pure tensors. -/
theorem act_form_tmul_tmul (X : ScalarHermitianLine R) (Y : HermitianLine.{u} ι) (x x' : X)
    (y y' : Y) : (act X Y).form (x ⊗ₜ y) (x' ⊗ₜ y') = X.form x x' • Y.form y y' := by
  simp

/-- The isometry of `act X Y` with `act X' Y'` given by isometries of both factors. -/
def actHom {X X' : ScalarHermitianLine R} {Y Y' : HermitianLine.{u} ι} (f : X ⟶ X') (g : Y ⟶ Y') :
    act X Y ⟶ act X' Y' :=
  (mapCoeff (TensorProduct.lid R ω) fun z ↦ by simp [TensorProduct.lid_map]).map (tensorHom f g)

@[simp]
theorem actHom_toLinearEquiv {X X' : ScalarHermitianLine R} {Y Y' : HermitianLine.{u} ι}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (actHom f g).toLinearEquiv = TensorProduct.congr f.toLinearEquiv g.toLinearEquiv :=
  (rfl)

/-- Tensor products of isometries are functorial. -/
theorem actHom_comp {X X' X'' : ScalarHermitianLine R} {Y Y' Y'' : HermitianLine.{u} ι}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    actHom (f ≫ f') (g ≫ g') = actHom f g ≫ actHom f' g' :=
  hom_ext <| by simp [TensorProduct.congr_trans]

/-- The tensor product of identity isometries is the identity. -/
@[simp]
theorem actHom_id (X : ScalarHermitianLine R) (Y : HermitianLine.{u} ι) :
    actHom (𝟙 X) (𝟙 Y) = 𝟙 (act X Y) :=
  hom_ext <| by simp

/-- The associativity isometry `(X ⊗ Y) ⊗ Z ≃ X ⊗ (Y ⊗ Z)` for scalar-valued hermitian lines `X`,
`Y` and a hermitian line `Z`. -/
def actAssoc (X Y : ScalarHermitianLine R) (Z : HermitianLine.{u} ι) :
    act (act X Y) Z ≅ act X (act Y Z) :=
  isoMk (TensorProduct.assoc R X Y Z) <|
    form_map_of_tmul_tmul _ _ fun x y z x' y' z' ↦ by
      simp [smul_smul, mul_comm]

@[simp]
theorem actAssoc_hom_toLinearEquiv (X Y : ScalarHermitianLine R) (Z : HermitianLine.{u} ι) :
    (actAssoc X Y Z).hom.toLinearEquiv = TensorProduct.assoc R X Y Z :=
  isoMk_hom_toLinearEquiv _ _

variable (R) in
/-- The unit hermitian line: `R` with the pairing `x * star y`. -/
abbrev one : ScalarHermitianLine R := ofUnit 1 (by simp)

/-- The unit isometry `R ⊗ Y ≃ Y`, where `R` has the pairing `x * star y`. -/
def actUnit (Y : HermitianLine.{u} ι) : act (one R) Y ≅ Y :=
  isoMk (TensorProduct.lid R Y) <|
    form_map_of_tmul _ _ fun r y r' y' ↦ by simp [smul_smul, starRingEnd_apply, mul_comm]

@[simp]
theorem actUnit_hom_toLinearEquiv (Y : HermitianLine.{u} ι) :
    (actUnit Y).hom.toLinearEquiv = TensorProduct.lid R Y :=
  isoMk_hom_toLinearEquiv _ _

/-- The right unit isometry `X ⊗ R ≃ X`, where `R` has the pairing `x * star y`. -/
def actUnitRight (X : ScalarHermitianLine R) : act X (one R) ≅ X :=
  isoMk (TensorProduct.rid R X) <|
    form_map_of_tmul _ _ fun x r x' r' ↦ by simp [starRingEnd_apply]; ring

@[simp]
theorem actUnitRight_hom_toLinearEquiv (X : ScalarHermitianLine R) :
    (actUnitRight X).hom.toLinearEquiv = TensorProduct.rid R X :=
  isoMk_hom_toLinearEquiv _ _

/-! ### Coherence -/

section Coherence

private theorem actAssoc_naturality {X X' Y Y' : ScalarHermitianLine R}
    {Z Z' : HermitianLine.{u} ι} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    actHom (actHom f g) h ≫ (actAssoc X' Y' Z').hom =
      (actAssoc X Y Z).hom ≫ actHom f (actHom g h) :=
  hom_ext <| LinearEquiv.toLinearMap_injective <|
    TensorProduct.ext_threefold fun _ _ _ ↦ by simp

private theorem actUnit_naturality {Y Y' : HermitianLine.{u} ι} (f : Y ⟶ Y') :
    actHom (𝟙 (one R)) f ≫ (actUnit Y').hom = (actUnit Y).hom ≫ f :=
  hom_ext <| LinearEquiv.toLinearMap_injective <| TensorProduct.ext' fun _ _ ↦ by simp

private theorem actUnitRight_naturality {X X' : ScalarHermitianLine R} (f : X ⟶ X') :
    actHom f (𝟙 (one R)) ≫ (actUnitRight X').hom = (actUnitRight X).hom ≫ f :=
  hom_ext <| LinearEquiv.toLinearMap_injective <| TensorProduct.ext' fun _ _ ↦ by simp

private theorem act_pentagon (W X Y : ScalarHermitianLine R) (Z : HermitianLine.{u} ι) :
    actHom (actAssoc W X Y).hom (𝟙 Z) ≫ (actAssoc W (act X Y) Z).hom ≫
      actHom (𝟙 W) (actAssoc X Y Z).hom =
        (actAssoc (act W X) Y Z).hom ≫ (actAssoc W X (act Y Z)).hom :=
  hom_ext <| LinearEquiv.toLinearMap_injective <|
    TensorProduct.ext_fourfold fun _ _ _ _ ↦ by simp

private theorem act_triangle (X : ScalarHermitianLine R) (Y : HermitianLine.{u} ι) :
    (actAssoc X (one R) Y).hom ≫ actHom (𝟙 X) (actUnit Y).hom =
      actHom (actUnitRight X).hom (𝟙 Y) :=
  hom_ext <| LinearEquiv.toLinearMap_injective <|
    TensorProduct.ext_threefold fun _ _ _ ↦ by simp [TensorProduct.smul_tmul']

private theorem act_leftUnitor (X : ScalarHermitianLine R) (Y : HermitianLine.{u} ι) :
    actHom (actUnit X).hom (𝟙 Y) = (actAssoc (one R) X Y).hom ≫ (actUnit (act X Y)).hom :=
  hom_ext <| LinearEquiv.toLinearMap_injective <|
    TensorProduct.ext_threefold fun _ _ _ ↦ by simp [TensorProduct.smul_tmul']

end Coherence

-- The laws proved by `by exact` are private lemmas, which an exposed instance may use only in
-- tactic mode.
/-- The tensor product of scalar-valued hermitian lines is a monoidal structure, whose unit is `R`
with the pairing `x * star y`. -/
instance : MonoidalCategory (ScalarHermitianLine R) where
  tensorObj := act
  tensorHom := actHom
  whiskerLeft X _ _ f := actHom (𝟙 X) f
  whiskerRight f Y := actHom f (𝟙 Y)
  tensorUnit := one R
  associator := actAssoc
  leftUnitor := actUnit
  rightUnitor := actUnitRight
  tensorHom_def _ _ := by simp [← actHom_comp]
  id_tensorHom_id := actHom_id
  tensorHom_comp_tensorHom _ _ _ _ := (actHom_comp _ _ _ _).symm
  whiskerLeft_id := actHom_id
  id_whiskerRight := actHom_id
  associator_naturality _ _ _ := by exact actAssoc_naturality _ _ _
  leftUnitor_naturality _ := by exact actUnit_naturality _
  rightUnitor_naturality _ := by exact actUnitRight_naturality _
  pentagon _ _ _ _ := by exact act_pentagon _ _ _ _
  triangle _ _ := by exact act_triangle _ _

open MonoidalCategory

section MonoidalCategory

variable {X X' Y Y' : ScalarHermitianLine R}

/-- The pairing of the tensor product `X ⊗ Y` in the monoidal category of scalar-valued hermitian
lines, on pure tensors. -/
@[simp]
theorem tensorObj_form_tmul_tmul (X Y : ScalarHermitianLine R) (x x' : X) (y y' : Y) :
    (X ⊗ Y).form (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = X.form x x' * Y.form y y' :=
  act_form_tmul_tmul X Y x x' y y'

/-- The pairing of the unit of the monoidal category of scalar-valued hermitian lines. -/
@[simp]
theorem tensorUnit_form_apply (x y : R) : (𝟙_ (ScalarHermitianLine R)).form x y = x * star y := by
  -- By definition the unit is `one R`, whose module is `R`.
  change (one R).form x y = x * star y
  simp

@[simp]
theorem tensorHom_toLinearEquiv (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).toLinearEquiv = TensorProduct.congr f.toLinearEquiv g.toLinearEquiv :=
  (rfl)

@[simp]
theorem whiskerLeft_toLinearEquiv (X : ScalarHermitianLine R) (g : Y ⟶ Y') :
    (X ◁ g).toLinearEquiv = TensorProduct.congr (.refl R X) g.toLinearEquiv :=
  (rfl)

@[simp]
theorem whiskerRight_toLinearEquiv (f : X ⟶ X') (Y : ScalarHermitianLine R) :
    (f ▷ Y).toLinearEquiv = TensorProduct.congr f.toLinearEquiv (.refl R Y) :=
  (rfl)

@[simp]
theorem associator_hom_toLinearEquiv (X Y Z : ScalarHermitianLine R) :
    (α_ X Y Z).hom.toLinearEquiv = TensorProduct.assoc R X Y Z :=
  actAssoc_hom_toLinearEquiv X Y Z

@[simp]
theorem leftUnitor_hom_toLinearEquiv (X : ScalarHermitianLine R) :
    (λ_ X).hom.toLinearEquiv = TensorProduct.lid R X :=
  actUnit_hom_toLinearEquiv X

@[simp]
theorem rightUnitor_hom_toLinearEquiv (X : ScalarHermitianLine R) :
    (ρ_ X).hom.toLinearEquiv = TensorProduct.rid R X :=
  actUnitRight_hom_toLinearEquiv X

end MonoidalCategory

-- The laws proved by `by exact` are private lemmas, which an exposed instance may use only in
-- tactic mode.
/-- Scalar-valued hermitian lines act by tensor product on the hermitian lines with values in any
coefficient line `(ω, ι)`. -/
instance : MonoidalLeftAction (ScalarHermitianLine R) (HermitianLine.{u} ι) where
  actionObj := act
  actionHomLeft f Y := actHom f (𝟙 Y)
  actionHomRight X _ _ g := actHom (𝟙 X) g
  actionHom := actHom
  actionAssocIso := actAssoc
  actionUnitIso := actUnit
  actionHom_def _ _ := by simp [← actHom_comp]
  actionHomRight_id := actHom_id
  id_actionHomLeft := actHom_id
  actionHom_comp _ _ _ _ := actHom_comp _ _ _ _
  actionAssocIso_hom_naturality _ _ _ := by exact actAssoc_naturality _ _ _
  actionUnitIso_hom_naturality _ := by exact (actUnit_naturality _).symm
  whiskerLeft_actionHomLeft X _ _ f Y := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact actAssoc_naturality (𝟙 X) f (𝟙 Y)
  whiskerRight_actionHomLeft X f Y := by
    rw [← Category.assoc, Iso.eq_comp_inv, ← actHom_id X Y]
    exact actAssoc_naturality f (𝟙 X) (𝟙 Y)
  associator_actionHom _ _ _ _ := by exact act_pentagon _ _ _ _
  leftUnitor_actionHom X Y := by exact act_leftUnitor X Y
  rightUnitor_actionHom X Y := by exact (act_triangle X Y).symm

section MonoidalLeftAction

open scoped MonoidalLeftAction

variable {X X' : ScalarHermitianLine R} {Y Y' : HermitianLine.{u} ι}

/-- The pairing of `X ⊙ₗ Y` on pure tensors. -/
@[simp]
theorem actionObj_form_tmul_tmul (X : ScalarHermitianLine R) (Y : HermitianLine.{u} ι) (x x' : X)
    (y y' : Y) : (X ⊙ₗ Y).form (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = X.form x x' • Y.form y y' :=
  act_form_tmul_tmul X Y x x' y y'

@[simp]
theorem actionHom_toLinearEquiv (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊙ₗₘ g).toLinearEquiv = TensorProduct.congr f.toLinearEquiv g.toLinearEquiv :=
  (rfl)

@[simp]
theorem actionHomRight_toLinearEquiv (X : ScalarHermitianLine R) (g : Y ⟶ Y') :
    (X ⊴ₗ g).toLinearEquiv = TensorProduct.congr (.refl R X) g.toLinearEquiv :=
  (rfl)

@[simp]
theorem actionHomLeft_toLinearEquiv (f : X ⟶ X') (Y : HermitianLine.{u} ι) :
    (f ⊵ₗ Y).toLinearEquiv = TensorProduct.congr f.toLinearEquiv (.refl R Y) :=
  (rfl)

@[simp]
theorem actionAssocIso_hom_toLinearEquiv (X X' : ScalarHermitianLine R) (Y : HermitianLine.{u} ι) :
    (αₗ X X' Y).hom.toLinearEquiv = TensorProduct.assoc R X X' Y :=
  actAssoc_hom_toLinearEquiv X X' Y

@[simp]
theorem actionUnitIso_hom_toLinearEquiv (Y : HermitianLine.{u} ι) :
    (λₗ[ScalarHermitianLine R] Y).hom.toLinearEquiv = TensorProduct.lid R Y :=
  actUnit_hom_toLinearEquiv Y

end MonoidalLeftAction

end ScalarHermitianLine

end TauCeti
