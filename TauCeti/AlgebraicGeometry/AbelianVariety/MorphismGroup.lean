/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Basic

/-!
# The group of homomorphisms of abelian varieties

For abelian varieties `A B : AbelianVariety K`, the homomorphisms `A ⟶ B` form a commutative
group under the pointwise group law of the target: since the group scheme underlying `B` is
commutative, the pointwise product `f * g := lift f g ≫ μ[B]` of two homomorphisms is again a
homomorphism. This file transports Mathlib's group structure on morphisms into a commutative group
object (`CategoryTheory.MonObj.Hom.commGroup`, applied in the category of group objects over
`Spec K`) onto `A ⟶ B`, and records how the underlying morphism over `Spec K` interacts with the
group operations.

The group law is written **multiplicatively**, matching the multiplicative encoding
(`GrpObj`, `μ`, `η`, `ι`) of the group-object structure carried by an `AbelianVariety`; for the
Jacobian this pointwise product is the tensor product of line bundles.

* `AbelianVariety.Hom.instCommGroup`: the commutative group structure on `A ⟶ B`
  (a `scoped instance`);
* `AbelianVariety.Hom.homMulEquiv`: the identification of `A ⟶ B` with homomorphisms of the
  underlying commutative group objects as a multiplicative equivalence;
* `AbelianVariety.Hom.toOverHom_mul`, `toOverHom_one`, `toOverHom_inv`, `toOverHom_div`, and
  `AbelianVariety.toOverHom_zpow`: the underlying morphism over `Spec K` is a homomorphism of
  these groups;
* `AbelianVariety.Hom.toSchemeHom_one`: the underlying scheme morphism of the identity element of
  `A ⟶ B` is the structure morphism of `A` followed by the zero section of `B`;
* `AbelianVariety.Hom.mul_comp` and `AbelianVariety.Hom.comp_mul`: composition is bimultiplicative,
  so `AbelianVariety K` behaves like a preadditive category with respect to this group law;
* `AbelianVariety.Hom.leftComp` and `AbelianVariety.Hom.rightComp`: the same bimultiplicativity in
  bundled form, as homomorphisms of the homomorphism groups, with `Hom.comp_zpow` and
  `Hom.zpow_comp` the resulting integer-power laws.

No external mathematics is vendored; the group structure is transported from Mathlib's
`CategoryTheory.MonObj.Hom.commGroup` on morphisms into a commutative group object, via the
existing Tau Ceti abelian-variety homomorphism API.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace TauCeti

namespace AlgebraicGeometry

universe u

namespace AbelianVariety

variable {K : Type u} [Field K]

open scoped CategoryTheory.MonObj

noncomputable section

namespace Hom

/-- Homomorphisms of abelian varieties over `K` form a commutative group under the pointwise group
law of the target, transported from Mathlib's group structure on morphisms into a commutative group
object. -/
scoped instance instCommGroup (A B : AbelianVariety K) : CommGroup (A ⟶ B) :=
  (InducedCategory.homEquiv.trans InducedCategory.homEquiv).commGroup

variable {A B : AbelianVariety K}

/-- Identifying a homomorphism of abelian varieties with its underlying homomorphism of commutative
group objects is a group isomorphism onto the latter's group of homomorphisms. -/
def homMulEquiv (A B : AbelianVariety K) :
    (A ⟶ B) ≃* ((CommGrp.mk A.toOver).toGrp ⟶ (CommGrp.mk B.toOver).toGrp) where
  __ := InducedCategory.homEquiv.trans InducedCategory.homEquiv
  map_mul' := fun _ _ ↦
    (InducedCategory.homEquiv.trans InducedCategory.homEquiv).apply_symm_apply _

/-- The hom-set multiplicative equivalence evaluates to the nested underlying group-object
homomorphism. -/
@[simp] lemma homMulEquiv_apply (f : A ⟶ B) :
    homMulEquiv A B f = f.hom.hom := by
  unfold homMulEquiv
  rfl

/-- The underlying morphism over `Spec K` of a homomorphism of abelian varieties is the underlying
morphism of the corresponding commutative-group-object homomorphism. -/
private lemma toOverHom_eq_homMulEquiv (f : A ⟶ B) :
    toOverHom f = (homMulEquiv A B f).hom.hom := by
  rw [homMulEquiv_apply, toOverHom_eq_forget₂Grp_map, CommGrp.forget₂Grp_map_hom]

/-- The underlying morphism over `Spec K` sends the product of two homomorphisms to the pointwise
product. -/
@[simp] lemma toOverHom_mul (f g : A ⟶ B) :
    toOverHom (f * g) = toOverHom f * toOverHom g := by
  rw [toOverHom_eq_homMulEquiv, toOverHom_eq_homMulEquiv,
    toOverHom_eq_homMulEquiv, map_mul]
  simp only [Grp.Hom.hom_mul, Mon.Hom.hom_mul]

/-- The underlying morphism over `Spec K` sends the identity of the group of homomorphisms to the
identity element `toUnit A.toOver ≫ η[B.toOver]` (the constant homomorphism through the unit
section). -/
@[simp] lemma toOverHom_one :
    toOverHom (1 : A ⟶ B) = 1 := by
  rw [toOverHom_eq_homMulEquiv, map_one]
  simp only [Grp.Hom.hom_one, Mon.Hom.hom_one]

/-- The scheme morphism underlying the identity element of the group `A ⟶ B` is the constant
morphism through the zero section of `B`: the structure morphism of `A` followed by the zero
section. -/
@[simp] lemma toSchemeHom_one (A B : AbelianVariety K) :
    toSchemeHom (1 : A ⟶ B) = A.toOver.hom ≫ B.zeroSection := by
  rw [toSchemeHom, toOverHom_one, CategoryTheory.Hom.one_def, Over.comp_left,
    Over.toUnit_left]

/-- The underlying morphism over `Spec K` sends the inverse of a homomorphism to the pointwise
inverse. -/
@[simp] lemma toOverHom_inv (f : A ⟶ B) :
    toOverHom f⁻¹ = (toOverHom f)⁻¹ := by
  rw [toOverHom_eq_homMulEquiv, toOverHom_eq_homMulEquiv, map_inv]
  simp only [Grp.Hom.hom_hom_inv]

/-- The underlying morphism over `Spec K` sends the quotient of two homomorphisms to the pointwise
quotient. -/
@[simp] lemma toOverHom_div (f g : A ⟶ B) :
    toOverHom (f / g) = toOverHom f / toOverHom g := by
  rw [toOverHom_eq_homMulEquiv, toOverHom_eq_homMulEquiv,
    toOverHom_eq_homMulEquiv, map_div]
  simp only [Grp.Hom.hom_hom_div]

/-! ### Bilinearity of composition -/

/-- Composition of homomorphisms of abelian varieties distributes over the pointwise product on the
right: post-composition by a homomorphism is multiplicative. -/
@[simp, reassoc] lemma mul_comp {A B C : AbelianVariety K} (f g : A ⟶ B) (h : B ⟶ C) :
    (f * g) ≫ h = f ≫ h * g ≫ h := by
  apply toOverHom_injective
  simp only [Hom.toOverHom_comp, Hom.toOverHom_mul, MonObj.mul_comp]

/-- Composition of homomorphisms of abelian varieties distributes over the pointwise product on the
left: pre-composition by a homomorphism is multiplicative. -/
@[simp, reassoc] lemma comp_mul {A B C : AbelianVariety K} (f : A ⟶ B) (g h : B ⟶ C) :
    f ≫ (g * h) = f ≫ g * f ≫ h := by
  apply toOverHom_injective
  simp only [Hom.toOverHom_comp, Hom.toOverHom_mul, MonObj.comp_mul]

/-- Post-composition sends the identity element of a homomorphism group to the identity element. -/
@[simp] lemma one_comp {A B C : AbelianVariety K} (h : B ⟶ C) : (1 : A ⟶ B) ≫ h = 1 := by
  apply toOverHom_injective
  simp only [Hom.toOverHom_comp, Hom.toOverHom_one, MonObj.one_comp]

/-- Pre-composition sends the identity element of a homomorphism group to the identity element. -/
@[simp] lemma comp_one {A B C : AbelianVariety K} (f : A ⟶ B) :
    f ≫ (1 : B ⟶ C) = 1 := by
  apply toOverHom_injective
  simp only [Hom.toOverHom_comp, Hom.toOverHom_one, MonObj.comp_one]

/-- A composite of homomorphisms is the identity element of its homomorphism group if and only if
the composite of the underlying morphisms over `Spec K` is the identity element. -/
lemma toOverHom_comp_toOverHom_eq_one_iff {A B C : AbelianVariety K} {f : A ⟶ B} {g : B ⟶ C} :
    toOverHom f ≫ toOverHom g = 1 ↔ f ≫ g = 1 := by
  rw [← Hom.toOverHom_comp, ← toOverHom_one]
  exact ⟨fun h ↦ toOverHom_injective h, congrArg _⟩

/-- Post-composition preserves pointwise inverses of homomorphisms. -/
@[simp] lemma inv_comp {A B C : AbelianVariety K} (f : A ⟶ B) (h : B ⟶ C) :
    f⁻¹ ≫ h = (f ≫ h)⁻¹ := by
  apply toOverHom_injective
  simp only [Hom.toOverHom_comp, Hom.toOverHom_inv, GrpObj.inv_comp]

/-- Post-composition preserves pointwise quotients of homomorphisms. -/
@[simp] lemma div_comp {A B C : AbelianVariety K} (f g : A ⟶ B) (h : B ⟶ C) :
    (f / g) ≫ h = (f ≫ h) / (g ≫ h) := by
  apply toOverHom_injective
  simp only [Hom.toOverHom_comp, Hom.toOverHom_div, GrpObj.div_comp]

/-- Pre-composition preserves pointwise inverses of homomorphisms. -/
@[simp] lemma comp_inv {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    f ≫ g⁻¹ = (f ≫ g)⁻¹ := by
  apply toOverHom_injective
  simp only [Hom.toOverHom_comp, Hom.toOverHom_inv, GrpObj.comp_inv]

/-- Pre-composition preserves pointwise quotients of homomorphisms. -/
@[simp] lemma comp_div {A B C : AbelianVariety K} (f : A ⟶ B) (g h : B ⟶ C) :
    f ≫ (g / h) = (f ≫ g) / (f ≫ h) := by
  apply toOverHom_injective
  simp only [Hom.toOverHom_comp, Hom.toOverHom_div, GrpObj.comp_div]

/-- Pre-composition by a fixed homomorphism, bundled as a homomorphism of the pointwise
homomorphism groups. This is `Hom.comp_mul` in bundled form; the name follows Mathlib's
`CategoryTheory.Preadditive.leftComp`. -/
def leftComp {A B : AbelianVariety K} (C : AbelianVariety K) (f : A ⟶ B) : (B ⟶ C) →* (A ⟶ C) where
  toFun g := f ≫ g
  map_one' := comp_one f
  map_mul' g h := comp_mul f g h

/-- Post-composition by a fixed homomorphism, bundled as a homomorphism of the pointwise
homomorphism groups. This is `Hom.mul_comp` in bundled form; the name follows Mathlib's
`CategoryTheory.Preadditive.rightComp`. -/
def rightComp (A : AbelianVariety K) {B C : AbelianVariety K} (g : B ⟶ C) : (A ⟶ B) →* (A ⟶ C) where
  toFun f := f ≫ g
  map_one' := one_comp g
  map_mul' f f' := mul_comp f f' g

@[simp] lemma leftComp_apply {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    leftComp C f g = f ≫ g :=
  (rfl)

@[simp] lemma rightComp_apply {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    rightComp A g f = f ≫ g :=
  (rfl)

/-- Pre-composition by a homomorphism preserves pointwise integer powers. -/
@[simp] lemma comp_zpow {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) (n : ℤ) :
    f ≫ (g ^ n) = (f ≫ g) ^ n := by
  simpa using (leftComp C f).map_zpow g n

/-- Post-composition by a homomorphism preserves pointwise integer powers. -/
@[simp] lemma zpow_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) (n : ℤ) :
    (f ^ n) ≫ g = (f ≫ g) ^ n := by
  simpa using (rightComp A g).map_zpow f n

end Hom

open scoped Hom

/-- The underlying morphism over `Spec K` sends the `n`-th power of a homomorphism to the pointwise
`n`-th power, completing `Hom.toOverHom_mul`, `Hom.toOverHom_inv` and `Hom.toOverHom_div`. -/
@[simp] lemma toOverHom_zpow {A B : AbelianVariety K} (f : A ⟶ B) (n : ℤ) :
    Hom.toOverHom (f ^ n) = Hom.toOverHom f ^ n := by
  rw [Hom.toOverHom_eq_homMulEquiv, Hom.toOverHom_eq_homMulEquiv, map_zpow]
  simp only [Grp.Hom.hom_hom_zpow]

/-- Post-composition by a homomorphism distributes over finite pointwise products. -/
@[simp, reassoc] lemma finset_prod_comp {A B C : AbelianVariety K} {J : Type*} (s : Finset J)
    (f : J → (A ⟶ B)) (g : B ⟶ C) : (∏ j ∈ s, f j) ≫ g = ∏ j ∈ s, f j ≫ g :=
  map_prod (Hom.rightComp A g) f s

/-- Pre-composition by a homomorphism distributes over finite pointwise products. -/
@[simp, reassoc] lemma comp_finset_prod {A B C : AbelianVariety K} {J : Type*} (s : Finset J)
    (f : A ⟶ B) (g : J → (B ⟶ C)) : f ≫ (∏ j ∈ s, g j) = ∏ j ∈ s, f ≫ g j :=
  map_prod (Hom.leftComp C f) g s

end

end AbelianVariety

end AlgebraicGeometry

end TauCeti
