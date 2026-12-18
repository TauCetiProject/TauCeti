/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Bialgebra.TensorProduct

/-!
# Coproducts of commutative Hopf algebras

Over a commutative ring `R`, the tensor product `A ⊗[R] B` of two commutative Hopf algebras is
their coproduct in `CommHopfAlgCat R`, with the inclusions `x ↦ x ⊗ₜ 1` and `y ↦ 1 ⊗ₜ y`. Two
maps `A ⟶ T` and `B ⟶ T` extend along the inclusions by multiplying their values in the
commutative Hopf algebra `T`. The base ring is initial, so it is the coproduct of the empty
family. Therefore commutative Hopf algebras in the base-ring universe have finite coproducts.

## Main results

* `TauCeti.CommHopfAlgCat.binaryCofan`: the cofan on `A ⊗[R] B` with the two inclusions.
* `TauCeti.CommHopfAlgCat.binaryCofanIsColimit`: this cofan is a coproduct;
  `binaryCofanIsColimit_desc_hom_tmul` evaluates its extension map on `x ⊗ₜ y`.
* `TauCeti.CommHopfAlgCat.instHasBinaryCoproducts`: binary coproducts exist in every universe.
* `TauCeti.CommHopfAlgCat.isInitialSelf`: the base ring is an initial object.
* `TauCeti.CommHopfAlgCat.instHasFiniteCoproducts`: finite coproducts exist in the base-ring
  universe.

## Implementation notes

The construction follows Mathlib's `CommAlgCat.binaryCofan`, `CommAlgCat.binaryCofanIsColimit`
and `CommAlgCat.isInitialSelf`. The inclusions are the bialgebra maps
`TauCeti.Bialgebra.TensorProduct.includeLeft` and `TauCeti.Bialgebra.TensorProduct.includeRight`.
The extension of two maps is `Bialgebra.mulBialgHom` after `Bialgebra.TensorProduct.map`.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R]

section Binary

variable (A B : CommHopfAlgCat.{v} R)

/-- The cofan on the tensor product `A ⊗[R] B`, with the inclusions `x ↦ x ⊗ₜ 1` and
`y ↦ 1 ⊗ₜ y`. Its body is exposed, so that its point and inclusions unfold by `rfl`. -/
@[expose]
noncomputable def binaryCofan : BinaryCofan A B :=
  .mk (P := CommHopfAlgCat.of R (A ⊗[R] B))
    (CommHopfAlgCat.ofHom Bialgebra.TensorProduct.includeLeft)
    (CommHopfAlgCat.ofHom Bialgebra.TensorProduct.includeRight)

/-- The point of the tensor-product cofan is `A ⊗[R] B`. -/
@[simp]
lemma binaryCofan_pt : (binaryCofan A B).pt = CommHopfAlgCat.of R (A ⊗[R] B) := rfl

/-- The left inclusion of the tensor-product cofan is `x ↦ x ⊗ₜ 1`. -/
@[simp]
lemma binaryCofan_inl :
    (binaryCofan A B).inl = CommHopfAlgCat.ofHom Bialgebra.TensorProduct.includeLeft := rfl

/-- The right inclusion of the tensor-product cofan is `y ↦ 1 ⊗ₜ y`. -/
@[simp]
lemma binaryCofan_inr :
    (binaryCofan A B).inr = CommHopfAlgCat.ofHom Bialgebra.TensorProduct.includeRight := rfl

/-- The tensor-product cofan is a coproduct. Two maps `f : A ⟶ T` and `g : B ⟶ T` extend to
`x ⊗ₜ y ↦ f x * g y`, and this extension is unique because the pure tensors
`x ⊗ₜ y = (x ⊗ₜ 1) * (1 ⊗ₜ y)` span `A ⊗[R] B`. -/
noncomputable def binaryCofanIsColimit : IsColimit (binaryCofan A B) :=
  BinaryCofan.IsColimit.mk _
    (fun f g ↦ CommHopfAlgCat.ofHom ((_root_.Bialgebra.mulBialgHom R _).comp
      (_root_.Bialgebra.TensorProduct.map f.hom g.hom)))
    (fun f g ↦ by ext x; simp)
    (fun f g ↦ by ext y; simp)
    (by
      -- Destructure `m` to see it as a bialgebra map on `A ⊗[R] B`, as in Mathlib's
      -- `CommRingCat.coproductCoconeIsColimit`.
      rintro T f g ⟨m : A ⊗[R] B →ₐc[R] T⟩ hm₁ hm₂
      change CommHopfAlgCat.ofHom m = _
      apply CommHopfAlgCat.hom_ext
      refine BialgHom.coe_toAlgHom_injective <| Algebra.TensorProduct.ext' fun x y ↦ ?_
      -- `{ hom' := m }.hom` is `m` by definition, which `exact` sees.
      have h₁ : m (x ⊗ₜ 1) = f.hom x := by
        have h := congr(($hm₁).hom x)
        simp only [binaryCofan_pt, binaryCofan_inl, CommHopfAlgCat.hom_comp,
          ConcreteCategory.hom_ofHom, BialgHom.comp_apply,
          Bialgebra.TensorProduct.includeLeft_apply] at h
        exact h
      have h₂ : m (1 ⊗ₜ y) = g.hom y := by
        have h := congr(($hm₂).hom y)
        simp only [binaryCofan_pt, binaryCofan_inr, CommHopfAlgCat.hom_comp,
          ConcreteCategory.hom_ofHom, BialgHom.comp_apply,
          Bialgebra.TensorProduct.includeRight_apply] at h
        exact h
      have hxy : x ⊗ₜ[R] y = (x ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] y) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      simp only [CommHopfAlgCat.hom_ofHom, BialgHom.coe_toAlgHom]
      rw [hxy, map_mul, map_mul, h₁, h₂]
      simp)

/-- The map out of the tensor-product coproduct that extends `f` and `g` sends `x ⊗ₜ y` to
`f x * g y`. -/
@[simp]
lemma binaryCofanIsColimit_desc_hom_tmul {T : CommHopfAlgCat.{v} R} (f : A ⟶ T) (g : B ⟶ T)
    (x : A) (y : B) :
    -- The implicit objects are stated in simp normal form, with the point `of R (A ⊗[R] B)`.
    @CommHopfAlgCat.Hom.hom R _ (CommHopfAlgCat.of R (A ⊗[R] B)) T
      ((binaryCofanIsColimit A B).desc (BinaryCofan.mk f g)) (x ⊗ₜ[R] y) =
      f.hom x * g.hom y := by
  -- The extension map is a `CommHopfAlgCat` morphism out of `of R (A ⊗[R] B)`. Its carrier is
  -- `A ⊗[R] B` only after unfolding `CommHopfAlgCat.of`, so `simp` cannot match
  -- `BialgHom.comp_apply` on it. `change` states the extension map on `A ⊗[R] B`.
  change ((Bialgebra.mulBialgHom R T).comp
    (Bialgebra.TensorProduct.map f.hom g.hom)) (x ⊗ₜ[R] y) = _
  simp

/-- `CommHopfAlgCat R` has binary coproducts in every universe: the tensor product. -/
instance instHasBinaryCoproducts : HasBinaryCoproducts (CommHopfAlgCat.{v} R) :=
  have (A B : CommHopfAlgCat.{v} R) : HasColimit (pair A B) :=
    HasColimit.mk ⟨_, binaryCofanIsColimit A B⟩
  hasBinaryCoproducts_of_hasColimit_pair _

end Binary

/-- The base ring is initial in the category of commutative Hopf algebras over it. -/
noncomputable def isInitialSelf : IsInitial (CommHopfAlgCat.of R R : CommHopfAlgCat.{u} R) :=
  IsInitial.ofUniqueHom (fun A => CommHopfAlgCat.ofHom (Bialgebra.unitBialgHom R A))
    (fun _ _ => CommHopfAlgCat.hom_ext BialgHom.ext_of_ring)

/-- `CommHopfAlgCat R` has finite coproducts in the base-ring universe: binary coproducts are
tensor products, and the base ring is the empty coproduct. -/
instance instHasFiniteCoproducts : HasFiniteCoproducts (CommHopfAlgCat.{u} R) :=
  have : HasInitial (CommHopfAlgCat.{u} R) := isInitialSelf.hasInitial
  hasFiniteCoproducts_of_has_binary_and_initial

end TauCeti.CommHopfAlgCat
