/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Bialgebra.Tensor.Product

/-!
# Coproducts of commutative Hopf algebras

Over a commutative ring `R`, the tensor product `A ⊗[R] B` of two commutative Hopf algebras is
their coproduct in `CommHopfAlgCat R`, with the inclusions `x ↦ x ⊗ₜ 1` and `y ↦ 1 ⊗ₜ y`. Two
maps `A ⟶ T` and `B ⟶ T` extend along the inclusions by multiplying their values in the
commutative Hopf algebra `T`. The base ring is initial, so it is the coproduct of the empty
family. Therefore commutative Hopf algebras in the base-ring universe have finite coproducts. The
base ring is also terminal.

## Main results

* `CommHopfAlgCat.binaryCofan`: the cofan on `A ⊗[R] B` with the two inclusions.
* `CommHopfAlgCat.binaryCofanIsColimit`: this cofan is a coproduct;
  `binaryCofanIsColimit_desc_hom_tmul` evaluates its extension map on `x ⊗ₜ y`.
* `CommHopfAlgCat.instHasBinaryCoproducts`: binary coproducts exist in every universe.
* `CommHopfAlgCat.isInitialSelf` and `CommHopfAlgCat.isTerminalSelf`: the base ring is an initial
  and a terminal object.
* `CommHopfAlgCat.instHasFiniteCoproducts`: finite coproducts exist in the base-ring
  universe.

## Implementation notes

The construction follows Mathlib's `CommAlgCat.binaryCofan`, `CommAlgCat.binaryCofanIsColimit`
and `CommAlgCat.isInitialSelf`. The declarations are in the namespace `CommHopfAlgCat` of
Mathlib's category, as for `CommAlgCat`, so that dot notation such as `A.binaryCofan B` works.
The inclusions are the bialgebra maps `TauCeti.Bialgebra.TensorProduct.includeLeft` and
`TauCeti.Bialgebra.TensorProduct.includeRight`. The extension of two maps is
`Bialgebra.mulBialgHom` after `Bialgebra.TensorProduct.map`.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R]

section Binary

variable (A B : CommHopfAlgCat.{v} R)

/-- The cofan on the tensor product `A ⊗[R] B`, with the inclusions `x ↦ x ⊗ₜ 1` and
`y ↦ 1 ⊗ₜ y`. Its body is exposed, so that its point and inclusions unfold by `rfl`. -/
@[expose]
noncomputable def binaryCofan : BinaryCofan A B :=
  .mk (P := CommHopfAlgCat.of R (A ⊗[R] B))
    (CommHopfAlgCat.ofHom TauCeti.Bialgebra.TensorProduct.includeLeft)
    (CommHopfAlgCat.ofHom TauCeti.Bialgebra.TensorProduct.includeRight)

/-- The point of the tensor-product cofan is `A ⊗[R] B`. -/
@[simp]
lemma binaryCofan_pt : (binaryCofan A B).pt = CommHopfAlgCat.of R (A ⊗[R] B) := rfl

/-- The left inclusion of the tensor-product cofan is `x ↦ x ⊗ₜ 1`. -/
@[simp]
lemma binaryCofan_inl :
    (binaryCofan A B).inl = CommHopfAlgCat.ofHom TauCeti.Bialgebra.TensorProduct.includeLeft := rfl

/-- The right inclusion of the tensor-product cofan is `y ↦ 1 ⊗ₜ y`. -/
@[simp]
lemma binaryCofan_inr :
    (binaryCofan A B).inr = CommHopfAlgCat.ofHom TauCeti.Bialgebra.TensorProduct.includeRight := rfl

/-- Two maps out of the tensor-product cofan are equal if they agree after both inclusions.
`BinaryCofan.IsColimit.hom_ext` gives this for every colimit cofan; this lemma proves the
uniqueness step of `binaryCofanIsColimit`. -/
private lemma binaryCofan_hom_ext {T : CommHopfAlgCat.{v} R} {m m' : (binaryCofan A B).pt ⟶ T}
    (h₁ : (binaryCofan A B).inl ≫ m = (binaryCofan A B).inl ≫ m')
    (h₂ : (binaryCofan A B).inr ≫ m = (binaryCofan A B).inr ≫ m') : m = m' := by
  ext1
  refine BialgHom.coe_toAlgHom_injective <| Algebra.TensorProduct.ext ?_ ?_
  -- `(inl ≫ m).hom` is `m.hom.comp inl.hom` by definition (`CommHopfAlgCat.hom_comp` and
  -- `BialgHom.comp_toAlgHom` are `rfl`), so `exact` matches `h₁` and `h₂` with the goals.
  · rw [← TauCeti.Bialgebra.TensorProduct.includeLeft_toAlgHom]
    exact congr(($h₁).hom.toAlgHom)
  · rw [← TauCeti.Bialgebra.TensorProduct.includeRight_toAlgHom]
    exact congr(($h₂).hom.toAlgHom)

/-- The tensor-product cofan is a coproduct. Two maps `f : A ⟶ T` and `g : B ⟶ T` extend to
`x ⊗ₜ y ↦ f x * g y`. The extension is unique because two maps out of `A ⊗[R] B` that agree after
both inclusions are equal (`Algebra.TensorProduct.ext`). -/
noncomputable def binaryCofanIsColimit : IsColimit (binaryCofan A B) :=
  BinaryCofan.IsColimit.mk _
    (fun f g ↦ CommHopfAlgCat.ofHom ((Bialgebra.mulBialgHom R _).comp
      (Bialgebra.TensorProduct.map f.hom g.hom)))
    (fun f g ↦ by ext x; simp)
    (fun f g ↦ by ext y; simp)
    (fun f g m hm₁ hm₂ ↦
      binaryCofan_hom_ext A B (hm₁.trans (by ext x; simp)) (hm₂.trans (by ext y; simp)))

-- Not `@[simp]`: `binaryCofan_pt` and `BinaryCofan.mk_pt` rewrite the objects of the extension
-- map on the left-hand side, so `simp` cannot use this lemma. Use it with `rw`.
/-- The map out of the tensor-product coproduct that extends `f` and `g` sends `x ⊗ₜ y` to
`f x * g y`. -/
lemma binaryCofanIsColimit_desc_hom_tmul {T : CommHopfAlgCat.{v} R} (f : A ⟶ T) (g : B ⟶ T)
    (x : A) (y : B) :
    ((binaryCofanIsColimit A B).desc (BinaryCofan.mk f g)).hom (x ⊗ₜ[R] y) =
      f.hom x * g.hom y := by
  -- The extension map is a `CommHopfAlgCat` morphism out of `(binaryCofan A B).pt`. Its carrier
  -- is `A ⊗[R] B` only after unfolding, so `simp` cannot match `BialgHom.comp_apply` on it.
  -- `change` states the extension map on `A ⊗[R] B`.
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

/-- The base ring is terminal in the category of commutative Hopf algebras over it, because the
counit is the only homomorphism to it. So it is the coordinate ring of the trivial affine group,
which is both initial and terminal. -/
noncomputable def isTerminalSelf : IsTerminal (CommHopfAlgCat.of R R : CommHopfAlgCat.{u} R) :=
  IsTerminal.ofUniqueHom (fun A => CommHopfAlgCat.ofHom (Bialgebra.counitBialgHom R A))
    (fun _ _ => CommHopfAlgCat.hom_ext (Bialgebra.ext_to_ring _ _))

/-- There is only one homomorphism from the trivial affine group to an affine group. -/
instance instSubsingletonHomSelf (A : CommHopfAlgCat.{u} R) : Subsingleton (A ⟶ .of R R) :=
  ⟨isTerminalSelf.hom_ext⟩

/-- `CommHopfAlgCat R` has finite coproducts in the base-ring universe: binary coproducts are
tensor products, and the base ring is the empty coproduct. -/
instance instHasFiniteCoproducts : HasFiniteCoproducts (CommHopfAlgCat.{u} R) :=
  have : HasInitial (CommHopfAlgCat.{u} R) := isInitialSelf.hasInitial
  hasFiniteCoproducts_of_has_binary_and_initial

end CommHopfAlgCat
