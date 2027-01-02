/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Triple coordinate maps out of a bialgebra

For algebra maps `fᵢ : H → Aᵢ` out of a bialgebra over a commutative semiring `R`,
the triple coordinate map takes values in `(A₁ ⊗[R] A₂) ⊗[R] A₃`. It is natural in all three
targets and commutes with base change. If the `Aᵢ` are bialgebras and the `fᵢ` preserve the counit,
for instance if they are bialgebra maps, then so does the triple coordinate map. For linear maps
`Aᵢ → B` into a module with bilinear multiplication, pulling back their exterior product gives the
left-associated convolution of their pullbacks along the `fᵢ`.

Let points take values in a commutative `R`-algebra. A point of `H` is a product of composites of
points of `A₁`, `A₂` and `A₃` with the `fᵢ`, in this order, exactly when it factors through the
triple coordinate map. The three points are unique exactly when precomposition with the coordinate
map is injective.

Suppose that `R`, `H` and the `Aᵢ` are commutative rings, so that `G = Spec H` is an affine monoid
scheme over `R`, and let `Fᵢ : Spec Aᵢ → G` be the morphisms given by the `fᵢ`. This is the
coordinate map of `(a, b, c) ↦ F₁(a) F₂(b) F₃(c)`.

The construction and its linear, point, exterior product and counit formulas generalize those of
Codex in `TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell`. The construction and the point formula
also follow `TauCeti.SplitMaximalTorus.RootGroups.openCellCoordinateMap` and
`TauCeti.SplitMaximalTorus.RootGroups.toConv_comp_openCellCoordinateMap` by the Tau Ceti
contributors, from #77634, where two of the three maps are only algebra maps.
-/

public section

open TauCeti WithConv
open TauCeti.Algebra.TensorProduct (baseChangeTensorAlgEquiv)
open scoped TensorProduct

namespace AlgHom

variable {R H A₁ A₂ A₃ : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A₁] [Algebra R A₁] [Semiring A₂] [Algebra R A₂] [Semiring A₃] [Algebra R A₃]
  (f₁ : H →ₐ[R] A₁) (f₂ : H →ₐ[R] A₂) (f₃ : H →ₐ[R] A₃)

/-- Iterated comultiplication on the left followed by the tensor product of three
algebra maps. -/
noncomputable def tripleCoordinateMap : H →ₐ[R] (A₁ ⊗[R] A₂) ⊗[R] A₃ :=
  (Algebra.TensorProduct.map
    ((Algebra.TensorProduct.map f₁ f₂).comp (Bialgebra.comulAlgHom R H)) f₃).comp
      (Bialgebra.comulAlgHom R H)

/-- The triple coordinate map as a composite of algebra maps. -/
theorem tripleCoordinateMap_def :
    tripleCoordinateMap f₁ f₂ f₃ =
      (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.map f₁ f₂).comp (Bialgebra.comulAlgHom R H)) f₃).comp
          (Bialgebra.comulAlgHom R H) := by
  rw [tripleCoordinateMap]

/-- Evaluation of the coordinate map first comultiplies the element, then comultiplies its left
factor and applies the three homomorphisms. -/
theorem tripleCoordinateMap_apply (a : H) :
    tripleCoordinateMap f₁ f₂ f₃ a =
      Algebra.TensorProduct.map
        ((Algebra.TensorProduct.map f₁ f₂).comp (Bialgebra.comulAlgHom R H)) f₃
          (Coalgebra.comul a) := by
  rw [tripleCoordinateMap_def, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]

/-- The triple coordinate map is comultiplication, then comultiplication on the left
factor, followed by the three homomorphisms. -/
theorem tripleCoordinateMap_toLinearMap :
    (tripleCoordinateMap f₁ f₂ f₃).toLinearMap =
      TensorProduct.map (TensorProduct.map f₁.toLinearMap f₂.toLinearMap ∘ₗ Coalgebra.comul)
        f₃.toLinearMap ∘ₗ Coalgebra.comul := by
  simp only [tripleCoordinateMap_def, AlgHom.comp_toLinearMap,
    Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq, Bialgebra.toLinearMap_comulAlgHom]

/-- Postcomposing each algebra map `fᵢ` with `gᵢ` postcomposes the triple coordinate map
with the tensor product of the `gᵢ`. -/
theorem tripleCoordinateMap_comp {B₁ B₂ B₃ : Type*} [Semiring B₁] [Algebra R B₁] [Semiring B₂]
    [Algebra R B₂] [Semiring B₃] [Algebra R B₃] (g₁ : A₁ →ₐ[R] B₁) (g₂ : A₂ →ₐ[R] B₂)
    (g₃ : A₃ →ₐ[R] B₃) :
    tripleCoordinateMap (g₁.comp f₁) (g₂.comp f₂) (g₃.comp f₃) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map g₁ g₂) g₃).comp
        (tripleCoordinateMap f₁ f₂ f₃) := by
  simp only [tripleCoordinateMap_def, ← AlgHom.comp_assoc,
    ← Algebra.TensorProduct.map_comp]

/-- Every triple coordinate map is the one of three identity maps, that is, iterated
comultiplication, followed by the tensor product of the three algebra maps. -/
theorem tripleCoordinateMap_eq_map_comp :
    tripleCoordinateMap f₁ f₂ f₃ =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map f₁ f₂) f₃).comp
        (tripleCoordinateMap (.id R H) (.id R H) (.id R H)) := by
  simp only [← tripleCoordinateMap_comp, AlgHom.comp_id]

/-- **The triple coordinate map commutes with base change** `R → S`: the triple coordinate map of
the scalar extensions of the `fᵢ` is the scalar extension of the one of the `fᵢ`, up to the
distribution of scalar extension over the two tensor products. The linear form of this distribution
is `TensorProduct.AlgebraTensorModule.distribBaseChangeTriple`. -/
theorem tripleCoordinateMap_baseChange (S : Type*) [CommSemiring S] [Algebra R S] :
    tripleCoordinateMap (Algebra.TensorProduct.map (.id S S) f₁)
        (Algebra.TensorProduct.map (.id S S) f₂) (Algebra.TensorProduct.map (.id S S) f₃) =
      ((Algebra.TensorProduct.map (baseChangeTensorAlgEquiv R S A₁ A₂).toAlgHom (.id S _)).comp
        (baseChangeTensorAlgEquiv R S (A₁ ⊗[R] A₂) A₃).toAlgHom).comp
          (Algebra.TensorProduct.map (.id S S) (tripleCoordinateMap f₁ f₂ f₃)) := by
  have hmap := Algebra.TensorProduct.map_comp (baseChangeTensorAlgEquiv R S A₁ A₂).toAlgHom
    (Algebra.TensorProduct.map (.id S S)
      ((Algebra.TensorProduct.map f₁ f₂).comp (Bialgebra.comulAlgHom R H))) (.id S _)
    (Algebra.TensorProduct.map (.id S S) f₃)
  rw [AlgHom.id_comp] at hmap
  simp only [tripleCoordinateMap_def, map_comp_comulAlgHom_baseChange, hmap, AlgHom.comp_assoc]

/-- The exterior product of three linear maps `Aᵢ → B` into a module with bilinear
multiplication evaluates on the triple coordinate map as the left-associated convolution
of their pullbacks along the `fᵢ`. -/
theorem mulTensor_tripleCoordinateMap {B : Type*} [NonUnitalNonAssocSemiring B]
    [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]
    (μ₁ : WithConv (A₁ →ₗ[R] B)) (μ₂ : WithConv (A₂ →ₗ[R] B)) (μ₃ : WithConv (A₃ →ₗ[R] B)) (a : H) :
    (mulTensor (mulTensor μ₁ μ₂) μ₃).ofConv (tripleCoordinateMap f₁ f₂ f₃ a) =
      (toConv (μ₁.ofConv ∘ₗ f₁.toLinearMap) * toConv (μ₂.ofConv ∘ₗ f₂.toLinearMap) *
        toConv (μ₃.ofConv ∘ₗ f₃.toLinearMap)).ofConv a := by
  rw [← AlgHom.toLinearMap_apply, tripleCoordinateMap_toLinearMap, ← LinearMap.comp_apply]
  simp only [LinearMap.mulTensor_comp_map_comp_comul, toConv_ofConv]

section Points

variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- Composing a point `g` of the triple tensor product with the triple coordinate map multiplies
the composites of its three factors with `f₁`, `f₂` and `f₃`, in this order. -/
theorem toConv_comp_tripleCoordinateMap (g : (A₁ ⊗[R] A₂) ⊗[R] A₃ →ₐ[R] A) :
    toConv (g.comp (tripleCoordinateMap f₁ f₂ f₃)) =
      toConv (((g.comp Algebra.TensorProduct.includeLeft).comp
          Algebra.TensorProduct.includeLeft).comp f₁) *
        toConv (((g.comp Algebra.TensorProduct.includeLeft).comp
          Algebra.TensorProduct.includeRight).comp f₂) *
        toConv ((g.comp Algebra.TensorProduct.includeRight).comp f₃) := by
  simp only [tripleCoordinateMap_def, toConv_comp_map_comp_comulAlgHom]

/-- The point of the triple tensor product given by three points `a`, `b` and `c` of the factors,
composed with the triple coordinate map, is the product of `a ∘ f₁`, `b ∘ f₂` and `c ∘ f₃`. -/
@[simp]
theorem toConv_productMap_comp_tripleCoordinateMap (a : A₁ →ₐ[R] A) (b : A₂ →ₐ[R] A)
    (c : A₃ →ₐ[R] A) :
    toConv ((Algebra.TensorProduct.productMap (Algebra.TensorProduct.productMap a b) c).comp
        (tripleCoordinateMap f₁ f₂ f₃)) =
      toConv (a.comp f₁) * toConv (b.comp f₂) * toConv (c.comp f₃) := by
  simp only [toConv_comp_tripleCoordinateMap, Algebra.TensorProduct.productMap_left,
    Algebra.TensorProduct.productMap_right]

/-- A point with values in a commutative algebra is a product of composites of points with
`f₁`, `f₂` and `f₃`, in this order, if and only if it factors through the triple coordinate map. -/
theorem range_toConv_comp_mul_mul :
    (Set.range fun q : (A₁ →ₐ[R] A) × (A₂ →ₐ[R] A) × (A₃ →ₐ[R] A) ↦
      toConv (q.1.comp f₁) * toConv (q.2.1.comp f₂) * toConv (q.2.2.comp f₃)) =
    Set.range fun g : (A₁ ⊗[R] A₂) ⊗[R] A₃ →ₐ[R] A ↦
      toConv (g.comp (tripleCoordinateMap f₁ f₂ f₃)) := by
  simp only [← toConv_productMap_comp_tripleCoordinateMap]
  exact bijective_productMap_productMap.surjective.range_comp
    fun g ↦ toConv (g.comp (tripleCoordinateMap f₁ f₂ f₃))

/-- A point `g` with values in a commutative algebra factors through the triple coordinate map if
and only if it is a product of composites of points with `f₁`, `f₂` and `f₃`, in this order. -/
theorem exists_comp_tripleCoordinateMap_eq_iff {g : H →ₐ[R] A} :
    (∃ p : (A₁ ⊗[R] A₂) ⊗[R] A₃ →ₐ[R] A, p.comp (tripleCoordinateMap f₁ f₂ f₃) = g) ↔
      ∃ (a : A₁ →ₐ[R] A) (b : A₂ →ₐ[R] A) (c : A₃ →ₐ[R] A),
        toConv (a.comp f₁) * toConv (b.comp f₂) * toConv (c.comp f₃) = toConv g := by
  have h := Set.ext_iff.mp (range_toConv_comp_mul_mul (A := A) f₁ f₂ f₃) (toConv g)
  simpa only [Set.mem_range, toConv_injective.eq_iff, Prod.exists] using h.symm

/-- The three points in a product of composites with `f₁`, `f₂` and `f₃` are unique, for values in
`A`, if and only if each point with values in `A` factors through the triple coordinate map at most
once. For commutative `H` and `Aᵢ` both hold if the triple coordinate map makes its target an epi
algebra over `H`, by `AlgHom.comp_left_injective_of_isEpi`. -/
theorem injective_toConv_comp_mul_mul_iff :
    (Function.Injective fun q : (A₁ →ₐ[R] A) × (A₂ →ₐ[R] A) × (A₃ →ₐ[R] A) ↦
      toConv (q.1.comp f₁) * toConv (q.2.1.comp f₂) * toConv (q.2.2.comp f₃)) ↔
    Function.Injective fun g : (A₁ ⊗[R] A₂) ⊗[R] A₃ →ₐ[R] A ↦
      g.comp (tripleCoordinateMap f₁ f₂ f₃) := by
  simp only [← toConv_productMap_comp_tripleCoordinateMap]
  exact (Function.Injective.of_comp_iff' (toConv <| AlgHom.comp · (tripleCoordinateMap f₁ f₂ f₃))
    bijective_productMap_productMap).trans (toConv_injective.of_comp_iff _)

end Points

section Counit

variable {B₁ B₂ B₃ : Type*} [Semiring B₁] [Bialgebra R B₁] [Semiring B₂] [Bialgebra R B₂]
  [Semiring B₃] [Bialgebra R B₃] (g₁ : H →ₐ[R] B₁) (g₂ : H →ₐ[R] B₂) (g₃ : H →ₐ[R] B₃)

/-- The triple coordinate map of three algebra maps into bialgebras preserves the counit if each of
the three maps does, for instance if they are bialgebra maps. -/
@[simp]
theorem counitAlgHom_comp_tripleCoordinateMap
    (h₁ : (Bialgebra.counitAlgHom R B₁).comp g₁ = Bialgebra.counitAlgHom R H)
    (h₂ : (Bialgebra.counitAlgHom R B₂).comp g₂ = Bialgebra.counitAlgHom R H)
    (h₃ : (Bialgebra.counitAlgHom R B₃).comp g₃ = Bialgebra.counitAlgHom R H) :
    (Bialgebra.counitAlgHom R ((B₁ ⊗[R] B₂) ⊗[R] B₃)).comp (tripleCoordinateMap g₁ g₂ g₃) =
      Bialgebra.counitAlgHom R H := by
  have h : Bialgebra.counitAlgHom R ((B₁ ⊗[R] B₂) ⊗[R] B₃) =
      Algebra.TensorProduct.productMap (Algebra.TensorProduct.productMap
        (Bialgebra.counitAlgHom R B₁) (Bialgebra.counitAlgHom R B₂))
        (Bialgebra.counitAlgHom R B₃) := by
    ext <;> simp
  apply toConv_injective
  simp only [h, toConv_productMap_comp_tripleCoordinateMap, h₁, h₂, h₃,
    Bialgebra.toConv_counitAlgHom, one_mul]

end Counit

end AlgHom
