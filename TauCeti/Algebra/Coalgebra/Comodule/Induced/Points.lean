/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.Hopf.RestrictTranslation
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Points
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic

import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Cotensor induction on points

Let `f : C → D` be a morphism of bialgebras over a commutative ring `R`, with `C` flat, and let
`M` be a right `D`-comodule. When `C` and `D` are commutative, `f` is the comorphism of a
homomorphism `H → G` of affine monoid schemes, `M` is a representation of `H`, and a tensor
`F : M ⊗[R] C` is an `M`-valued regular function on `G`, with value
`TauCeti.Comodule.pointCochain M g F : A ⊗[R] M` at a point `g : C →ₐ[R] A` of `G`. A point `h`
of `H` has the image `f.mapDomain h` in `G`.

This file describes the induced comodule `TauCeti.Comodule.induced f M = M □_D C` in these terms.
Its elements are the functions `F` that are equivariant under left translation by `H`,

```text
F(h g) = h • F(g)      for all points h of H and g of G with values in the same algebra,
```

where `h g` is the product of the image of `h` in `G` with `g`. It suffices to test the universal
pair of points, the two tensor inclusions into `D ⊗[R] C`, and there is no hypothesis on `M`.
Testing points with values in `R`, or in fields, is not enough: for `H = G = μ_p` over `𝔽_p`
every field-valued point is trivial, so every function passes that test, while `Ind_f M` is a
proper submodule of `M ⊗[R] C` for `M ≠ 0`.

The comodule structure on `Ind_f M` is right translation, `(a • F)(g) = F(g a)`: this holds for
every subcomodule of the cofree comodule `M ⊗[R] C`, by
`TauCeti.Comodule.Hom.liftBaseChange_pointCochain_comp_endOfPoint` applied to the inclusion
`TauCeti.Subcomodule.subtype`. Frobenius reciprocity sends a morphism `u : N → M` of
`D`-comodules to the family of functions `g ↦ u(g • n)`. Evaluation at the identity,
`TauCeti.Comodule.inducedEval`, is the value at the identity point, by
`TauCeti.Comodule.pointCochain_convOne`.

For Hopf algebras, the antipode turns `F` into the function `F'(g) = F(g⁻¹)`, the value of
`(id ⊗ S) F`. The induced functions are then those with `F'(g h) = h⁻¹ • F'(g)`, and a point `a`
acts by left translation, `(a • F')(g) = F'(a⁻¹ g)`, by
`TauCeti.Comodule.Hom.liftBaseChange_pointCochain_lTensor_antipode_comp_endOfPoint`. This is the
convention in which the induced modules of a reductive group are usually written.

## Main declarations

* `TauCeti.Comodule.pointCochain_mapDomain_convMul_of_mem_induced`: an induced function satisfies
  `F(h g) = h • F(g)` at every pair of points.
* `TauCeti.Comodule.mem_induced_iff_pointCochain_of_injective`: a pair of points at which
  `M ⊗[R] (D ⊗[R] C) → M ⊗[R] A` is injective detects the induced comodule.
* `TauCeti.Comodule.mem_induced_iff_pointCochain_include` and
  `TauCeti.Comodule.mem_induced_iff_pointCochain_algEquiv`: the universal pair of points, and
  every pair that identifies `D ⊗[R] C` with the value algebra, detects the induced comodule.
* `TauCeti.Comodule.mem_induced_iff_forall_pointCochain`: the induced comodule consists of the
  functions that are equivariant at every pair of points with values in every commutative algebra.
* `TauCeti.Comodule.inducedPointsHom`: the comparison map from the points of `Ind_f M` to the
  representation coinduced from the points of `M`.
* `TauCeti.Comodule.lTensor_restrictMulRight_of_mem_induced`: on the coset `H s` of a point `s` with
  values in `R`, an induced function is `h ↦ h • F(s)`.
* `TauCeti.Comodule.inducedEval_basePointsRepresentation`: the value at the identity of the
  translate of `F` by a point `s` with values in `R` is `F(s)`.
* `TauCeti.Comodule.inducedEvalAt`: evaluation at a point `s` with values in `R`, as a morphism of
  representations of a group `N` that maps to `G` and for which `s n = θ(n) s` with `θ : N → H`.
* `TauCeti.Comodule.pointCochain_inducedLift`: the function attached to `u` by Frobenius
  reciprocity is `g ↦ u(g • n)`.
* `TauCeti.Comodule.pointCochain_lTensor_antipode_convMul_mapDomain_of_mem_induced` and
  `TauCeti.Comodule.mem_induced_iff_forall_pointCochain_lTensor_antipode`: the induced comodule
  consists of the functions with `F'(g h) = h⁻¹ • F'(g)`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3–I.3.4.
-/

public section

open scoped TensorProduct
open WithConv

attribute [local instance] TauCeti.Comodule.cofree

namespace TauCeti.Comodule

universe u v w x y

variable {R : Type u} [CommRing R] {C : Type v} {D : Type w}
variable {M : Type x} [AddCommMonoid M] [Module R M]
variable {A : Type*} [CommSemiring A] [Algebra R A]

/-! ### Reciprocity -/

section Reciprocity

variable [Semiring C] [Algebra R C] [Coalgebra R C] [Module.Flat R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D] [Comodule R D M]
variable (f : C →ₗc[R] D)
variable {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R C N]

/-- **Frobenius reciprocity on points.** The element of the induced comodule attached to a
morphism of `D`-comodules `u : N → M` and a vector `n` is the function `g ↦ u(g • n)`. -/
theorem pointCochain_inducedLift (u : letI := Corestrict (M := N) f; Hom R D N M)
    (g : C →ₐ[R] A) (n : N) :
    letI := Corestrict (M := N) f
    pointCochain M g (inducedLift f u n : M ⊗[R] C) =
      u.toLinearMap.baseChange A (endOfPoint N g (1 ⊗ₜ[R] n)) := by
  rw [coe_inducedLift_apply, pointCochain_rTensor, endOfPoint_one_tmul]

end Reciprocity

/-! ### The equalizer condition on points -/

section Equivariance

variable [Semiring C] [Bialgebra R C] [Semiring D] [Bialgebra R D]
variable (f : C →ₐc[R] D)

/-- The value of a function `t : M ⊗[R] C` at the product of the image of a point `h` of `D` with
a point `g` of `C` is the value at the pair `(h, g)` of `(id ⊗ (f ⊗ id) ∘ Δ) t`, the second map
of the cotensor equalizer. -/
private theorem pointCochain_mapDomain_convMul (h : WithConv (D →ₐ[R] A))
    (g : WithConv (C →ₐ[R] A)) (t : M ⊗[R] C) :
    pointCochain M (f.mapDomain h * g).ofConv t =
      pointCochain M (Algebra.TensorProduct.lift h.ofConv g.ofConv fun _ _ ↦ .all _ _)
        (((f.toCoalgHom : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul).lTensor M t) := by
  rw [pointCochain_convMul]
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul m c =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, pointCochain_tmul, pointCochain_tmul,
      LinearMap.comp_apply]
    congr 1
    induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x y => simp

variable [Comodule R D M] [Module.Flat R C]

/-- **Induced functions are equivariant.** An element `t` of the induced comodule `Ind_f M`,
read as an `M`-valued function, satisfies `t(h g) = h • t(g)` for every point `h` of `D` and
every point `g` of `C` with values in the same commutative algebra. -/
theorem pointCochain_mapDomain_convMul_of_mem_induced {t : M ⊗[R] C}
    (ht : t ∈ induced f.toCoalgHom M) (h : WithConv (D →ₐ[R] A)) (g : WithConv (C →ₐ[R] A)) :
    pointCochain M (f.mapDomain h * g).ofConv t =
      endOfPoint M h.ofConv (pointCochain M g.ofConv t) := by
  rw [pointCochain_mapDomain_convMul, endOfPoint_pointCochain, (mem_induced_iff _).mp ht,
    LinearEquiv.apply_symm_apply]

/-- A pair of points `(h, g)` for which `M ⊗[R] (D ⊗[R] C) → M ⊗[R] A` is injective detects
the induced comodule: a function `t` lies in `Ind_f M` exactly when `t(h g) = h • t(g)`.

The injectivity holds for the universal pair, and for every pair with `D ⊗[R] C → A` injective
when `M` is flat. -/
theorem mem_induced_iff_pointCochain_of_injective (h : WithConv (D →ₐ[R] A))
    (g : WithConv (C →ₐ[R] A))
    (hinj : Function.Injective
      ((Algebra.TensorProduct.lift h.ofConv g.ofConv fun _ _ ↦ .all _ _).toLinearMap.lTensor M))
    {t : M ⊗[R] C} :
    t ∈ induced f.toCoalgHom M ↔
      pointCochain M (f.mapDomain h * g).ofConv t =
        endOfPoint M h.ofConv (pointCochain M g.ofConv t) := by
  rw [pointCochain_mapDomain_convMul, endOfPoint_pointCochain, mem_induced_iff]
  simp [pointCochain_apply, hinj.eq_iff, LinearEquiv.eq_symm_apply, eq_comm]

end Equivariance

section Universal

variable [CommSemiring C] [Bialgebra R C] [CommSemiring D] [Bialgebra R D] [Comodule R D M]
variable [Module.Flat R C] (f : C →ₐc[R] D)

/-- **The universal pair of points detects the induced comodule.** For commutative `C` and `D`,
a function `t` lies in `Ind_f M` exactly when `t(h g) = h • t(g)` for the two tensor inclusions
`h : D → D ⊗[R] C` and `g : C → D ⊗[R] C`. -/
theorem mem_induced_iff_pointCochain_include {t : M ⊗[R] C} :
    t ∈ induced f.toCoalgHom M ↔
      pointCochain M
          (f.mapDomain (toConv (Algebra.TensorProduct.includeLeft : D →ₐ[R] D ⊗[R] C)) *
            toConv Algebra.TensorProduct.includeRight).ofConv t =
        endOfPoint M (Algebra.TensorProduct.includeLeft : D →ₐ[R] D ⊗[R] C)
          (pointCochain M Algebra.TensorProduct.includeRight t) :=
  mem_induced_iff_pointCochain_of_injective f
    (toConv (Algebra.TensorProduct.includeLeft : D →ₐ[R] D ⊗[R] C))
    (toConv (Algebra.TensorProduct.includeRight : C →ₐ[R] D ⊗[R] C)) <| by
      rw [ofConv_toConv, ofConv_toConv, Algebra.TensorProduct.lift_includeLeft_includeRight,
        AlgHom.toLinearMap_id, LinearMap.lTensor_id]
      exact Function.injective_id

/-- A pair of points that identifies `D ⊗[R] C` with the value algebra detects the induced
comodule. Examples are the universal pair and its universe lifts. -/
theorem mem_induced_iff_pointCochain_algEquiv (e : D ⊗[R] C ≃ₐ[R] A) {t : M ⊗[R] C} :
    t ∈ induced f.toCoalgHom M ↔
      pointCochain M
          (f.mapDomain
              (toConv ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeLeft)) *
            toConv ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeRight)).ofConv t =
        endOfPoint M ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeLeft)
          (pointCochain M ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeRight) t) :=
  mem_induced_iff_pointCochain_of_injective f
    (toConv ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeLeft))
    (toConv ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeRight)) <| by
      have he : Algebra.TensorProduct.lift
          ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeLeft)
          ((e : D ⊗[R] C →ₐ[R] A).comp Algebra.TensorProduct.includeRight)
          (fun _ _ ↦ .all _ _) = (e : D ⊗[R] C →ₐ[R] A) := by
        ext <;> simp
      rw [ofConv_toConv, ofConv_toConv, he, AlgEquiv.toAlgHom_toLinearMap,
        ← LinearEquiv.coe_lTensor, LinearEquiv.coe_toLinearMap]
      exact (e.toLinearEquiv.lTensor M).injective

/-- **The induced comodule on points.** For commutative `C` and `D`, the induced comodule
`Ind_f M` consists of the `M`-valued functions `t` with `t(h g) = h • t(g)` for every point `h`
of `D` and every point `g` of `C` with values in every commutative algebra.

The value algebras range over a universe containing those of `C` and `D`, so that a universe
lift of `D ⊗[R] C`, with its universal pair of points, is among them. -/
theorem mem_induced_iff_forall_pointCochain {t : M ⊗[R] C} :
    t ∈ induced f.toCoalgHom M ↔
      ∀ (A : Type max v w y) [CommSemiring A] [Algebra R A] (h : WithConv (D →ₐ[R] A))
        (g : WithConv (C →ₐ[R] A)),
        pointCochain M (f.mapDomain h * g).ofConv t =
          endOfPoint M h.ofConv (pointCochain M g.ofConv t) := by
  refine ⟨fun ht A _ _ h g ↦ pointCochain_mapDomain_convMul_of_mem_induced f ht h g, fun H ↦ ?_⟩
  exact (mem_induced_iff_pointCochain_algEquiv f
    (ULift.algEquiv (R := R) (A := D ⊗[R] C)).symm).mpr (H (ULift.{y} (D ⊗[R] C)) _ _)

end Universal

/-! ### Inverting the argument

For Hopf algebras, the value of `(id ⊗ S) t` at a point `g` is the value of `t` at `g⁻¹`
(`TauCeti.Comodule.pointCochain_lTensor_antipode`). The statements above therefore have a second
form, for the function `t'(g) = t(g⁻¹)`. -/

section Antipode

variable [Semiring C] [HopfAlgebra R C] [Semiring D] [HopfAlgebra R D]
variable [Comodule R D M] [Module.Flat R C] (f : C →ₐc[R] D)

/-- **Induced functions with inverted argument.** For an element `t` of the induced comodule
`Ind_f M`, the function `t' = (id ⊗ S) t`, with `t'(g) = t(g⁻¹)`, satisfies
`t'(g h) = h⁻¹ • t'(g)` for every point `g` of `C` and every point `h` of `D` with values in the
same commutative algebra. -/
theorem pointCochain_lTensor_antipode_convMul_mapDomain_of_mem_induced {t : M ⊗[R] C}
    (ht : t ∈ induced f.toCoalgHom M) (h : WithConv (D →ₐ[R] A)) (g : WithConv (C →ₐ[R] A)) :
    pointCochain M (g * f.mapDomain h).ofConv ((HopfAlgebra.antipode R (A := C)).lTensor M t) =
      endOfPoint M (h⁻¹).ofConv
        (pointCochain M g.ofConv ((HopfAlgebra.antipode R (A := C)).lTensor M t)) := by
  rw [pointCochain_lTensor_antipode, mul_inv_rev, ← map_inv,
    pointCochain_mapDomain_convMul_of_mem_induced f ht, pointCochain_lTensor_antipode]

end Antipode

section AntipodeUniversal

variable [CommSemiring C] [HopfAlgebra R C] [CommSemiring D] [HopfAlgebra R D]
variable [Comodule R D M] [Module.Flat R C] (f : C →ₐc[R] D)

/-- **The induced comodule on points, with inverted argument.** For commutative Hopf algebras
`C` and `D`, a function `t` lies in `Ind_f M` exactly when `t' = (id ⊗ S) t`, with
`t'(g) = t(g⁻¹)`, satisfies `t'(g h) = h⁻¹ • t'(g)` for every point `g` of `C` and every point
`h` of `D` with values in every commutative algebra. -/
theorem mem_induced_iff_forall_pointCochain_lTensor_antipode {t : M ⊗[R] C} :
    t ∈ induced f.toCoalgHom M ↔
      ∀ (A : Type max v w y) [CommSemiring A] [Algebra R A] (h : WithConv (D →ₐ[R] A))
        (g : WithConv (C →ₐ[R] A)),
        pointCochain M (g * f.mapDomain h).ofConv
            ((HopfAlgebra.antipode R (A := C)).lTensor M t) =
          endOfPoint M (h⁻¹).ofConv
            (pointCochain M g.ofConv ((HopfAlgebra.antipode R (A := C)).lTensor M t)) := by
  refine ⟨fun ht A _ _ h g ↦
      pointCochain_lTensor_antipode_convMul_mapDomain_of_mem_induced f ht h g,
    fun H ↦ (mem_induced_iff_forall_pointCochain.{u, v, w, x, y} f).mpr fun A _ _ h g ↦ ?_⟩
  have key := H A h⁻¹ g⁻¹
  rwa [pointCochain_lTensor_antipode, mul_inv_rev, ← map_inv, pointCochain_lTensor_antipode,
    inv_inv, inv_inv] at key

end AntipodeUniversal

/-! ### Comparison with coinduction of the points -/

section Coind

variable [Semiring C] [Bialgebra R C] [Module.Flat R C] [Semiring D] [Bialgebra R D]
variable [Comodule R D M] (f : C →ₐc[R] D)

variable (M A) in
/-- **Induction and coinduction on points.** The points of the scalar extension of `Ind_f M` are
functions on the points of `C`: `x` in `A ⊗[R] Ind_f M` has a value in `A ⊗[R] M` at each point
`g : C →ₐ[R] A`. This function is covariant under the points of `D`, and this gives an equivariant
map from the points of `Ind_f M` to the coinduction of the points of `M`. -/
noncomputable def inducedPointsHom :
    Representation.IntertwiningMap
      (pointsRepresentation (A := A) (induced f.toCoalgHom M) : Representation A _ _)
      (Representation.coind f.mapDomain (pointsRepresentation (A := A) M)) where
  toLinearMap := (LinearMap.pi fun g : WithConv (C →ₐ[R] A) ↦
      (pointCochain M g.ofConv ∘ₗ
        SMulMemClass.subtype (induced f.toCoalgHom M)).liftBaseChange A).codRestrict _ fun x ↦ by
    refine Representation.mem_coindV.mpr fun h g ↦ ?_
    simp only [LinearMap.pi_apply, pointsRepresentation_apply]
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a F =>
      simp only [LinearMap.liftBaseChange_tmul, map_smul, LinearMap.comp_apply,
        SMulMemClass.subtype_apply]
      rw [pointCochain_mapDomain_convMul_of_mem_induced f F.property]
  isIntertwining' a := LinearMap.ext fun x ↦ Subtype.ext <| funext fun g ↦ by
    have h := LinearMap.congr_fun ((Subcomodule.subtype
      (induced f.toCoalgHom M)).liftBaseChange_pointCochain_comp_endOfPoint g a) x
    simpa [pointsRepresentation_apply] using h

/-- The value at `g` of the function attached to `x` is the value at `g` of induced functions,
extended to `A ⊗[R] Ind_f M`. -/
theorem inducedPointsHom_apply (x : A ⊗[R] induced f.toCoalgHom M) (g : WithConv (C →ₐ[R] A)) :
    (inducedPointsHom M A f x).val g = (pointCochain M g.ofConv ∘ₗ
      SMulMemClass.subtype (induced f.toCoalgHom M)).liftBaseChange A x :=
  (rfl)

/-- The value at `g` of the function attached to `a ⊗ F` is `a • F(g)`. -/
@[simp]
theorem inducedPointsHom_tmul_apply (a : A) (F : induced f.toCoalgHom M)
    (g : WithConv (C →ₐ[R] A)) :
    (inducedPointsHom M A f (a ⊗ₜ F)).val g = a • pointCochain M g.ofConv (F : M ⊗[R] C) := by
  simp [inducedPointsHom_apply]

/-- At the image in `A` of a point `s` with values in `R`, the function attached to a point of
`Ind_f M` is the base change to `A` of the evaluation at `s`. -/
theorem inducedPointsHom_apply_mapValue_ofId (x : A ⊗[R] induced f.toCoalgHom M)
    (s : WithConv (C →ₐ[R] R)) :
    (inducedPointsHom M A f x).val (AlgHom.mapValue (Algebra.ofId R A) s) =
      ((TensorProduct.lid R M).toLinearMap ∘ₗ pointCochain M s.ofConv ∘ₗ
        SMulMemClass.subtype (induced f.toCoalgHom M)).baseChange A x := by
  rw [inducedPointsHom_apply, AlgHom.mapValue_apply, ofConv_toConv,
    liftBaseChange_pointCochain_ofId_comp]

end Coind

/-! ### Values on a coset -/

section Coset

variable [CommSemiring C] [HopfAlgebra R C] [Module.Flat R C] [CommSemiring D] [Bialgebra R D]
variable [Comodule R D M]

/-- On the coset `H s` an induced function is `h ↦ h • F(s)`. -/
theorem lTensor_restrictMulRight_of_mem_induced (f : C →ₐc[R] D)
    (s : WithConv (C →ₐ[R] R)) {t : M ⊗[R] C} (ht : t ∈ induced f.toCoalgHom M) :
    (f.restrictMulRight s).toLinearMap.lTensor M t =
      coact (TensorProduct.lid R M (pointCochain M s.ofConv t)) := by
  apply (TensorProduct.comm R M D).injective
  rw [← pointCochain_apply, ← AlgHom.id_comp (f.restrictMulRight s),
    ← ofConv_toConv ((AlgHom.id R D).comp _), BialgHom.toConv_comp_restrictMulRight,
    pointCochain_mapDomain_convMul_of_mem_induced f ht, AlgHom.mapValue_apply, ofConv_toConv,
    pointCochain_ofId_comp, endOfPoint_one_tmul, pointCochain_apply]
  simp

end Coset

/-! ### Evaluation of a translate -/

/-- **Evaluation of a translate.** The value at the identity of the translate of an induced function
`F` by a point `g` is the value of `F` at `g`. -/
theorem inducedEval_basePointsRepresentation [Semiring C] [HopfAlgebra R C] [Module.Flat R C]
    [Semiring D] [Bialgebra R D] [Comodule R D M] (f : C →ₐc[R] D) (g : WithConv (C →ₐ[R] R))
    (F : induced f.toCoalgHom M) :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    inducedEval f.toCoalgHom (basePointsRepresentation (H := C) (induced f.toCoalgHom M) g F) =
      TensorProduct.lid R M (pointCochain M g.ofConv F) := by
  let := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
  rw [basePointsRepresentation_apply_eq_tensorComponent, ← Hom.coe_toLinearMap,
    ← LinearMap.tensorComponent_rTensor, rTensor_inducedEval_coact, LinearMap.tensorComponent_def,
    pointCochain_apply, TensorProduct.lid_comm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

/-! ### Evaluation at a point as a morphism -/

section Eval

variable [Semiring C] [Bialgebra R C] [Module.Flat R C] [Semiring D] [Bialgebra R D]
variable [Comodule R D M] {E : Type*} [CommSemiring E] [Bialgebra R E] {f : C →ₐc[R] D}

/-- Let `s a = b s` for points `a` of `G` and `b` of `H`. Then the value at `s` of the translate by
`a` of an induced function `F` is `b • F(s)`. -/
private theorem baseChange_eval_endOfPoint {A : Type*} [CommSemiring A] [Algebra R A]
    {s : WithConv (C →ₐ[R] R)} {a : WithConv (C →ₐ[R] A)} {b : WithConv (D →ₐ[R] A)}
    (h : AlgHom.mapValue (Algebra.ofId R A) s * a =
      f.mapDomain b * AlgHom.mapValue (Algebra.ofId R A) s)
    (x : A ⊗[R] induced f.toCoalgHom M) :
    ((TensorProduct.lid R M).toLinearMap ∘ₗ pointCochain M s.ofConv ∘ₗ
        SMulMemClass.subtype (induced f.toCoalgHom M)).baseChange A
        (endOfPoint (induced f.toCoalgHom M) a.ofConv x) =
      endOfPoint M b.ofConv (((TensorProduct.lid R M).toLinearMap ∘ₗ pointCochain M s.ofConv ∘ₗ
        SMulMemClass.subtype (induced f.toCoalgHom M)).baseChange A x) := by
  -- Points of `G` act on the functions by right translation.
  have hright : (inducedPointsHom M A f (endOfPoint (induced f.toCoalgHom M) a.ofConv x)).val
      (AlgHom.mapValue (Algebra.ofId R A) s) =
        (inducedPointsHom M A f x).val (AlgHom.mapValue (Algebra.ofId R A) s * a) := by
    rw [← pointsRepresentation_apply, (inducedPointsHom M A f).isIntertwining]
    simp
  rw [← inducedPointsHom_apply_mapValue_ofId, ← inducedPointsHom_apply_mapValue_ofId, hright, h,
    (inducedPointsHom M A f x).property, pointsRepresentation_apply]

/-- Evaluation at a point `s` with `s n = θ(n) s` is compatible with the coactions of `N`. -/
private theorem rTensor_eval_lTensor_coact {s : WithConv (C →ₐ[R] R)} {g : C →ₐc[R] E}
    {θ : D →ₐc[R] E}
    (h : AlgHom.mapValue (Algebra.ofId R E) s * g.mapDomain (toConv (AlgHom.id R E)) =
      f.mapDomain (toConv (θ : D →ₐ[R] E)) * AlgHom.mapValue (Algebra.ofId R E) s)
    (F : induced f.toCoalgHom M) :
    ((TensorProduct.lid R M).toLinearMap ∘ₗ pointCochain M s.ofConv ∘ₗ
        SMulMemClass.subtype (induced f.toCoalgHom M)).rTensor E
        ((g : C →ₐ[R] E).toLinearMap.lTensor _ (coact F)) =
      (θ : D →ₐ[R] E).toLinearMap.lTensor M
        (coact (TensorProduct.lid R M (pointCochain M s.ofConv F))) := by
  -- Both sides are values at the point `s n`, for the universal point `n` of `N`.
  have key := baseChange_eval_endOfPoint h (1 ⊗ₜ F)
  rw [LinearMap.baseChange_tmul, endOfPoint_one_tmul, endOfPoint_one_tmul, ← pointCochain_rTensor,
    pointCochain_apply, pointCochain_apply] at key
  rw [← LinearMap.lTensor_rTensor_comm]
  simpa [BialgHom.mapDomain_apply] using (TensorProduct.comm R M E).injective key

variable (M) in
/-- **Evaluation at a point that intertwines two subgroups.** Let `N → G` be a homomorphism dual to
`g`, and `s` a point of `G` with `s n = θ(n) s` for a homomorphism `θ : N → H`. Evaluation at `s` is
a morphism of representations of `N` from the restriction of the induced module to `M`, on which `N`
acts through `θ`. -/
noncomputable def inducedEvalAt (s : WithConv (C →ₐ[R] R)) (g : C →ₐc[R] E) (θ : D →ₐc[R] E)
    (h : AlgHom.mapValue (Algebra.ofId R E) s * g.mapDomain (toConv (AlgHom.id R E)) =
      f.mapDomain (toConv (θ : D →ₐ[R] E)) * AlgHom.mapValue (Algebra.ofId R E) s) :
    letI := Corestrict (M := induced f.toCoalgHom M) g.toCoalgHom
    letI := Corestrict (M := M) θ.toCoalgHom
    Hom R E (induced f.toCoalgHom M) M :=
  letI := Corestrict (M := induced f.toCoalgHom M) g.toCoalgHom
  letI := Corestrict (M := M) θ.toCoalgHom
  { toLinearMap := (TensorProduct.lid R M).toLinearMap ∘ₗ pointCochain M s.ofConv ∘ₗ
      SMulMemClass.subtype (induced f.toCoalgHom M)
    map_coact := LinearMap.ext fun F ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, corestrict_coact_apply,
        corestrict_coact_apply, BialgHom.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap,
        BialgHom.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap, ← LinearMap.lTensor_def,
        ← LinearMap.lTensor_def, ← LinearMap.rTensor_def]
      exact rTensor_eval_lTensor_coact h F }

/-- Evaluation at `s` sends an induced function to its value at `s`. -/
@[simp]
theorem inducedEvalAt_apply (s : WithConv (C →ₐ[R] R)) (g : C →ₐc[R] E) (θ : D →ₐc[R] E)
    (h : AlgHom.mapValue (Algebra.ofId R E) s * g.mapDomain (toConv (AlgHom.id R E)) =
      f.mapDomain (toConv (θ : D →ₐ[R] E)) * AlgHom.mapValue (Algebra.ofId R E) s)
    (F : induced f.toCoalgHom M) :
    letI := Corestrict (M := induced f.toCoalgHom M) g.toCoalgHom
    letI := Corestrict (M := M) θ.toCoalgHom
    inducedEvalAt M s g θ h F = TensorProduct.lid R M (pointCochain M s.ofConv F) :=
  (rfl)

end Eval

end TauCeti.Comodule
