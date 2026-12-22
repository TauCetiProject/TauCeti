/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.OrthSum
public import TauCeti.Algebra.Module.ZLattice.RationalModel
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Operations

/-!
# The rational model of an orthogonal direct sum

For integral full lattices `L ⊆ E` and `M ⊆ F` in finite-dimensional real inner product spaces,
the orthogonal direct sum `L ⊕ M ⊆ WithLp 2 (E × F)` (`ZLattice.orthSum`) is again an integral
full lattice, so it has a rational model `ZLattice.ratModel` in `ℚ ⊗[ℤ] (L ⊕ M)`. This file
identifies that rational model with the orthogonal sum
`TauCeti.IntegralLattice.orthogonalSum` of the rational models of `L` and `M`.

The identification is the scalar extension `ℚ ⊗[ℤ] (L ⊕ M) ≃ (ℚ ⊗[ℤ] L) × (ℚ ⊗[ℤ] M)` of the
splitting `L ⊕ M ≃ L × M` (`ZLattice.ratModelOrthSumEquiv`). Read through the maps
`ZLattice.ratModelMap` into the real spaces, it takes the two components of a vector of
`WithLp 2 (E × F)`, so it maps the carrier of the rational model of `L ⊕ M` onto the product of
the two carriers and carries the rational form to the block-diagonal one, since
`⟪(x, y), (x', y')⟫ = ⟪x, x'⟫ + ⟪y, y'⟫`. It is therefore an isometry of integral lattices
(`ZLattice.ratModelOrthSumIsometry`).

On discriminant groups this isometry turns the real-model splitting
`A_{L ⊕ M} ≃ A_L × A_M` (`ZLattice.discriminantGroupOrthSumEquiv`) into the rational-model
splitting `TauCeti.IntegralLattice.discriminantGroupOrthogonalSumEquiv`, through the comparison
`ZLattice.ratModelDiscriminantGroupEquiv` of the discriminant groups of the two models
(`ZLattice.discriminantGroupOrthogonalSumEquiv_ratModelOrthSumIsometry`). For even `L` and `M`,
the rational model of `L ⊕ M` therefore has discriminant quadratic module isometric to the
orthogonal product of those of the rational models of `L` and `M`, by an isometry that acts on the
classes of `L^∨ ⊕ M^∨` as the real-model splitting does
(`ZLattice.ratModelOrthSumDiscriminantQuadraticIsometry`). This is the form in which the
product formulas for discriminant forms of orthogonal sums of rational lattices apply to
lattices in Euclidean space.

## Main definitions

* `ZLattice.ratModelOrthSumEquiv L M`: the `ℚ`-linear splitting
  `ℚ ⊗[ℤ] (L ⊕ M) ≃ (ℚ ⊗[ℤ] L) × (ℚ ⊗[ℤ] M)`.
* `ZLattice.ratModelOrthSumIsometry hL hM`: the isometry from the rational model of `L ⊕ M` to
  the orthogonal sum of the rational models of `L` and `M`.
* `ZLattice.ratModelOrthSumDiscriminantQuadraticIsometry hL hM`: for even `L` and `M`,
  the induced isometry of discriminant quadratic modules.

## Main results

* `ZLattice.ratModelMap_ratModelOrthSumEquiv_fst`, `ZLattice.ratModelMap_ratModelOrthSumEquiv_snd`:
  read in the real spaces, the splitting takes the two components.
* `ZLattice.ratModelMap_ratModelOrthSumEquiv_symm`: read in `WithLp 2 (E × F)`, its inverse pairs
  the two components.
* `ZLattice.discriminantGroupOrthogonalSumEquiv_ratModelOrthSumIsometry`: the comparison of the
  two models intertwines the real-model and rational-model splittings of the discriminant group of
  an orthogonal sum.
* `ZLattice.ratModelOrthSumDiscriminantQuadraticIsometry_ratModelDiscriminantGroupEquiv`: the
  discriminant quadratic isometry acts on classes as the real-model splitting.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.1.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module TensorProduct WithLp
open scoped RealInnerProductSpace

namespace ZLattice

/-! ### The splitting of the rational vector space -/

section Splitting

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

/-- The splitting `ℚ ⊗[ℤ] (L ⊕ M) ≃ (ℚ ⊗[ℤ] L) × (ℚ ⊗[ℤ] M)` of the scalar extension of an
orthogonal direct sum: the scalar extension of `ZLattice.orthSumEquivProd`, followed by the
distributivity of `ℚ ⊗[ℤ] -` over products. -/
noncomputable def ratModelOrthSumEquiv (L : Submodule ℤ E) (M : Submodule ℤ F) :
    ℚ ⊗[ℤ] orthSum L M ≃ₗ[ℚ] (ℚ ⊗[ℤ] L) × (ℚ ⊗[ℤ] M) :=
  ((orthSumEquivProd L M).baseChange ℤ ℚ _ _).trans (prodRight ℤ ℚ ℚ L M)

/-- On a pure tensor, the splitting tensors each component. -/
@[simp]
theorem ratModelOrthSumEquiv_tmul (L : Submodule ℤ E) (M : Submodule ℤ F) (q : ℚ)
    (v : orthSum L M) :
    ratModelOrthSumEquiv L M (q ⊗ₜ[ℤ] v) =
      (q ⊗ₜ[ℤ] (orthSumEquivProd L M v).1, q ⊗ₜ[ℤ] (orthSumEquivProd L M v).2) := by
  simp [ratModelOrthSumEquiv, LinearEquiv.baseChange_tmul, TensorProduct.prodRight_tmul]

end Splitting

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Read in `E`, the first component of the splitting is the first component in
`WithLp 2 (E × F)`. -/
@[simp]
theorem ratModelMap_ratModelOrthSumEquiv_fst (L : Submodule ℤ E) (M : Submodule ℤ F)
    (x : ℚ ⊗[ℤ] orthSum L M) :
    ratModelMap L (ratModelOrthSumEquiv L M x).1 = (ratModelMap (orthSum L M) x).fst := by
  induction x using TensorProduct.inductionOn with
  | tmul q v => simp
  | add x y hx hy => simp only [map_add, Prod.fst_add, hx, hy, add_fst]

/-- Read in `F`, the second component of the splitting is the second component in
`WithLp 2 (E × F)`. -/
@[simp]
theorem ratModelMap_ratModelOrthSumEquiv_snd (L : Submodule ℤ E) (M : Submodule ℤ F)
    (x : ℚ ⊗[ℤ] orthSum L M) :
    ratModelMap M (ratModelOrthSumEquiv L M x).2 = (ratModelMap (orthSum L M) x).snd := by
  induction x using TensorProduct.inductionOn with
  | tmul q v => simp
  | add x y hx hy => simp only [map_add, Prod.snd_add, hx, hy, add_snd]

/-- Read in `WithLp 2 (E × F)`, the inverse of the splitting pairs the two components read in `E`
and `F`. -/
@[simp]
theorem ratModelMap_ratModelOrthSumEquiv_symm (L : Submodule ℤ E) (M : Submodule ℤ F)
    (p : (ℚ ⊗[ℤ] L) × (ℚ ⊗[ℤ] M)) :
    ratModelMap (orthSum L M) ((ratModelOrthSumEquiv L M).symm p) =
      toLp 2 (ratModelMap L p.1, ratModelMap M p.2) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · rw [ofLp_fst, ← ratModelMap_ratModelOrthSumEquiv_fst, LinearEquiv.apply_symm_apply, ofLp_toLp]
  · rw [ofLp_snd, ← ratModelMap_ratModelOrthSumEquiv_snd, LinearEquiv.apply_symm_apply, ofLp_toLp]

/-! ### The isometry of rational models -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {L : Submodule ℤ E} {M : Submodule ℤ F} [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology M] [IsZLattice ℝ M]

/-- The splitting carries the form of the rational model of `L ⊕ M` to the block-diagonal form
of the orthogonal sum of the rational models. -/
private theorem form_ratModelOrthSumEquiv (hL : IsIntegral L) (hM : IsIntegral M)
    (x y : ℚ ⊗[ℤ] orthSum L M) :
    ((ratModel hL).orthogonalSum (ratModel hM)).form (ratModelOrthSumEquiv L M x)
        (ratModelOrthSumEquiv L M y) =
      (ratModel (isIntegral_orthSum_iff.mpr ⟨hL, hM⟩)).form x y := by
  apply Rat.cast_injective (α := ℝ)
  simp only [TauCeti.IntegralLattice.orthogonalSum_form, LinearMap.BilinForm.prod_apply,
    Rat.cast_add, ratModel_form_cast, ratModelMap_ratModelOrthSumEquiv_fst,
    ratModelMap_ratModelOrthSumEquiv_snd, prod_inner_apply, ofLp_fst, ofLp_snd]

/-- The splitting maps a vector into the carrier of the orthogonal sum of the rational models
exactly when the vector lies in the carrier of the rational model of `L ⊕ M`. -/
private theorem ratModelOrthSumEquiv_mem_carrier_iff (hL : IsIntegral L) (hM : IsIntegral M)
    (x : ℚ ⊗[ℤ] orthSum L M) :
    ratModelOrthSumEquiv L M x ∈ ((ratModel hL).orthogonalSum (ratModel hM)).carrier ↔
      x ∈ (ratModel (isIntegral_orthSum_iff.mpr ⟨hL, hM⟩)).carrier := by
  simp [TauCeti.IntegralLattice.orthogonalSum_carrier, Submodule.mem_prod, mem_ratModel_carrier_iff,
    mem_orthSum]

/-- **The rational model of an orthogonal direct sum is the orthogonal sum of the rational
models.** The splitting `ℚ ⊗[ℤ] (L ⊕ M) ≃ (ℚ ⊗[ℤ] L) × (ℚ ⊗[ℤ] M)` is an isometry from the
rational model of `L ⊕ M` to the orthogonal sum of the rational models of `L` and `M`. -/
noncomputable def ratModelOrthSumIsometry (hL : IsIntegral L) (hM : IsIntegral M) :
    TauCeti.IntegralLattice.Isometry (ratModel (isIntegral_orthSum_iff.mpr ⟨hL, hM⟩))
      ((ratModel hL).orthogonalSum (ratModel hM)) where
  toLinearEquiv := ratModelOrthSumEquiv L M
  map_app' := form_ratModelOrthSumEquiv hL hM
  map_carrier := by
    ext y
    rw [Submodule.mem_map_equiv, LinearEquiv.restrictScalars_symm_apply,
      ← ratModelOrthSumEquiv_mem_carrier_iff, LinearEquiv.apply_symm_apply]

/-- The isometry of rational models acts as the splitting `ZLattice.ratModelOrthSumEquiv`. -/
@[simp]
theorem coe_ratModelOrthSumIsometry (hL : IsIntegral L) (hM : IsIntegral M) :
    ⇑(ratModelOrthSumIsometry hL hM) = ratModelOrthSumEquiv L M :=
  (rfl)

/-! ### Discriminant groups and discriminant quadratic modules -/

open TauCeti.IntegralLattice (discriminantGroupOrthogonalSumEquiv_mk
  discriminantQuadraticIsometryOrthogonalSum discriminantQuadraticIsometryOrthogonalSum_apply)
open TauCeti.IntegralLattice.Isometry (discriminantGroupEquiv_mk
  discriminantQuadraticIsometry_apply)

/-- **The comparison of the two models intertwines the splittings of the discriminant group of an
orthogonal sum.** Transport a class of `A_{L ⊕ M} = (L ⊕ M)^∨ ⧸ (L ⊕ M)` to the rational model of
`L ⊕ M`, along the isometry `ZLattice.ratModelOrthSumIsometry` to the orthogonal sum of the
rational models, and split it there; the result is the pair of the transports to the rational
models of `L` and `M` of its two components under the real-model splitting
`ZLattice.discriminantGroupOrthSumEquiv`. -/
@[simp]
theorem discriminantGroupOrthogonalSumEquiv_ratModelOrthSumIsometry (hL : IsIntegral L)
    (hM : IsIntegral M) (c : DiscriminantGroup (orthSum L M)) :
    (ratModel hL).discriminantGroupOrthogonalSumEquiv (ratModel hM)
        ((ratModelOrthSumIsometry hL hM).discriminantGroupEquiv
          (ratModelDiscriminantGroupEquiv (isIntegral_orthSum_iff.mpr ⟨hL, hM⟩) c)) =
      (ratModelDiscriminantGroupEquiv hL (discriminantGroupOrthSumEquiv L M c).1,
        ratModelDiscriminantGroupEquiv hM (discriminantGroupOrthSumEquiv L M c).2) := by
  induction c using Submodule.Quotient.induction_on with
  | _ z =>
    simp only [ratModelDiscriminantGroupEquiv_mk, discriminantGroupEquiv_mk,
      discriminantGroupOrthogonalSumEquiv_mk, discriminantGroupOrthSumEquiv_mk, Prod.mk.injEq]
    refine ⟨congrArg _ (Subtype.ext (ratModelMap_injective ?_)),
      congrArg _ (Subtype.ext (ratModelMap_injective ?_))⟩ <;>
    simp

/-- **The discriminant quadratic module of the rational model of an orthogonal direct sum.** For
even `L` and `M`, the discriminant quadratic module of the rational model of `L ⊕ M` is isometric
to the orthogonal product of the discriminant quadratic modules of the rational models of `L` and
`M`: the isometry induced by `ZLattice.ratModelOrthSumIsometry`, followed by the splitting
`TauCeti.IntegralLattice.discriminantQuadraticIsometryOrthogonalSum`. -/
noncomputable def ratModelOrthSumDiscriminantQuadraticIsometry (hL : IsEven L) (hM : IsEven M) :
    TauCeti.FiniteQuadraticModule.Isometry
      ((ratModel (isIntegral_orthSum_iff.mpr ⟨hL.isIntegral, hM.isIntegral⟩)
        ).discriminantQuadraticModule
          ((isEven_ratModel_iff _).mpr (isEven_orthSum_iff.mpr ⟨hL, hM⟩)))
      (((ratModel hL.isIntegral).discriminantQuadraticModule
          ((isEven_ratModel_iff hL.isIntegral).mpr hL)).prod
        ((ratModel hM.isIntegral).discriminantQuadraticModule
          ((isEven_ratModel_iff hM.isIntegral).mpr hM))) :=
  ((ratModelOrthSumIsometry hL.isIntegral hM.isIntegral).discriminantQuadraticIsometry _).trans
    (discriminantQuadraticIsometryOrthogonalSum _ _ _ _)

/-- On a class of `A_{L ⊕ M}`, transported to the rational model of `L ⊕ M`, the discriminant
quadratic isometry `ZLattice.ratModelOrthSumDiscriminantQuadraticIsometry` is the real-model
splitting `ZLattice.discriminantGroupOrthSumEquiv`, transported to the rational models of `L` and
`M`. -/
@[simp]
theorem ratModelOrthSumDiscriminantQuadraticIsometry_ratModelDiscriminantGroupEquiv
    (hL : IsEven L) (hM : IsEven M) (c : DiscriminantGroup (orthSum L M)) :
    ratModelOrthSumDiscriminantQuadraticIsometry hL hM
        (ratModelDiscriminantGroupEquiv (isIntegral_orthSum_iff.mpr ⟨hL.isIntegral, hM.isIntegral⟩)
          c) =
      (ratModelDiscriminantGroupEquiv hL.isIntegral (discriminantGroupOrthSumEquiv L M c).1,
        ratModelDiscriminantGroupEquiv hM.isIntegral (discriminantGroupOrthSumEquiv L M c).2) := by
  -- The carrier of a discriminant quadratic module is the discriminant group only after unfolding
  -- `discriminantQuadraticModule`, so the application lemmas below do not match syntactically and
  -- `rw` cannot use them; they are chained with `Eq.trans`, which unifies up to that unfolding.
  refine (TauCeti.FiniteQuadraticModule.Isometry.trans_apply _ _ _).trans ?_
  refine (congrArg _ ((ratModelOrthSumIsometry hL.isIntegral hM.isIntegral
    ).discriminantQuadraticIsometry_apply _ _)).trans ?_
  refine (discriminantQuadraticIsometryOrthogonalSum_apply _ _ _ _ _).trans ?_
  exact discriminantGroupOrthogonalSumEquiv_ratModelOrthSumIsometry hL.isIntegral hM.isIntegral c

end ZLattice
