/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.ClassifyingPoint
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.FieldPoints
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.FieldPoints

/-!
# The comparison of `Y_μ(N)` with `Y₁(N)` over a field with a primitive root of unity

Let `N ≥ 4`, let `F` be a field with a primitive `N`-th root of unity `ζ`, and let `Y` be an
elliptic curve representing the multiplicative level problem over `F`, so that its base is the
moduli scheme `Y_μ(N)` of pairs `(E, α)` with `α : μ_N ↪ E[N]`. Evaluation at `ζ` gives the morphism
`v_ζ : Y_μ(N) ⟶ Y₁(N)`, `(E, α) ↦ (E, α(ζ))`, to the curve `Y₁(N)` over `ℤ`
(`TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelToYOne`).

The morphism `v_ζ` exhibits `Y_μ(N)` as the base change of `Y₁(N)` to `F`, so `Y_μ(N)` is a smooth
curve over `F`, and its `F`-points are those of `Y₁(N)`. The point classifying a Weierstrass
equation `W` with a level structure `α` goes to the point whose coordinates are the coefficients of
the Tate normal form of `(W, α(ζ))`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelToYOne`: the morphism `v_ζ`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.isPullback_multiplicativeLevelToYOne`: `Y_μ(N)` is the
  base change of `Y₁(N)` along `v_ζ`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.smoothOfRelativeDimension_one_structureMap`: `Y_μ(N)` is
  a smooth curve.
* `TauCeti.AlgebraicGeometry.ModuliProblem.coe_yOnePointsEquiv_classifyingPoint_comp`: the Tate
  coordinates of `v_ζ(W, α)`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapter 4.
* M. Fütterer, *Motivic p-adic L-functions for families of modular forms*, doctoral thesis,
  Heidelberg, 2018, Chapter II §3.4: the multiplicative marking `μ_N ↪ E[N]`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Opposite WeierstrassCurve

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

open GroupScheme (mu IsPrimitiveSection)

variable {N : ℕ} [NeZero N]

/-- **`Y_μ(N)` is a smooth curve** over a base with a primitive section of `μ_N`, for `N ≥ 4`: the
base of any object representing the multiplicative level problem is smooth of relative dimension
one. -/
theorem smoothOfRelativeDimension_one_structureMap {B : Scheme.{u}} {Y : EllObj B}
    {ζ : 𝟙_ (Over B) ⟶ (mu B N).X} (hζ : IsPrimitiveSection ζ) (h4 : 4 ≤ N)
    (h : (multiplicativeLevel B N).RepresentableBy Y) :
    SmoothOfRelativeDimension 1 Y.structureMap := by
  have := EllObj.smoothOfRelativeDimension_one_yOne_structureMap B N
    hζ.natCast_residueField_ne_zero h4
  rw [← (h.uniqueUpToIso (multiplicativeLevelRepresentableBy hζ h4)).hom.base_structureMap]
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1) _ _).mpr this

variable {F : Type u} [Field F] {Y : EllObj (Spec (.of F))} {ζ : F} (hζ : IsPrimitiveRoot ζ N)
  (h4 : 4 ≤ N) (h : (multiplicativeLevel (Spec (.of F)) N).RepresentableBy Y)

/-- **The morphism `v_ζ : Y_μ(N) ⟶ Y₁(N)`**, `(E, α) ↦ (E, α(ζ))`, from the base of an object
representing the multiplicative level problem over a field with a primitive root of unity `ζ` to the
curve `Y₁(N)` over `ℤ`. -/
noncomputable def multiplicativeLevelToYOne : Y.base ⟶ UniversalTate.yOne.{u} N :=
  (h.uniqueUpToIso (multiplicativeLevelRepresentableBy hζ.isPrimitiveSection h4)).hom.base ≫
    (EllObj.yOneBaseIso _ N).hom ≫ prod.snd

/-- **The Tate coordinates of `v_ζ(W, α)`.** The morphism `v_ζ` sends the point classifying a
Weierstrass equation `W` with a multiplicative level structure `α` to the point of `Y₁(N)` whose
coordinates are the coefficients of the Tate normal form of `(W, α(ζ))`. -/
theorem coe_yOnePointsEquiv_classifyingPoint_comp [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] (α : (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj)) :
    (UniversalTate.yOnePointsEquiv F N
        ((h.classifyingPoint W α).val ≫ multiplicativeLevelToYOne hζ h4 h) : F × F) =
      (⟨W, (W.multiplicativeLevelEquivExactOrder hζ α).val⟩ :
        PointedWeierstrassCurve F).tateNormalFormCoeffs := by
  let R := multiplicativeLevelRepresentableBy hζ.isPrimitiveSection h4
  have hf := comp_multiplicativeLevelRepresentableBy_homEquiv hζ.isPrimitiveSection h4
    (R.homEquiv.symm α)
  rw [Equiv.apply_symm_apply, toEllObj_structureMap, GroupScheme.muSectionPullback_id,
    ← symm_ofAdd_coe_multiplicativeLevelEquivExactOrder] at hf
  rw [← UniversalTate.coe_yOnePointsEquiv_base_comp_yOneBaseIso_hom_snd _ hf.symm,
    multiplicativeLevelToYOne, Functor.RepresentableBy.classifyingPoint_val,
    ← Category.assoc, ← EllObj.comp_base]
  congr 4
  rw [Equiv.eq_symm_apply, R.homEquiv_comp, h.homEquiv_uniqueUpToIso_hom, ← h.homEquiv_eq,
    Equiv.apply_symm_apply]

/-- **`Y_μ(N)` is the base change of `Y₁(N)`** to a field with a primitive `N`-th root of unity,
through `v_ζ`. Here `Y₁(N)` is a scheme over `ℤ` through `Spec ℤ[A, B][Δ⁻¹]`. -/
theorem isPullback_multiplicativeLevelToYOne {F : Type} [Field F] {Y : EllObj (Spec (.of F))}
    {ζ : F} (hζ : IsPrimitiveRoot ζ N) (h4 : 4 ≤ N)
    (h : (multiplicativeLevel (Spec (.of F)) N).RepresentableBy Y) :
    IsPullback (multiplicativeLevelToYOne hζ h4 h) Y.structureMap
      (UniversalTate.yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} UniversalTate.Ring))
      (Spec.algebraMap ℤ F) := by
  let e := h.uniqueUpToIso (multiplicativeLevelRepresentableBy hζ.isPrimitiveSection h4)
  -- `Spec F × Y₁(N)` is the base change of `Y₁(N)` to `Spec F`, as `Spec ℤ` is terminal
  have hP : IsPullback (prod.snd : Spec (.of F) ⨯ UniversalTate.yOne.{0} N ⟶ _) prod.fst _ _ :=
    (IsPullback.of_isLimit_binaryFan_of_isTerminal (prodIsProd _ _) specZIsTerminal).flip
  refine hP.of_iso (asIso e.hom.base ≪≫ EllObj.yOneBaseIso _ N).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ (specZIsTerminal.hom_ext _ _) (specZIsTerminal.hom_ext _ _)
  · simp [multiplicativeLevelToYOne, e]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp, Iso.trans_hom, asIso_hom,
      Category.assoc, EllObj.yOneBaseIso_hom_fst, EllObj.Hom.base_structureMap]

end TauCeti.AlgebraicGeometry.ModuliProblem
