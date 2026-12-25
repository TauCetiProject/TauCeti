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
# The comparison of `Y_μ(N)` with `Y₁(N)` over a base with a primitive root of unity

Let `N ≥ 4`, let `B` be a scheme with a primitive section `ζ` of `μ_N`, and let `Y` be an
elliptic curve representing the multiplicative level problem over `B`, so that its base is the
moduli scheme `Y_μ(N)` of pairs `(E, α)` with `α : μ_N ↪ E[N]`. Evaluation at `ζ` gives the morphism
`v_ζ : Y_μ(N) ⟶ Y₁(N)`, `(E, α) ↦ (E, α(ζ))`, to the curve `Y₁(N)` over `ℤ`
(`TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelToYOne`).

The morphism `v_ζ` exhibits `Y_μ(N)` as the base change of `Y₁(N)` to `B`. When `B` is the spectrum
of a field `F`, so that `ζ` is a primitive `N`-th root of unity in `F`, the point classifying a
Weierstrass equation `W` over `F` with a level structure `α` goes to the point whose coordinates are
the coefficients of the Tate normal form of `(W, α(ζ))`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelToYOne`: the morphism `v_ζ`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.base_comp_multiplicativeLevelToYOne`: the modular
  description of `v_ζ`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isPullback_multiplicativeLevelToYOne`: `Y_μ(N)` is the
  base change of `Y₁(N)` to `B`, through `v_ζ`.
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

variable {B : Scheme.{u}} {Y : EllObj B} {ζ : 𝟙_ (Over B) ⟶ (mu B N).X}

/-- **The morphism `v_ζ : Y_μ(N) ⟶ Y₁(N)`**, `(E, α) ↦ (E, α(ζ))`, from the base of an object
representing the multiplicative level problem over a scheme `B` with a primitive section `ζ` of
`μ_N` to the curve `Y₁(N)` over `ℤ`. -/
noncomputable def multiplicativeLevelToYOne (hζ : IsPrimitiveSection ζ) (h4 : 4 ≤ N)
    (h : (multiplicativeLevel B N).RepresentableBy Y) : Y.base ⟶ UniversalTate.yOne.{u} N :=
  (h.uniqueUpToIso (multiplicativeLevelRepresentableBy hζ h4)).hom.base ≫
    (EllObj.yOneBaseIso B N).hom ≫ prod.snd

/-- **The modular description of `v_ζ`.** Let an arrow `k : X ⟶ Y` classify a multiplicative level
structure on `X`. The composite of `v_ζ` with the morphism of bases of `k` comes from the arrow from
`X` to `Y₁(N)` over `B` that classifies the same level structure through `(E, α) ↦ (E, α(ζ))`
(`multiplicativeLevelRepresentableBy`). -/
theorem base_comp_multiplicativeLevelToYOne (hζ : IsPrimitiveSection ζ) (h4 : 4 ≤ N)
    (h : (multiplicativeLevel B N).RepresentableBy Y) {X : EllObj B} (k : X ⟶ Y) :
    k.base ≫ multiplicativeLevelToYOne hζ h4 h =
      ((multiplicativeLevelRepresentableBy hζ h4).homEquiv.symm (h.homEquiv k)).base ≫
        (EllObj.yOneBaseIso B N).hom ≫ prod.snd := by
  have hk : k ≫ (h.uniqueUpToIso (multiplicativeLevelRepresentableBy hζ h4)).hom =
      (multiplicativeLevelRepresentableBy hζ h4).homEquiv.symm (h.homEquiv k) := by
    rw [Equiv.eq_symm_apply, Functor.RepresentableBy.homEquiv_comp, h.homEquiv_uniqueUpToIso_hom,
      ← h.homEquiv_eq]
  rw [multiplicativeLevelToYOne, ← hk, EllObj.comp_base, Category.assoc]

/-- **`Y_μ(N)` is the base change of `Y₁(N)`** to a base `B` with a primitive section of `μ_N`,
through `v_ζ`. The square lies over any terminal scheme `T`, such as `Spec ℤ`. -/
theorem isPullback_multiplicativeLevelToYOne (hζ : IsPrimitiveSection ζ) (h4 : 4 ≤ N)
    (h : (multiplicativeLevel B N).RepresentableBy Y) {T : Scheme.{u}} (hT : IsTerminal T)
    (a : UniversalTate.yOne.{u} N ⟶ T) (b : B ⟶ T) :
    IsPullback (multiplicativeLevelToYOne hζ h4 h) Y.structureMap a b := by
  let e := h.uniqueUpToIso (multiplicativeLevelRepresentableBy hζ h4)
  -- `B × Y₁(N)` is the base change of `Y₁(N)` to `B`, as `T` is terminal
  have hP : IsPullback (prod.snd : B ⨯ UniversalTate.yOne.{u} N ⟶ _) prod.fst _ _ :=
    (IsPullback.of_isLimit_binaryFan_of_isTerminal (prodIsProd _ _) hT).flip
  refine hP.of_iso (asIso e.hom.base ≪≫ EllObj.yOneBaseIso B N).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ (hT.hom_ext _ _) (hT.hom_ext _ _)
  · simp [multiplicativeLevelToYOne, e]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp, Iso.trans_hom, asIso_hom,
      Category.assoc, EllObj.yOneBaseIso_hom_fst, EllObj.Hom.base_structureMap]

/-- `Y_μ(N)` over a ring `R` with a primitive section of `μ_N` is the base change of `Y₁(N)` along
`ℤ ⟶ R`, through `v_ζ`. Here `Y₁(N)` is a scheme over `ℤ` through `Spec ℤ[A, B][Δ⁻¹]`. -/
theorem isPullback_multiplicativeLevelToYOne_algebraMap {R : Type} [CommRing R]
    {Y : EllObj (Spec (.of R))} {ζ : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X}
    (hζ : IsPrimitiveSection ζ) (h4 : 4 ≤ N)
    (h : (multiplicativeLevel (Spec (.of R)) N).RepresentableBy Y) :
    IsPullback (multiplicativeLevelToYOne hζ h4 h) Y.structureMap
      (UniversalTate.yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} UniversalTate.Ring))
      (Spec.algebraMap ℤ R) :=
  isPullback_multiplicativeLevelToYOne hζ h4 h specZIsTerminal _ _

/-- **The Tate coordinates of `v_ζ(W, α)`.** The morphism `v_ζ` sends the point classifying a
Weierstrass equation `W` with a multiplicative level structure `α` to the point of `Y₁(N)` whose
coordinates are the coefficients of the Tate normal form of `(W, α(ζ))`. -/
theorem coe_yOnePointsEquiv_classifyingPoint_comp {F : Type u} [Field F] [DecidableEq F]
    {Y : EllObj (Spec (.of F))} {ζ : F} (hζ : IsPrimitiveRoot ζ N) (h4 : 4 ≤ N)
    (h : (multiplicativeLevel (Spec (.of F)) N).RepresentableBy Y) (W : WeierstrassCurve F)
    [W.IsElliptic] (α : (multiplicativeLevel (Spec (.of F)) N).obj (op W.toEllObj)) :
    (UniversalTate.yOnePointsEquiv F N
        ((h.classifyingPoint W α).val ≫
          multiplicativeLevelToYOne hζ.isPrimitiveSection h4 h) : F × F) =
      (⟨W, (W.multiplicativeLevelEquivExactOrder hζ α).val⟩ :
        PointedWeierstrassCurve F).tateNormalFormCoeffs := by
  let R := multiplicativeLevelRepresentableBy hζ.isPrimitiveSection h4
  have hf := comp_multiplicativeLevelRepresentableBy_homEquiv hζ.isPrimitiveSection h4
    (R.homEquiv.symm α)
  rw [Equiv.apply_symm_apply, toEllObj_structureMap, GroupScheme.muSectionPullback_id,
    ← toEllipticCurveGeomPointsMulEquiv_symm_ofAdd_coe_multiplicativeLevelEquivExactOrder] at hf
  rw [← UniversalTate.coe_yOnePointsEquiv_base_comp_yOneBaseIso_hom_snd _ hf.symm,
    Functor.RepresentableBy.classifyingPoint_val, base_comp_multiplicativeLevelToYOne,
    Equiv.apply_symm_apply]

end TauCeti.AlgebraicGeometry.ModuliProblem
