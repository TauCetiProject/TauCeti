/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity.Primitive
public import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Comparison
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Multiplicative level structures over a base with a primitive root of unity

Let `N ≥ 1` and let `B` be a scheme with a primitive section `ζ` of `μ_N`
(`TauCeti.GroupScheme.IsPrimitiveSection`), for instance `Spec ℂ` with `ζ = exp(2πi/N)`. For an
elliptic curve `E` over a scheme `S` over `B`, evaluation at `ζ` identifies the closed immersions of
group schemes `α : μ_N ↪ E[N]` with the sections of `E` of exact order `N`, by `α ↦ α(ζ)`
(`EllipticCurveGeom.muImmersionEquivExactOrder`). Indeed `ζ` splits `μ_N`, so a homomorphism
`α : μ_N ⟶ E[N]` is determined by the section `P = α(ζ)`, which can be any section killed by `N`;
since `N` is invertible, `E[N]` is étale, and `α` is a closed immersion exactly when none of
`P, 2P, …, (N - 1)P` meets the zero section.

This identification commutes with base change, so `(E, α) ↦ (E, α(ζ))` is an isomorphism over
`Ell/B` from the multiplicative level problem to `[Γ₁(N)]`
(`ModuliProblem.multiplicativeLevelIsoGammaOne`).
It keeps the elliptic curve, and it depends on `ζ`. It intertwines the diamond operators
`⟨a⟩(E, α) = (E, α ∘ [a])` and `⟨a⟩(E, P) = (E, aP)`
(`ModuliProblem.multiplicativeLevelDiamondHom_comp_multiplicativeLevelIsoGammaOne_hom`).

For `N ≥ 4` it follows that the multiplicative level problem over `B` is represented by the modular
curve `Y₁(N)` over `B`, with a universal marking which carries `ζ` to the universal point `(0, 0)`
of the Tate normal form (`ModuliProblem.multiplicativeLevelRepresentableBy`,
`ModuliProblem.comp_multiplicativeLevelRepresentableBy_homEquiv`). So over `B` the curve `Y_μ(N)`
exists, is isomorphic to `Y₁(N)`, and is smooth.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.muImmersionEquivExactOrder`: closed immersions of
  group schemes `μ_N ↪ E[N]` are sections of exact order `N`, through evaluation at `ζ`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelIsoGammaOne`: the isomorphism
  `(E, α) ↦ (E, α(ζ))` of moduli problems.
* `TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelRepresentableBy`: for `N ≥ 4`, the
  curve `Y₁(N)` represents the multiplicative level problem over `B`.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isClosedImmersion_left_iff_isOfExactOrder`: a
  homomorphism `α : μ_N ⟶ E[N]` is a closed immersion exactly when `α(ζ)` has exact order `N`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.natCard_muImmersion`: over a separably closed field
  in which `N` is invertible, there are `J₂(N)` closed immersions of group schemes `μ_N ↪ E[N]`.
* `ModuliProblem.multiplicativeLevelDiamondHom_comp_multiplicativeLevelIsoGammaOne_hom`: the
  isomorphism commutes with the diamond operators, also on each object
  (`multiplicativeLevelDiamondHom_app_multiplicativeLevelIsoGammaOne_hom_app`).
* `ModuliProblem.smoothOfRelativeDimension_one_multiplicativeLevel_structureMap`: for `N ≥ 4`, any
  curve `Y_μ(N)` over `B` is smooth of relative dimension one.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.4, §3.7 and Chapter 4.
* M. Fütterer, *Motivic p-adic L-functions for families of modular forms*, doctoral thesis,
  Heidelberg, 2018, Chapter II §3.4: the multiplicative marking `μ_N ↪ E[N]`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry

open GroupScheme (mu muSectionPullback IsPrimitiveSection)

variable {N : ℕ} [NeZero N]

namespace EllipticCurveGeom

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {ζ : 𝟙_ (Over S) ⟶ (mu S N).X}

/-- **Closed immersions `μ_N ↪ E[N]` and points of exact order `N`.** For a primitive section `ζ` of
`μ_N` over `S`, a homomorphism `α : μ_N ⟶ E[N]` of group schemes over `S` is a closed immersion
exactly when the section `α(ζ)` of `E` has exact order `N`. -/
theorem isClosedImmersion_left_iff_isOfExactOrder (hζ : IsPrimitiveSection ζ)
    (α : (mu S N).X ⟶ (E.torsion N).X) [IsMonHom α] :
    IsClosedImmersion α.left ↔ E.IsOfExactOrder (ζ ≫ α ≫ E.torsionι N) N := by
  have hN := hζ.natCast_residueField_ne_zero
  have h0 (s : S) : E.zero s = (1 : 𝟙_ (Over S) ⟶ Over.mk E.structureMap).left s := by
    simp [hom_one_left]
  rw [isOfExactOrder_iff_forall_pow_left_apply_ne hN (GroupScheme.mu_comp_pow_eq_one ζ _)]
  simp only [h0]
  refine ⟨fun _ k hk hkN s h ↦ GroupScheme.isPrimitiveSection_iff.mp hζ k hk hkN s ?_,
    fun h ↦ ?_⟩
  · have : Mono α := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono α.left))
    rwa [← MonObj.pow_comp, ← MonObj.one_comp (α ≫ E.torsionι N),
      comp_left_apply_eq_iff_of_mono] at h
  · have : Etale (E.torsion N).X.hom :=
      E.etale_torsion_hom_of_forall_intCast_ne_zero (by exact_mod_cast hN)
    have : IsOpenImmersion α.left := by
      refine GroupScheme.isOpenImmersion_left_of_forall_pow_left_apply_ne (ζ := ζ) α
        fun k hk hkN s hs ↦ h k hk hkN s ?_
      rwa [← Category.assoc, ← MonObj.pow_comp, ← MonObj.one_comp (E.torsionι N),
        comp_left_apply_eq_iff_of_mono]
    have : IsFinite (α.left ≫ (E.torsion N).X.hom) := by rw [Over.w]; infer_instance
    have : IsFinite α.left := .of_comp _ (E.torsion N).X.hom
    exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨inferInstance, inferInstance⟩

/-- **Evaluation at a primitive root of unity.** For a primitive section `ζ` of `μ_N` over `S`, the
map `α ↦ α(ζ)` is a bijection from the closed immersions of group schemes `μ_N ↪ E[N]` to the
sections of `E` of exact order `N`. -/
noncomputable def muImmersionEquivExactOrder (hζ : IsPrimitiveSection ζ) :
    {α : (mu S N).X ⟶ (E.torsion N).X // IsMonHom α ∧ IsClosedImmersion α.left} ≃
      {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap // E.IsOfExactOrder P N} :=
  .ofBijective (fun α ↦ ⟨ζ ≫ α.val ≫ E.torsionι N,
    have := α.property.1
    (isClosedImmersion_left_iff_isOfExactOrder hζ α.val).mp α.property.2⟩) <| by
  refine ⟨fun α β h ↦ Subtype.ext ?_, fun P ↦ ?_⟩
  · have h' : ζ ≫ α.val = ζ ≫ β.val :=
      torsion_hom_ext (by simpa only [Category.assoc] using congrArg Subtype.val h)
    have h'' : (⟨α.val, α.property.1⟩ : {f : (mu S N).X ⟶ (E.torsion N).X // IsMonHom f}) =
        ⟨β.val, β.property.1⟩ := hζ.homEquiv.injective (Subtype.ext (by simpa using h'))
    exact Subtype.mk.inj h''
  · let P' := torsionLift (n := N) P.val (by
      rw [comp_mulBy, zpow_natCast, P.property.pow_eq_one])
    have hP' : P' ≫ E.torsionι N = P.val := torsionLift_torsionι _ _
    let f := hζ.homEquiv.symm ⟨P', by
      rw [← cancel_mono (E.torsionι N), MonObj.pow_comp, hP', P.property.pow_eq_one,
        MonObj.one_comp]⟩
    have hf : ζ ≫ f.val ≫ E.torsionι N = P.val := by
      rw [← Category.assoc, hζ.comp_homEquiv_symm, hP']
    have := f.property
    exact ⟨⟨f.val, f.property, (isClosedImmersion_left_iff_isOfExactOrder hζ f.val).mpr
      (hf ▸ P.property)⟩, Subtype.ext hf⟩

/-- `muImmersionEquivExactOrder` evaluates a closed immersion `μ_N ↪ E[N]` at `ζ`. -/
@[simp]
theorem coe_muImmersionEquivExactOrder_apply (hζ : IsPrimitiveSection ζ)
    (α : {α : (mu S N).X ⟶ (E.torsion N).X // IsMonHom α ∧ IsClosedImmersion α.left}) :
    (muImmersionEquivExactOrder hζ α).val = ζ ≫ α.val ≫ E.torsionι N :=
  (rfl)

/-- The closed immersion `μ_N ↪ E[N]` attached to a point `P` of exact order `N` carries `ζ` to
`P`. -/
@[reassoc (attr := simp)]
theorem comp_muImmersionEquivExactOrder_symm (hζ : IsPrimitiveSection ζ)
    (P : {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap // E.IsOfExactOrder P N}) :
    ζ ≫ ((muImmersionEquivExactOrder hζ).symm P).val ≫ E.torsionι N = P.val :=
  congrArg Subtype.val ((muImmersionEquivExactOrder hζ).apply_symm_apply P)

/-- **The number of multiplicative level structures.** Over a separably closed field in which `N` is
invertible, an elliptic curve `E` has `J₂(N) = N² ∏_{p ∣ N} (1 - p⁻²)` closed immersions of group
schemes `μ_N ↪ E[N]`, as many as points of exact order `N`. -/
theorem natCard_muImmersion {K : Type u} [Field K] [IsSepClosed K]
    (E : EllipticCurveGeom (Spec (.of K))) (hN : (N : K) ≠ 0) :
    (Nat.card {α : (mu (Spec (.of K)) N).X ⟶ (E.torsion N).X //
      IsMonHom α ∧ IsClosedImmersion α.left} : ℤ) =
        ArithmeticFunction.jordanTotient 2 N := by
  have : NeZero (N : K) := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  rw [Nat.card_congr (muImmersionEquivExactOrder hζ.isPrimitiveSection),
    E.natCard_isOfExactOrder hN]

end EllipticCurveGeom

namespace ModuliProblem

variable {B : Scheme.{u}} {ζ : 𝟙_ (Over B) ⟶ (mu B N).X} (hζ : IsPrimitiveSection ζ)

/-- **The isomorphism `(E, α) ↦ (E, α(ζ))`** from the multiplicative level problem to `[Γ₁(N)]` over
`Ell/B`, for a primitive section `ζ` of `μ_N` over `B`. -/
noncomputable def multiplicativeLevelIsoGammaOne : multiplicativeLevel B N ≅ gammaOne B N :=
  NatIso.ofComponents
    (fun X ↦ ((multiplicativeLevelEquiv X.unop).trans
      ((EllipticCurveGeom.muImmersionEquivExactOrder (hζ.pullback X.unop.structureMap)).trans
        (gammaOneEquiv X.unop).symm)).toIso)
    fun {X Y} φ ↦ by
      ext α
      apply (gammaOneEquiv Y.unop).injective
      apply Subtype.ext
      have h := gammaOneEquiv_map (N := N) φ.unop
      have h' := multiplicativeLevelEquiv_map (N := N) φ.unop
      rw [Quiver.Hom.op_unop] at h h'
      simp [h, h', EllipticCurveGeom.pointsPullback_comp_torsionι,
        ← GroupScheme.muSectionPullback_comp]

/-- The point of exact order `N` attached to a multiplicative level structure `α` is `α(ζ)`. -/
@[simp]
theorem gammaOneEquiv_multiplicativeLevelIsoGammaOne_hom_app (X : EllObj B)
    (α : (multiplicativeLevel B N).obj (op X)) :
    (gammaOneEquiv X ((multiplicativeLevelIsoGammaOne hζ).hom.app (op X) α)).val =
      muSectionPullback N X.structureMap ζ ≫ (multiplicativeLevelEquiv X α).val ≫
        X.curve.torsionι N := by
  simp [multiplicativeLevelIsoGammaOne]

/-- The multiplicative level structure attached to a point `P` of exact order `N` carries `ζ` to
`P`. -/
@[simp]
theorem comp_multiplicativeLevelIsoGammaOne_inv_app (X : EllObj B)
    (P : (gammaOne B N).obj (op X)) :
    muSectionPullback N X.structureMap ζ ≫
        (multiplicativeLevelEquiv X ((multiplicativeLevelIsoGammaOne hζ).inv.app (op X) P)).val ≫
          X.curve.torsionι N =
      (gammaOneEquiv X P).val := by
  rw [← gammaOneEquiv_multiplicativeLevelIsoGammaOne_hom_app hζ]
  simp

/-- **The isomorphism commutes with the diamond operators**: `(α ∘ [a])(ζ) = a α(ζ)`. -/
@[reassoc (attr := simp)]
theorem multiplicativeLevelDiamondHom_comp_multiplicativeLevelIsoGammaOne_hom (a : (ZMod N)ˣ) :
    multiplicativeLevelDiamondHom a ≫ (multiplicativeLevelIsoGammaOne hζ).hom =
      (multiplicativeLevelIsoGammaOne hζ).hom ≫ gammaOneDiamondHom a := by
  refine gammaOne_hom_ext fun X α ↦ ?_
  have := (multiplicativeLevelEquiv X α).property.1
  have h : muSectionPullback N X.structureMap ζ ≫ (GroupScheme.muPow X.base N a).hom.hom ≫
      (multiplicativeLevelEquiv X α).val ≫ X.curve.torsionι N =
        (muSectionPullback N X.structureMap ζ ≫ (multiplicativeLevelEquiv X α).val ≫
          X.curve.torsionι N) ^ (a.val.cast : ℤ) := by
    rw [← Category.assoc, GroupScheme.comp_muPow, MonObj.pow_comp, ZMod.cast_eq_val, zpow_natCast]
  simpa using h

/-- On each object, applying the diamond operator `⟨a⟩` to a multiplicative level structure and then
evaluating at `ζ` is the same as evaluating at `ζ` and then applying `⟨a⟩`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem multiplicativeLevelDiamondHom_app_multiplicativeLevelIsoGammaOne_hom_app (a : (ZMod N)ˣ)
    (Y : (EllObj B)ᵒᵖ) :
    (multiplicativeLevelDiamondHom a).app Y ≫ (multiplicativeLevelIsoGammaOne hζ).hom.app Y =
      (multiplicativeLevelIsoGammaOne hζ).hom.app Y ≫ (gammaOneDiamondHom a).app Y := by
  rw [← NatTrans.comp_app, multiplicativeLevelDiamondHom_comp_multiplicativeLevelIsoGammaOne_hom,
    NatTrans.comp_app]

/-- **The curve `Y_μ(N)` over a base with a primitive root of unity.** For `N ≥ 4` and a primitive
section `ζ` of `μ_N` over `B`, the modular curve `Y₁(N)` over `B` represents the multiplicative
level problem, through the isomorphism `(E, α) ↦ (E, α(ζ))`. -/
noncomputable def multiplicativeLevelRepresentableBy (h4 : 4 ≤ N) :
    (multiplicativeLevel B N).RepresentableBy (EllObj.yOne B N) :=
  (gammaOneRepresentableBy (hN := hζ.natCast_residueField_ne_zero) h4).ofIso
    (multiplicativeLevelIsoGammaOne hζ).symm

include hζ in
/-- **`Y_μ(N)` is a smooth curve** over a base with a primitive section of `μ_N`, for `N ≥ 4`: the
base of any object representing the multiplicative level problem is smooth of relative dimension
one. -/
theorem smoothOfRelativeDimension_one_multiplicativeLevel_structureMap (h4 : 4 ≤ N) {Y : EllObj B}
    (h : (multiplicativeLevel B N).RepresentableBy Y) :
    SmoothOfRelativeDimension 1 Y.structureMap := by
  have := EllObj.smoothOfRelativeDimension_one_yOne_structureMap B N
    hζ.natCast_residueField_ne_zero h4
  rw [← (h.uniqueUpToIso (multiplicativeLevelRepresentableBy hζ h4)).hom.base_structureMap]
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1) _ _).mpr this

/-- The multiplicative level structure classified by an arrow `k` to `Y₁(N)` carries `ζ` to the
pull-back along `k` of the point `(0, 0)` of the universal Tate normal form. -/
@[simp]
theorem comp_multiplicativeLevelRepresentableBy_homEquiv (h4 : 4 ≤ N) {X : EllObj B}
    (k : X ⟶ EllObj.yOne B N) :
    muSectionPullback N X.structureMap ζ ≫
        (multiplicativeLevelEquiv X
          ((multiplicativeLevelRepresentableBy hζ h4).homEquiv k)).val ≫ X.curve.torsionι N =
      EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι B N).isPullback
        (k ≫ EllObj.yOneι B N).zero_total (EllObj.universalTatePoint B) := by
  have h : (multiplicativeLevelRepresentableBy hζ h4).homEquiv k =
      (multiplicativeLevelIsoGammaOne hζ).inv.app (op X)
        ((gammaOneRepresentableBy (hN := hζ.natCast_residueField_ne_zero) h4).homEquiv k) := by
    simp [multiplicativeLevelRepresentableBy, Functor.RepresentableBy.ofIso]
  rw [h, comp_multiplicativeLevelIsoGammaOne_inv_app,
    gammaOneEquiv_gammaOneRepresentableBy_homEquiv]

end ModuliProblem

end TauCeti.AlgebraicGeometry
