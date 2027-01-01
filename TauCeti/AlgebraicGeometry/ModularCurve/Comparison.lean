/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.DrinfeldBasis.Naive
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Comparison
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Full
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.One
public import TauCeti.AlgebraicGeometry.ModularCurve.NaiveLevel
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Rank
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Comparison of Drinfeld and naive `[Γ₁(N)]`- and `[Γ(N)]`-structures

This file compares the integral Drinfeld moduli problems `[Γ₁(N)]` (`ModuliProblem.gammaOne`) and
`[Γ(N)]` (`ModuliProblem.gamma`) over `Ell/B` with their naive counterparts
(`ModuliProblem.gammaOneNaive`, `ModuliProblem.gammaNaive`), following Katz–Mazur §3.7:

1. **For `[Γ₁(N)]`**: over a base scheme `B` on which `N` is invertible, a point `P` of exact
   order `N` on an elliptic curve `E/S` over `B` gives the naive `[Γ₁(N)]`-structure `a ↦ aP`,
   injective on every fibre (`EllipticCurveGeom.IsOfExactOrder.isFiberwiseInjective`). This
   defines an isomorphism `[Γ₁(N)] ⟶ [Γ₁(N)]_naive` (`ModuliProblem.gammaOneToGammaOneNaive`).
   Consequently `[Γ₁(N)]` inherits rigidity (`ModuliProblem.isRigid_gammaOne`) and is represented
   by the fine curve `Y₁(N)` (`ModuliProblem.gammaOneRepresentableBy`) for `N ≥ 4`. It also
   inherits étaleness: the exact-order scheme of an elliptic curve `E/S` is étale over `S` when `N`
   is invertible on `S` (`EllipticCurveGeom.etale_exactOrderScheme_hom`), so `[Γ₁(N)]` is étale
   over `Ell/B` (`ModuliProblem.hasProperty_etale_gammaOneRelRepData`), and finite étale together
   with `ModuliProblem.hasProperty_isFinite_gammaOneRelRepData`.
2. **For `[Γ(N)]`**: over an arbitrary base `B`, every naive `[Γ(N)]`-structure is a Drinfeld
   basis (`EllipticCurveGeom.IsFiberwiseInjective.isDrinfeldBasis`), giving a
   `GL₂(ℤ/Nℤ)`-equivariant monomorphism `[Γ(N)]_naive ⟶ [Γ(N)]`
   (`ModuliProblem.gammaNaiveToGamma`). Over a base `B` on which `N` is invertible, every Drinfeld
   basis is conversely a naive `[Γ(N)]`-structure
   (`EllipticCurveGeom.IsDrinfeldBasis.isFiberwiseInjective`), giving the inverse morphism
   `[Γ(N)] ⟶ [Γ(N)]_naive` (`ModuliProblem.gammaToGammaNaive`) and the isomorphism
   `[Γ(N)] ≅ [Γ(N)]_naive` (`ModuliProblem.gammaIsoGammaNaive`). Over such a base, `[Γ(N)]`
   therefore inherits from `[Γ(N)]_naive` freeness of the `GL₂(ℤ/Nℤ)`-action over nonempty bases
   (`ModuliProblem.actsFreely_gammaAction`), rigidity for `N ≥ 3`
   (`ModuliProblem.isRigid_gamma`), and étaleness over `Ell/B`
   (`ModuliProblem.hasProperty_etale_gammaRelRepData`), making `[Γ(N)]` finite étale over
   `Ell/B` together with `ModuliProblem.hasProperty_isFinite_gammaRelRepData`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneToGammaOneNaive B N hN`: the morphism from
  Drinfeld to naive `[Γ₁(N)]`-structures over a base `B` on which `N` is invertible.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveToGammaOne B N hN`: the morphism
  `(P, Q) ↦ Q` from naive `[Γ(N)]`-structures to Drinfeld `[Γ₁(N)]`-structures over such a base.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveToGamma B N`: the morphism from naive to
  Drinfeld `[Γ(N)]`-structures over an arbitrary base `B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaToGammaNaive B N hN` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.gammaIsoGammaNaive B N hN`: the inverse morphism and
  isomorphism `[Γ(N)] ≅ [Γ(N)]_naive` over a base `B` on which `N` is invertible.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelEquiv_gammaOneToGammaOneNaive_app_apply`: the
  naive structure of a point `P` of exact order `N` sends `a` to `aP`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isIso_gammaOneToGammaOneNaive`: the comparison is an
  isomorphism.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveAction_hom_comp_gammaNaiveToGammaOne`: on the
  point `Q`, an upper triangular matrix acts by the diamond operator of its first diagonal entry.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneRepresentableBy`: `Y₁(N)` represents the
  Drinfeld problem for `N ≥ 4` invertible on the base.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_gammaOne`: where `N` is invertible on `B`,
  Drinfeld `[Γ₁(N)]`-structures are rigid for `N ≥ 4`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.etale_exactOrderScheme_hom`: where `N` is
  invertible on `S`, the exact-order scheme of an elliptic curve over `S` is étale over `S`
  (Katz–Mazur 3.7.1).
* `TauCeti.AlgebraicGeometry.ModuliProblem.etale_gammaOneRelRepData_rep_hom`: where `N` is
  invertible on the base of an object of `Ell/B`, the scheme representing `[Γ₁(N)]` over that object
  is étale over its base.
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaOneRelRepData`: where `N` is
  invertible on `B`, `[Γ₁(N)]` is étale over `Ell/B` (Katz–Mazur 3.7.1).
* `TauCeti.AlgebraicGeometry.ModuliProblem.actsFreely_gammaOneDiamond`: where `N` is invertible on
  `B`, the diamond operators act freely on `[Γ₁(N)]` over a nonempty base.
* `TauCeti.AlgebraicGeometry.ModuliProblem.finrank_gammaOne_rep_hom`: where `N` is invertible on
  `B`, `[Γ₁(N)]` has rank `J₂(N) = N² ∏_{p ∣ N} (1 - p⁻²)` over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveAction_hom_comp_gammaNaiveToGamma` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.gammaAction_hom_comp_gammaToGammaNaive`: the comparison
  morphisms between `[Γ(N)]` and `[Γ(N)]_naive` are `GL₂(ℤ/Nℤ)`-equivariant.
* `TauCeti.AlgebraicGeometry.ModuliProblem.actsFreely_gammaAction`: where `N` is
  invertible on `B`, `GL₂(ℤ/Nℤ)` acts freely on `[Γ(N)]` over a nonempty base.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_gamma`: where `N` is invertible on `B`,
  `[Γ(N)]` is rigid for `N ≥ 3` (Katz–Mazur 2.7.2).
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaRelRepData`: where `N` is
  invertible on `B`, `[Γ(N)]` is étale over `Ell/B` (Katz–Mazur 3.7.1).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.7.2 (rigidity for `N ≥ 3`),
  §3.1 (`[Γ(N)]`-structures), §3.2 (`[Γ₁(N)]`-structures), and §3.7 / 3.7.1 (comparison with
  naive level structures where `N` is invertible).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj

universe u

namespace TauCeti.AlgebraicGeometry

namespace ModuliProblem

variable {B : Scheme.{u}} {N : ℕ} [NeZero N]

/-! ### `[Γ₁(N)]` where `N` is invertible -/

variable (B N) in
/-- **Drinfeld `[Γ₁(N)]`-structures are naive where `N` is invertible.** Over a base `B` on which
`N` is invertible, the point `P` of exact order `N` of a `[Γ₁(N)]`-structure gives the naive
`[Γ₁(N)]`-structure `a ↦ aP`, injective on every fibre by
`EllipticCurveGeom.IsOfExactOrder.isFiberwiseInjective`. This is natural in the object of
`Ell/B`. -/
noncomputable def gammaOneToGammaOneNaive (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gammaOne B N ⟶ gammaOneNaive B N where
  app X := TypeCat.ofHom fun α ↦ (naiveLevelEquiv X.unop).symm
    ⟨(zmodMonoidHomEquiv N _).symm
        ⟨(gammaOneEquiv X.unop α).val, (gammaOneEquiv X.unop α).property.pow_eq_one⟩,
      EllipticCurveGeom.IsOfExactOrder.isFiberwiseInjective
        (by rw [zmodMonoidHomEquiv_symm_apply_ofAdd_one]
            exact (gammaOneEquiv X.unop α).property)
        fun s ↦ X.unop.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)⟩
  naturality X Y φ := by
    ext α
    apply (naiveLevelEquiv _).injective
    apply Subtype.ext
    apply (zmodMonoidHomEquiv N _).injective
    apply Subtype.ext
    simp only [op_unop, TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk, Equiv.apply_symm_apply, coe_zmodMonoidHomEquiv_apply]
    rw [← Quiver.Hom.op_unop φ, gammaOneEquiv_map, naiveLevelEquiv_map, Equiv.apply_symm_apply,
      MonoidHom.comp_apply, zmodMonoidHomEquiv_symm_apply_ofAdd_one]

variable {hN : ∀ b : B, (N : B.residueField b) ≠ 0}

/-- The naive `[Γ₁(N)]`-structure of a point `P` of exact order `N` sends `a` to `aP`. -/
@[simp]
theorem naiveLevelEquiv_gammaOneToGammaOneNaive_app_apply (X : EllObj B)
    (α : (gammaOne B N).obj (op X)) (a : ZMod N) :
    (naiveLevelEquiv X ((gammaOneToGammaOneNaive B N hN).app (op X) α)).val (.ofAdd a) =
      (gammaOneEquiv X α).val ^ a.val := by
  simp [gammaOneToGammaOneNaive]

/-- The naive level structure associated to a Drinfeld point sends `1` to that point,
including when `N = 1`. -/
theorem naiveLevelEquiv_gammaOneToGammaOneNaive_app_one (X : EllObj B)
    (α : (gammaOne B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaOneToGammaOneNaive B N hN).app (op X) α)).val (.ofAdd 1) =
      (gammaOneEquiv X α).val := by
  simp only [gammaOneToGammaOneNaive, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
    Equiv.apply_symm_apply]
  rw [zmodMonoidHomEquiv_symm_apply_ofAdd_one]

/-- Where `N` is invertible, the comparison from Drinfeld to naive `[Γ₁(N)]` is an
isomorphism of moduli problems. -/
instance isIso_gammaOneToGammaOneNaive : IsIso (gammaOneToGammaOneNaive B N hN) := by
  have (X : (EllObj B)ᵒᵖ) : IsIso ((gammaOneToGammaOneNaive B N hN).app X) := by
    apply (isIso_iff_bijective _).mpr
    refine ⟨?_, fun α ↦ ?_⟩
    · intro α β hαβ
      apply (gammaOneEquiv X.unop).injective
      apply Subtype.ext
      have := congrArg (fun γ ↦ (naiveLevelEquiv X.unop γ).val (.ofAdd 1)) hαβ
      rw [naiveLevelEquiv_gammaOneToGammaOneNaive_app_one,
        naiveLevelEquiv_gammaOneToGammaOneNaive_app_one] at this
      exact this
    let φ := (naiveLevelEquiv X.unop α).val
    have hφ := (naiveLevelEquiv X.unop α).property
    have hP := EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp hφ
    let β := (gammaOneEquiv X.unop).symm
      ⟨φ (.ofAdd 1), hP.isOfExactOrder fun s ↦
        X.unop.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)⟩
    refine ⟨β, ?_⟩
    apply (naiveLevelEquiv X.unop).injective
    apply Subtype.ext
    apply (zmodMonoidHomEquiv N _).injective
    apply Subtype.ext
    rw [coe_zmodMonoidHomEquiv_apply, coe_zmodMonoidHomEquiv_apply,
      naiveLevelEquiv_gammaOneToGammaOneNaive_app_one]
    dsimp only [β]
    rw [Equiv.apply_symm_apply]
  exact NatIso.isIso_of_isIso_app _

/-- The inverse comparison retains the point given by the image of `1` under the naive level
structure. -/
@[simp]
theorem gammaOneEquiv_inv_gammaOneToGammaOneNaive_app (X : EllObj B)
    (α : (gammaOneNaive B N).obj (op X)) :
    (gammaOneEquiv X (inv ((gammaOneToGammaOneNaive B N hN).app (op X)) α)).val =
      (naiveLevelEquiv X α).val (.ofAdd 1) := by
  have h : (gammaOneToGammaOneNaive B N hN).app (op X)
      ((inv (gammaOneToGammaOneNaive B N hN)).app (op X) α) = α := by
    exact congrArg (fun k : gammaOneNaive B N ⟶ gammaOneNaive B N ↦ k.app (op X) α)
      (IsIso.inv_hom_id (gammaOneToGammaOneNaive B N hN))
  have hp := congrArg (fun β ↦ (naiveLevelEquiv X β).val (Multiplicative.ofAdd 1)) h
  simpa only [NatIso.isIso_inv_app,
    naiveLevelEquiv_gammaOneToGammaOneNaive_app_one] using hp

variable (B N) in
/-- **The point projection `[Γ(N)] ⟶ [Γ₁(N)]`** to Drinfeld structures, where `N` is invertible: it
sends a basis `(P, Q)` of the `N`-torsion to the point `Q`, which has exact order `N`. -/
noncomputable def gammaNaiveToGammaOne (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gammaNaive B N ⟶ gammaOne B N :=
  gammaNaiveToGammaOneNaive B N ≫ inv (gammaOneToGammaOneNaive B N hN)

/-- The point projection to Drinfeld structures followed by the comparison with naive structures is
the point projection to naive structures. -/
@[reassoc (attr := simp)]
theorem gammaNaiveToGammaOne_comp_gammaOneToGammaOneNaive :
    gammaNaiveToGammaOne B N hN ≫ gammaOneToGammaOneNaive B N hN =
      gammaNaiveToGammaOneNaive B N := by
  simp [gammaNaiveToGammaOne]

/-- The Drinfeld point of exact order `N` of a basis `(P, Q)` is `Q`. -/
@[simp]
theorem gammaOneEquiv_gammaNaiveToGammaOne_app (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaOneEquiv X ((gammaNaiveToGammaOne B N hN).app (op X) α)).val =
      (naiveLevelEquiv X α).val (.ofAdd (0, 1)) := by
  simp [gammaNaiveToGammaOne]

/-- **An upper triangular matrix acts on `Q` by its first diagonal entry.** For
`g = !![a, b; 0, d]`, the second vector of the basis `(P, Q)ᵀ · g` is `aQ`, so on `[Γ₁(N)]` the
matrix `g` induces the diamond operator of `a`. -/
@[reassoc (attr := simp)]
theorem gammaNaiveAction_hom_comp_gammaNaiveToGammaOne (g : GL2Borel (ZMod N)) :
    (gammaNaiveAction B N (.op g)).asIso.hom ≫ gammaNaiveToGammaOne B N hN =
      gammaNaiveToGammaOne B N hN ≫ gammaOneDiamondHom (GL2Borel.diag g).1 := by
  refine gammaOne_hom_ext fun X α ↦ ?_
  have hg := GL2Borel.mem_iff.mp g.property
  have h : (.ofAdd (0, g.val 0 0) : Multiplicative (ZMod N × ZMod N)) =
      .ofAdd (0, 1) ^ ((g.val 0 0).cast : ℤ) := by
    simp [← ofAdd_zsmul]
  simp [Matrix.adjugate_fin_two, hg, h]

/-- For `N ≥ 4` invertible on `B`, the existing fine curve `Y₁(N)` also represents the
integral Drinfeld `[Γ₁(N)]` problem restricted to `B`. -/
noncomputable def gammaOneRepresentableBy (h4 : 4 ≤ N) :
    (gammaOne B N).RepresentableBy (EllObj.yOne B N) :=
  (gammaOneNaiveRepresentableBy h4).ofIso
    (asIso (gammaOneToGammaOneNaive B N hN)).symm

/-- The Drinfeld point classified by an arrow to `Y₁(N)` is the pullback of the universal
Tate point `(0, 0)`. -/
@[simp]
theorem gammaOneEquiv_gammaOneRepresentableBy_homEquiv (h4 : 4 ≤ N) {X : EllObj B}
    (k : X ⟶ EllObj.yOne B N) :
    (gammaOneEquiv X ((gammaOneRepresentableBy (hN := hN) h4).homEquiv k)).val =
      EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι B N).isPullback
        (k ≫ EllObj.yOneι B N).zero_total (EllObj.universalTatePoint B) := by
  -- `RepresentableBy.ofIso` composes the representing equivalence with the component
  -- of the isomorphism; the pinned Mathlib has no evaluation lemma for this construction.
  dsimp only [gammaOneRepresentableBy, Functor.RepresentableBy.ofIso, Equiv.trans_apply]
  simp only [Iso.toEquiv_fun, Iso.app_hom, Iso.symm_hom, asIso_inv, NatIso.isIso_inv_app,
    gammaOneEquiv_inv_gammaOneToGammaOneNaive_app]
  exact naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv h4 k

variable (B N) in
/-- **`[Γ₁(N)]` is rigid for `N ≥ 4` where `N` is invertible.** Over a base `B` on which `N` is
invertible, `[Γ₁(N)]` maps to the rigid naive problem `[Γ₁(N)]_naive`
(`ModuliProblem.isRigid_gammaOneNaive`). -/
theorem isRigid_gammaOne (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (hN4 : 4 ≤ N) :
    (gammaOne B N).IsRigid :=
  (isRigid_gammaOneNaive B N hN4).of_hom (gammaOneToGammaOneNaive B N hN)

omit [NeZero N] in
/-- **Where `N` is invertible, `(ℤ/Nℤ)ˣ` acts freely on `[Γ₁(N)]` by the diamond operators**: over a
nonempty base, `aP = P` for a point `P` of exact order `N` only if `a = 1`. -/
theorem actsFreely_gammaOneDiamond (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    ActsFreely (gammaOneDiamond B N) := by
  refine actsFreely_iff.mpr fun X ⟨x⟩ a α h ↦ ?_
  have : NeZero N := ⟨fun h ↦ hN (X.structureMap x) (by simp [h])⟩
  refine Units.ext <| Multiplicative.ofAdd.injective <|
    (naiveLevelEquiv X ((gammaOneToGammaOneNaive B N hN).app _ α)).property.injective ?_
  replace h := congrArg (fun α ↦ (gammaOneEquiv X α).val) h
  rw [gammaOneDiamond_asIso_hom, gammaOneEquiv_gammaOneDiamondHom_app, ZMod.cast_eq_val,
    zpow_natCast] at h
  exact (naiveLevelEquiv_gammaOneToGammaOneNaive_app_apply X α _).trans
    (h.trans (naiveLevelEquiv_gammaOneToGammaOneNaive_app_one X α).symm)

/-! ### `[Γ(N)]` and `[Γ(N)]_naive` -/

variable (B N) in
/-- **Naive `[Γ(N)]`-structures are Drinfeld bases over every base.** The morphism of moduli
problems `[Γ(N)]_naive ⟶ [Γ(N)]` over `Ell/B` sending a homomorphism `(ℤ/Nℤ)² →* E(S)` injective on
every fibre to the Drinfeld basis it defines
(`EllipticCurveGeom.IsFiberwiseInjective.isDrinfeldBasis`). No invertibility hypothesis on `N` is
needed. -/
noncomputable def gammaNaiveToGamma : gammaNaive B N ⟶ gamma B N where
  app X := TypeCat.ofHom fun α ↦ (gammaEquiv X.unop).symm
    ⟨(naiveLevelEquiv X.unop α).val, (naiveLevelEquiv X.unop α).property.isDrinfeldBasis⟩
  naturality X Y φ := by
    ext α
    apply (gammaEquiv _).injective
    apply Subtype.ext
    simp only [op_unop, TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk, Equiv.apply_symm_apply]
    rw [← Quiver.Hom.op_unop φ, gammaEquiv_map, naiveLevelEquiv_map, Equiv.apply_symm_apply]

/-- `gammaNaiveToGamma` preserves the underlying homomorphism `(ℤ/Nℤ)² →* E(S)`. -/
@[simp]
theorem gammaEquiv_gammaNaiveToGamma_app (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaEquiv X ((gammaNaiveToGamma B N).app (op X) α)).val = (naiveLevelEquiv X α).val := by
  simp [gammaNaiveToGamma]

/-- **Naive `[Γ(N)]`-structures form a subproblem of Drinfeld `[Γ(N)]`-structures** over every
base. -/
instance mono_gammaNaiveToGamma : Mono (gammaNaiveToGamma B N) := by
  have (X : (EllObj B)ᵒᵖ) : Mono ((gammaNaiveToGamma B N).app X) := by
    refine (mono_iff_injective _).mpr fun α β hαβ ↦ ?_
    apply (naiveLevelEquiv X.unop).injective
    apply Subtype.ext
    simpa [gammaNaiveToGamma] using congrArg (fun γ ↦ (gammaEquiv X.unop γ).val) hαβ
  exact NatTrans.mono_of_mono_app _

variable (B N) in
/-- **The comparison `[Γ(N)]_naive ⟶ [Γ(N)]` is `GL₂(ℤ/Nℤ)`-equivariant.** -/
@[reassoc (attr := simp)]
theorem gammaNaiveAction_hom_comp_gammaNaiveToGamma (g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ) :
    (gammaNaiveAction B N g).asIso.hom ≫ gammaNaiveToGamma B N =
      gammaNaiveToGamma B N ≫ (gammaAction B N g).asIso.hom := by
  ext X α a
  simp

variable (B N) in
/-- **Drinfeld `[Γ(N)]`-structures are naive where `N` is invertible** (Katz–Mazur, §3.7). Over a
base `B` on which `N` is invertible, every Drinfeld basis `(ℤ/Nℤ)² →* E(S)` is injective on every
fibre (`EllipticCurveGeom.IsDrinfeldBasis.isFiberwiseInjective`), defining a morphism of moduli
problems `[Γ(N)] ⟶ [Γ(N)]_naive` inverse to `gammaNaiveToGamma`. -/
noncomputable def gammaToGammaNaive (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gamma B N ⟶ gammaNaive B N where
  app X := TypeCat.ofHom fun α ↦ (naiveLevelEquiv X.unop).symm
    ⟨(gammaEquiv X.unop α).val, (gammaEquiv X.unop α).property.isFiberwiseInjective fun _ ↦
      X.unop.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)⟩
  naturality X Y φ := by
    ext α
    apply (naiveLevelEquiv _).injective
    apply Subtype.ext
    simp only [op_unop, TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk, Equiv.apply_symm_apply]
    rw [← Quiver.Hom.op_unop φ, naiveLevelEquiv_map, gammaEquiv_map, Equiv.apply_symm_apply]

/-- `gammaToGammaNaive` preserves the underlying homomorphism `(ℤ/Nℤ)² →* E(S)`. -/
@[simp]
theorem naiveLevelEquiv_gammaToGammaNaive_app (X : EllObj B) (α : (gamma B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaToGammaNaive B N hN).app (op X) α)).val = (gammaEquiv X α).val := by
  simp [gammaToGammaNaive]

/-- `gammaToGammaNaive` and `gammaNaiveToGamma` compose to the identity on `[Γ(N)]`. -/
@[reassoc (attr := simp)]
theorem gammaToGammaNaive_comp_gammaNaiveToGamma :
    gammaToGammaNaive B N hN ≫ gammaNaiveToGamma B N = 𝟙 (gamma B N) := by
  ext X α a
  simp

/-- `gammaNaiveToGamma` and `gammaToGammaNaive` compose to the identity on `[Γ(N)]_naive`. -/
@[reassoc (attr := simp)]
theorem gammaNaiveToGamma_comp_gammaToGammaNaive :
    gammaNaiveToGamma B N ≫ gammaToGammaNaive B N hN = 𝟙 (gammaNaive B N) := by
  ext X α a
  simp

variable (B N) in
/-- **Drinfeld and naive `[Γ(N)]`-structures coincide where `N` is invertible** (Katz–Mazur, §3.7):
over a base `B` on which `N` is invertible, `gammaToGammaNaive` and `gammaNaiveToGamma` are
mutually inverse isomorphisms between `[Γ(N)]` and `[Γ(N)]_naive`. -/
noncomputable def gammaIsoGammaNaive (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gamma B N ≅ gammaNaive B N where
  hom := gammaToGammaNaive B N hN
  inv := gammaNaiveToGamma B N
  hom_inv_id := gammaToGammaNaive_comp_gammaNaiveToGamma
  inv_hom_id := gammaNaiveToGamma_comp_gammaToGammaNaive

@[simp]
theorem gammaIsoGammaNaive_hom :
    (gammaIsoGammaNaive B N hN).hom = gammaToGammaNaive B N hN :=
  (rfl)

@[simp]
theorem gammaIsoGammaNaive_inv :
    (gammaIsoGammaNaive B N hN).inv = gammaNaiveToGamma B N :=
  (rfl)

/-- Where `N` is invertible on `B`, `gammaToGammaNaive` is an isomorphism. -/
instance isIso_gammaToGammaNaive : IsIso (gammaToGammaNaive B N hN) :=
  (gammaIsoGammaNaive B N hN).isIso_hom

/-- Where `N` is invertible on `B`, `gammaNaiveToGamma` is an isomorphism. -/
theorem isIso_gammaNaiveToGamma (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    IsIso (gammaNaiveToGamma B N) :=
  (gammaIsoGammaNaive B N hN).isIso_inv

/-- **The comparison `[Γ(N)] ⟶ [Γ(N)]_naive` is `GL₂(ℤ/Nℤ)`-equivariant.** -/
@[reassoc (attr := simp)]
theorem gammaAction_hom_comp_gammaToGammaNaive (g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ) :
    (gammaAction B N g).asIso.hom ≫ gammaToGammaNaive B N hN =
      gammaToGammaNaive B N hN ≫ (gammaNaiveAction B N g).asIso.hom := by
  ext X α a
  simp

/-- **Where `N` is invertible, `GL₂(ℤ/Nℤ)` acts freely on `[Γ(N)]` over a nonempty base.** -/
theorem actsFreely_gammaAction (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    ActsFreely (gammaAction B N) :=
  .of_hom (gammaToGammaNaive B N hN) gammaAction_hom_comp_gammaToGammaNaive
    actsFreely_gammaNaiveAction

variable (B N) in
/-- **`[Γ(N)]` is rigid for `N ≥ 3` where `N` is invertible** (Katz–Mazur, 2.7.2). Over a base `B`
on which `N` is invertible, `[Γ(N)]` is isomorphic to the rigid naive problem `[Γ(N)]_naive`
(`ModuliProblem.isRigid_gammaNaive`). -/
theorem isRigid_gamma (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (hN3 : 3 ≤ N) :
    (gamma B N).IsRigid :=
  (isRigid_gammaNaive B N hN3).of_hom (gammaToGammaNaive B N hN)

variable (B N) in
/-- **The moduli problem `[Γ(N)]` is étale over `Ell/B` when `N` is invertible on `B`**
(Katz–Mazur, 3.7.1): where `N` is invertible on `B`, `[Γ(N)]` is isomorphic to `[Γ(N)]_naive`,
whose representing schemes are étale over their bases. Together with
`ModuliProblem.hasProperty_isFinite_gammaRelRepData`, this makes `[Γ(N)]` finite étale over
`Ell/B`. -/
theorem hasProperty_etale_gammaRelRepData (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaRelRepData B N).HasProperty @Etale := by
  exact ((gammaRelRepData B N).hasProperty_iff_of_iso gammaNaiveRelRepData
    (gammaIsoGammaNaive B N hN) @Etale).mpr hasProperty_etale_gammaNaiveRelRepData

end ModuliProblem

/-! ### Étaleness of `[Γ₁(N)]` where `N` is invertible -/

namespace EllipticCurveGeom

/-- **The exact-order scheme is étale where `N` is invertible** (Katz–Mazur, 3.7.1). If `N` is
invertible in every residue field of `S`, the scheme `E.exactOrderScheme N` of points of exact order
`N` of an elliptic curve `E/S` is étale over `S`: there it represents the same functor as the open
naive locus of the étale `N`-torsion `E[N]`. Since `[Γ₁(N)]` is represented over each object of
`Ell/B` by its exact-order scheme (`ModuliProblem.gammaOneRelRepData_rep`), this is the étaleness
of `[Γ₁(N)]` over every object `E/S` on whose base `N` is invertible, whatever `B` is. -/
theorem etale_exactOrderScheme_hom {S : Scheme.{u}} (E : EllipticCurveGeom S) (N : ℕ)
    (hN : ∀ s : S, (N : S.residueField s) ≠ 0) : Etale (E.exactOrderScheme N).hom := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s⟩⟩
  · -- over the empty scheme the exact-order scheme is empty, and so open in its base
    have : IsEmpty (E.exactOrderScheme N).left := Function.isEmpty (E.exactOrderScheme N).hom
    infer_instance
  · have : NeZero N := ⟨fun h ↦ hN s (by simp [h])⟩
    -- over `Ell/S`, the exact-order scheme of `E` is the representing scheme of `[Γ₁(N)]` at
    -- the object `(E/S)`, and `[Γ₁(N)]` is isomorphic to the étale naive problem
    have h := (ModuliProblem.RelRepData.hasProperty_iff _).mp
      (((ModuliProblem.gammaOneRelRepData S N).hasProperty_iff_of_iso
        ModuliProblem.gammaOneNaiveRelRepData
        (asIso (ModuliProblem.gammaOneToGammaOneNaive S N hN)) @Etale).mpr
        (ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData hN)) ⟨S, 𝟙 S, E⟩
    rwa [ModuliProblem.gammaOneRelRepData_rep] at h

end EllipticCurveGeom

namespace ModuliProblem

variable {B : Scheme.{u}}

/-- The scheme representing `[Γ₁(N)]`-structures on base changes of an object `X` of `Ell/B` is
étale over the base of `X` when `N` is invertible on that base. The level need not be invertible
on `B`. -/
theorem etale_gammaOneRelRepData_rep_hom {N : ℕ} (X : EllObj B)
    (hN : ∀ x : X.base, (N : X.base.residueField x) ≠ 0) :
    Etale ((gammaOneRelRepData B N).rep X).hom := by
  rw [gammaOneRelRepData_rep]
  exact X.curve.etale_exactOrderScheme_hom N hN

variable (B) in
/-- **The moduli problem `[Γ₁(N)]` is étale over `Ell/B` when `N` is invertible on `B`**
(Katz–Mazur, 3.7.1): every representing scheme, the exact-order scheme of an elliptic curve `E/S`
over `B`, is étale over `S` (`EllipticCurveGeom.etale_exactOrderScheme_hom`). Together with
`ModuliProblem.hasProperty_isFinite_gammaOneRelRepData`, this makes `[Γ₁(N)]` finite étale over
`Ell/B`. -/
theorem hasProperty_etale_gammaOneRelRepData (N : ℕ) (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaOneRelRepData B N).HasProperty @Etale :=
  (RelRepData.hasProperty_iff _).mpr fun X ↦ etale_gammaOneRelRepData_rep_hom X fun _ ↦
    X.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)

/-- **The rank of `[Γ₁(N)]`.** Where `N` is invertible on `B`, every scheme representing `[Γ₁(N)]`
over an object `(E/S)` of `Ell/B` has rank `J₂(N) = N² ∏_{p ∣ N} (1 - p⁻²)` over `S`, the number of
points of exact order `N` in each geometric fibre. -/
theorem finrank_gammaOne_rep_hom (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (D : (gammaOne B N).RelRepData) (X : EllObj B) (s : X.base) :
    ((D.rep X).hom.finrank s : ℤ) = ArithmeticFunction.jordanTotient 2 N := by
  have : NeZero N := ⟨fun h ↦ hN (X.structureMap s) (by simp [h])⟩
  refine D.finrank_rep_hom_eq
    ((D.hasProperty_congr _ _).mpr (hasProperty_isFinite_gammaOneRelRepData B N))
    ((D.hasProperty_congr _ _).mpr (hasProperty_etale_gammaOneRelRepData B N hN))
    (fun {K} _ _ b E ↦ ?_) X s
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  rw [Nat.card_congr (gammaOneEquiv _)]
  exact E.natCard_isOfExactOrder <| (Spec.natCast_residueField_ne_zero_iff p).mp
    (b.natCast_residueField_ne_zero_iff.mpr (hN _))

end ModuliProblem

end TauCeti.AlgebraicGeometry
