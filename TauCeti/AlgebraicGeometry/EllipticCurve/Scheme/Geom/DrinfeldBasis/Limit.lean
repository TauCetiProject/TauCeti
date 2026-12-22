/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Points
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.DrinfeldBasis.Locus
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Limits.ClosedImmersion

/-!
# Spreading out Drinfeld bases

Let `S = lim Dⱼ` be the limit of a cofiltered diagram of quasi-compact quasi-separated schemes with
affine transition maps, and let `E` be an elliptic curve over a member `Dᵢ`. This file spreads out
homomorphisms `(ℤ/Nℤ)² →* E_S(S)` and Drinfeld bases of `E_S[N]`, the `[Γ(N)]`-structures of Katz
and Mazur, from `S` to some member `Dⱼ`.

* Every homomorphism `(ℤ/Nℤ)² →* E_S(S)` is the base change of a homomorphism
  `(ℤ/Nℤ)² →* E_{Dⱼ}(Dⱼ)`, for some `j ⟶ i`
  (`EllipticCurveGeom.exists_pointsPullback_baseChangeMap_comp_eq`). Such a homomorphism is a pair
  of points of `E[N]` (`EllipticCurveGeom.existsUnique_comp_torsionPairHom`), that is a point of the
  scheme `E[N] ×_{Dᵢ} E[N]`, which is locally of finite presentation over `Dᵢ`; this point spreads
  out (Stacks 01ZC).
* If the base change to `S` of a homomorphism `φ : (ℤ/Nℤ)² →* E(Dᵢ)` is a Drinfeld basis, then so
  is its base change to some `Dⱼ`
  (`EllipticCurveGeom.exists_isDrinfeldBasis_pointsPullback_baseChange`).
  Being a Drinfeld basis is the scheme-theoretic equality of the divisor `∑_a [φ a]` with `E[N]`,
  not a condition on points. Both are finite locally free over `Dᵢ`, so the equality of their
  inverse images spreads out (`CategoryTheory.Limits.IsLimit.exists_comap_eq_comap`).
* Combining the two, every Drinfeld basis of `E_S[N]` is the base change of a Drinfeld basis of
  `E_{Dⱼ}[N]`, for some `j ⟶ i`
  (`EllipticCurveGeom.exists_isDrinfeldBasis_pointsPullback_baseChangeMap_comp_eq`).

No hypothesis is placed on `N` beyond `N ≠ 0`, nor on the schemes `Dⱼ` beyond the limit setting:
`N` need not be invertible, and the bases may be nonreduced.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_pointsPullback_baseChangeMap_comp_eq`:
  homomorphisms `(ℤ/Nℤ)² →* E_S(S)` spread out along cofiltered limits.
* `EllipticCurveGeom.exists_isDrinfeldBasis_pointsPullback_baseChange`: being a Drinfeld basis
  spreads out along cofiltered limits.
* `EllipticCurveGeom.exists_isDrinfeldBasis_pointsPullback_baseChangeMap_comp_eq`: Drinfeld bases
  spread out along cofiltered limits.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Troisième partie, §8.
* The Stacks Project, [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC).
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §3.1 (`[Γ(N)]`-structures).
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
  [∀ i, QuasiSeparatedSpace (D.obj i)] {c : Cone D} (hc : IsLimit c) {i : I}
  (E : EllipticCurveGeom (D.obj i)) (N : ℕ) [NeZero N]

include hc in
/-- **Spreading out homomorphisms `(ℤ/Nℤ)² →* E(S)`.** Let `S = lim Dⱼ` be a cofiltered limit of
quasi-compact quasi-separated schemes with affine transition maps, and let `E` be an elliptic curve
over a member `Dᵢ`. Every homomorphism `(ℤ/Nℤ)² →* E_S(S)` to the group of `S`-points of the base
change `E_S` of `E` is, for some `j ⟶ i`, the base change of a homomorphism
`(ℤ/Nℤ)² →* E_{Dⱼ}(Dⱼ)`. -/
theorem exists_pointsPullback_baseChangeMap_comp_eq
    (φ : Multiplicative (ZMod N × ZMod N) →*
      (𝟙_ (Over c.pt) ⟶ Over.mk (E.baseChange (c.π.app i)).structureMap)) :
    ∃ (j : I) (g : j ⟶ i) (ψ : Multiplicative (ZMod N × ZMod N) →*
        (𝟙_ (Over (D.obj j)) ⟶ Over.mk (E.baseChange (D.map g)).structureMap)),
      (pointsPullback (E.isPullback_baseChangeMap (c.π.app j) (c.w g))
        (E.zero_baseChangeMap _ _)).comp ψ = φ := by
  -- `φ` is a homomorphism to the points of `E` with values in `S`, given by a point `z` of
  -- `W = E[N] ×_{Dᵢ} E[N]` with values in `S`.
  let W := (E.torsion N).X ⊗ (E.torsion N).X
  obtain ⟨z, hz, -⟩ := E.existsUnique_comp_torsionPairHom N
    ((pointsBaseChangeEquiv (E.isPullback_baseChange (c.π.app i)) (by simp)).toMonoidHom.comp φ)
  have : LocallyOfFinitePresentation W.hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  -- The point `z` spreads out to a point `b` of `W` with values in some `Dⱼ`.
  obtain ⟨j, g, b, hb, hb'⟩ :=
    hc.exists_π_app_comp_eq_of_locallyOfFinitePresentation W.hom z.left (Over.w z)
  let w : Over.mk (D.map g) ⟶ W := Over.homMk b hb'
  refine ⟨j, g, (pointsBaseChangeEquiv (E.isPullback_baseChange (D.map g))
    (by simp)).symm.toMonoidHom.comp
      { toFun a := w ≫ E.torsionPairHom N a
        map_one' := by rw [map_one, MonObj.comp_one]
        map_mul' a b := by rw [map_mul, MonObj.comp_mul] }, ?_⟩
  refine MonoidHom.ext fun a ↦ ?_
  refine ((eq_pointsPullback_iff _ _).mpr ?_).symm
  apply (E.isPullback_baseChange (D.map g)).hom_ext
  · have := congrArg CommaMorphism.left (hz a)
    simp only [Over.comp_left, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      pointsBaseChangeEquiv_left] at this
    rw [Category.assoc, Category.assoc, E.baseChangeMap_baseChangeIso_hom_assoc,
      pullback.mapSnd_fst, ← this, ← hb]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk,
      pointsBaseChangeEquiv_symm_apply_left_comp, Over.comp_left, w, Over.homMk_left,
      Category.assoc]
  · simp

include hc in
/-- **Spreading out Drinfeld bases**, the property. Let `S = lim Dⱼ` be a cofiltered limit of
quasi-compact quasi-separated schemes with affine transition maps, let `E` be an elliptic curve over
a member `Dᵢ`, and let `φ : (ℤ/Nℤ)² →* E(Dᵢ)` be a homomorphism. If the base change of `φ` to `S`
is a Drinfeld basis of `E_S[N]`, then its base change to `Dⱼ` is a Drinfeld basis of
`E_{Dⱼ}[N]`, for some `j ⟶ i`. -/
theorem exists_isDrinfeldBasis_pointsPullback_baseChange
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over (D.obj i)) ⟶ Over.mk E.structureMap))
    (h : (E.baseChange (c.π.app i)).IsDrinfeldBasis N
      ((pointsPullback (E.isPullback_baseChange _) (by simp)).comp φ)) :
    ∃ (j : I) (g : j ⟶ i), (E.baseChange (D.map g)).IsDrinfeldBasis N
      ((pointsPullback (E.isPullback_baseChange _) (by simp)).comp φ) := by
  -- After base change along `t`, being a Drinfeld basis is the equality of the inverse images of
  -- `∑_a [φ a]` and `E[N]` in `E ×_{Dᵢ} T`.
  have key {T : Scheme.{u}} (t : T ⟶ D.obj i) :
      (E.baseChange t).IsDrinfeldBasis N
          ((pointsPullback (E.isPullback_baseChange t) (by simp)).comp φ) ↔
        (E.pointsDivisor φ).comap (pullback.fst E.structureMap t) =
          (E.torsionι N).left.ker.comap (pullback.fst E.structureMap t) := by
    rw [isDrinfeldBasis_iff, ← ker_torsionι_left, MonoidHom.coe_comp, pointsDivisor_pointsPullback,
      ker_torsionι_left_of_isPullback _ (E.isPullback_baseChange t) (by simp),
      Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_inj_of_isIso]
  obtain ⟨j, g, hg⟩ := hc.exists_comap_eq_comap E.structureMap ((key _).mp h)
  exact ⟨j, g, (key _).mpr hg⟩

include hc in
/-- **Spreading out Drinfeld bases**, that is, `[Γ(N)]`-structures. Let `S = lim Dⱼ` be a cofiltered
limit of quasi-compact quasi-separated schemes with affine transition maps, and let `E` be an
elliptic curve over a member `Dᵢ`. Every Drinfeld basis `(ℤ/Nℤ)² →* E_S(S)` of the `N`-torsion of
the base change `E_S` of `E` is, for some `j ⟶ i`, the base change of a Drinfeld basis
`(ℤ/Nℤ)² →* E_{Dⱼ}(Dⱼ)` of the `N`-torsion of the base change `E_{Dⱼ}`. -/
theorem exists_isDrinfeldBasis_pointsPullback_baseChangeMap_comp_eq
    {φ : Multiplicative (ZMod N × ZMod N) →*
      (𝟙_ (Over c.pt) ⟶ Over.mk (E.baseChange (c.π.app i)).structureMap)}
    (h : (E.baseChange (c.π.app i)).IsDrinfeldBasis N φ) :
    ∃ (j : I) (g : j ⟶ i) (ψ : Multiplicative (ZMod N × ZMod N) →*
        (𝟙_ (Over (D.obj j)) ⟶ Over.mk (E.baseChange (D.map g)).structureMap)),
      (E.baseChange (D.map g)).IsDrinfeldBasis N ψ ∧
        (pointsPullback (E.isPullback_baseChangeMap (c.π.app j) (c.w g))
          (E.zero_baseChangeMap _ _)).comp ψ = φ := by
  obtain ⟨j, g, ψ, rfl⟩ := E.exists_pointsPullback_baseChangeMap_comp_eq hc N φ
  -- Whether a base change of `ψ` is a Drinfeld basis depends only on the morphism of bases.
  rw [isDrinfeldBasis_pointsPullback_iff, ← isDrinfeldBasis_pointsPullback_iff
    ((E.baseChange (D.map g)).isPullback_baseChange _) (by simp)] at h
  obtain ⟨k, l, hl⟩ :=
    (E.baseChange (D.map g)).exists_isDrinfeldBasis_pointsPullback_baseChange hc N ψ h
  have hlg : D.map l ≫ D.map g = D.map (l ≫ g) := (D.map_comp l g).symm
  refine ⟨k, l ≫ g,
    (pointsPullback (E.isPullback_baseChangeMap _ hlg) (E.zero_baseChangeMap _ _)).comp ψ, ?_, ?_⟩
  · rwa [isDrinfeldBasis_pointsPullback_iff, ← isDrinfeldBasis_pointsPullback_iff
      ((E.baseChange (D.map g)).isPullback_baseChange _) (by simp)]
  · have hcomp : E.baseChangeMap (c.π.app k) (c.w (l ≫ g)) ≫ E.baseChangeMap (D.map l) hlg =
        E.baseChangeMap (c.π.app j) (c.w g) := by
      rw [baseChangeMap_comp]
      congr 1
      exact c.w l
    refine MonoidHom.ext fun a ↦ ?_
    simp only [MonoidHom.coe_comp, Function.comp_apply]
    rw [eq_pointsPullback_iff, ← hcomp, pointsPullback_left_comp_assoc, pointsPullback_left_comp,
      c.w_assoc]

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
