/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Hurewicz

/-!
# The fundamental class of the Riemann sphere and the standard sphere

The second homology `H₂(OnePoint ℂ; ℤ)` of the Riemann sphere has two distinguished generators:
the fundamental class `[S²]` of the orientation of its complex structure
(`TauCeti.complexFundamentalClass`), and the Hurewicz class of the standard sphere
`TauCeti.riemannSphereSquare` (`TauCeti.zmultiples_hurewiczIntHom_riemannSphereSquare`). The first
is the class with which the classes of maps from compact Riemann surfaces, such as the class
`TauCeti.normalizationClass` of a stable map, are formed; the second is the class on which areas
and first Chern numbers of spheres are computed through `π₂`. This file shows that they agree up
to sign: read with integer coefficients, `[S²]` is the Hurewicz class of the standard sphere or its
negative (`TauCeti.uliftIntIso_complexFundamentalClass_eq_or_eq_neg`). Indeed the Hurewicz
class generates `H₂(OnePoint ℂ; ℤ) ≅ ℤ`, and so does `[S²]`
(`TauCeti.HomologicalOrientation.fundamentalClassEquiv`), and two generators of `ℤ` differ by a
unit.

Pushing forward along a continuous map `v : OnePoint ℂ → X`, the class `v_*[S²]` of `v` with its
complex orientation is then `ε` times the Hurewicz class of the sphere `v_*[riemannSphereSquare]`
in `π₂(X, v ∞)`, for one sign `ε = ±1` that depends neither on `X` nor on `v`
(`TauCeti.exists_uliftIntIso_mapFundamentalClass_eq_zsmul`). Every statement that is invariant
under a global change of sign, such as an equality of two sums of such classes, can therefore be
moved between the two descriptions without determining `ε`; this is how the areas of the components
of a genus-zero stable map are read off its class.

Determining `ε` amounts to comparing, at one point of the open square, the local orientation of the
cube used by the Hurewicz map with the complex orientation of `ℂ`; this local degree computation is
not done here.

## Main results

* `TauCeti.uliftIntIso_complexFundamentalClass_eq_or_eq_neg`: the fundamental class of the
  Riemann sphere is `±` the Hurewicz class of the standard sphere.
* `TauCeti.exists_uliftIntIso_mapFundamentalClass_eq_zsmul`: for a universal sign `ε`, the class
  `v_*[S²]` of every map `v` of the Riemann sphere is `ε` times its Hurewicz class.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3 (fundamental classes of closed orientable
  manifolds) and Section 4.2 (the Hurewicz map).
-/

public section

open CategoryTheory AlgebraicTopology HomotopyGroup OnePoint
open scoped Topology Topology.Homotopy

namespace TauCeti

/-- **The fundamental class of the Riemann sphere is the Hurewicz class of the standard sphere, up
to sign.** Read with integer coefficients, the fundamental class `[S²]` of the complex orientation
of `OnePoint ℂ` is either the Hurewicz class of the standard sphere `TauCeti.riemannSphereSquare`
or its negative. -/
theorem uliftIntIso_complexFundamentalClass_eq_or_eq_neg :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
        (TopCat.of (OnePoint ℂ))).hom (complexFundamentalClass (OnePoint ℂ)) =
        hurewiczIntHom (OnePoint ℂ) ∞ 1
          (Additive.ofMul (⟦riemannSphereSquare⟧ : π_ 2 (OnePoint ℂ) ∞)) ∨
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
        (TopCat.of (OnePoint ℂ))).hom (complexFundamentalClass (OnePoint ℂ)) =
        -hurewiczIntHom (OnePoint ℂ) ∞ 1
          (Additive.ofMul (⟦riemannSphereSquare⟧ : π_ 2 (OnePoint ℂ) ∞)) := by
  let Φ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).mapIso uliftIntIso).app
    (TopCat.of (OnePoint ℂ))
  let o := complexHomologicalOrientation (OnePoint ℂ)
  -- The image of the fundamental class is a multiple `k • h` of the generator `h`, and the class
  -- `Φ⁻¹ h` is a multiple `d • [S²]` of the fundamental class.
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
    (zmultiples_hurewiczIntHom_riemannSphereSquare ▸ AddSubgroup.mem_top (Φ.hom.hom
      (complexFundamentalClass (OnePoint ℂ))))
  obtain ⟨d, hd⟩ := o.exists_eq_zsmul_fundamentalClass Complex.finrank_real_complex
    (Φ.inv.hom (hurewiczIntHom (OnePoint ℂ) ∞ 1
      (Additive.ofMul (⟦riemannSphereSquare⟧ : π_ 2 (OnePoint ℂ) ∞))))
  -- So `[S²] = (k * d) • [S²]`, and `k * d = 1` since `[S²]` generates freely.
  have hkd : k * d = 1 := by
    refine (o.fundamentalClassEquiv Complex.finrank_real_complex).injective ?_
    rw [HomologicalOrientation.fundamentalClassEquiv_apply,
      HomologicalOrientation.fundamentalClassEquiv_apply, one_smul, mul_smul, ← hd]
    exact (map_zsmul Φ.inv.hom k _).symm.trans
      ((congrArg Φ.inv.hom hk).trans ((Φ.hom_inv_id_apply _).trans complexFundamentalClass_def))
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hkd with rfl | rfl
  · exact Or.inl (hk.symm.trans (one_smul _ _))
  · exact Or.inr (hk.symm.trans (neg_one_zsmul _))

/-- **The class of a map of the Riemann sphere is its Hurewicz class, up to a universal sign.**
There is a sign `ε = ±1` such that for every continuous map `v : OnePoint ℂ → X`, the class
`v_*[S²]` of `v` for the complex orientation of the Riemann sphere, read with integer coefficients,
is `ε` times the Hurewicz class of the sphere `v_*[riemannSphereSquare] ∈ π₂(X, v ∞)`. -/
theorem exists_uliftIntIso_mapFundamentalClass_eq_zsmul :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ {X : Type} [TopologicalSpace X] (v : C(OnePoint ℂ, X)),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app (TopCat.of X)).hom
          ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
            Complex.finrank_real_complex v) =
        ε • hurewiczIntHom X (v ∞) 1
          (Additive.ofMul (map v rfl (⟦riemannSphereSquare⟧ : π_ 2 (OnePoint ℂ) ∞))) := by
  -- Pushing forward along `v` commutes with the change of coefficients.
  have hnat {X : Type} [TopologicalSpace X] (v : C(OnePoint ℂ, X)) :
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app (TopCat.of X)).hom
          ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
            Complex.finrank_real_complex v) =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom v)).hom ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
            uliftIntIso.hom).app (TopCat.of (OnePoint ℂ))).hom
              (complexFundamentalClass (OnePoint ℂ))) := by
    have h := congrArg (fun φ ↦ φ.hom (complexFundamentalClass (OnePoint ℂ)))
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).naturality
        (TopCat.ofHom v))
    simp only [ModuleCat.hom_comp] at h
    rw [HomologicalOrientation.mapFundamentalClass_def, ← complexFundamentalClass_def]
    exact h
  rcases uliftIntIso_complexFundamentalClass_eq_or_eq_neg with h | h
  · refine ⟨1, Or.inl rfl, fun v ↦ ?_⟩
    rw [hnat, h, one_smul]
    exact (hurewiczIntHom_map v rfl _).symm
  · refine ⟨-1, Or.inr rfl, fun v ↦ ?_⟩
    rw [hnat, h, map_neg, neg_one_zsmul]
    exact congrArg Neg.neg (hurewiczIntHom_map v rfl _).symm

end TauCeti
