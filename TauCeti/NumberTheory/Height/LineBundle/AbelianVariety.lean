/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
public import TauCeti.NumberTheory.Height.LineBundle.WeilHeight
import TauCeti.AlgebraicGeometry.AbelianVariety.PullbackMulBy

/-!
# Weil heights on the points of an abelian variety

Let `K` be a generalized global field, `Ω` an algebraic extension of `K`, and `A` an abelian variety
over `K`. Abelian varieties are projective, so every line-bundle class on `A` has a Weil height, a
function on the points of `A` with values in `Ω` modulo bounded functions. This file states the
Weil height on the group `A(Ω)` (`TauCeti.AlgebraicGeometry.AbelianVariety.weilHeight`) and computes
its behaviour under multiplication by integers. By the theorem of the cube, up to a bounded
function,

* `h_c(n P) = n² h_c(P)` if `c` is symmetric, that is `[-1]^* c = c`
  (`TauCeti.AlgebraicGeometry.AbelianVariety.pullback_zsmul_weilHeight_of_symmetric`);
* `h_c(n P) = n h_c(P)` if `c` is antisymmetric, that is `[-1]^* c = c⁻¹`
  (`TauCeti.AlgebraicGeometry.AbelianVariety.pullback_zsmul_weilHeight_of_antisymmetric`).

The Weil height on `A(Ω)` is compatible with extension of `Ω`
(`TauCeti.AlgebraicGeometry.AbelianVariety.pullback_map_weilHeight`), and a finite extension
`K' / K` of the base field multiplies it by `[K' : K]`
(`TauCeti.AlgebraicGeometry.AbelianVariety.weilHeight_pullback_baseChangeπ`).

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §9.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] [Height.GeneralizedGlobalField K]
  (A : AbelianVariety K) {B : AbelianVariety K} (Ω : Type u) [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

/-- **The Weil height on the points of an abelian variety**: the homomorphism from the group of
line-bundle classes on `A`, written additively, to the real functions on the group `A(Ω)` modulo
bounded functions. It is `TauCeti.AlgebraicGeometry.weilHeight` for the projective scheme `A`. -/
noncomputable def weilHeight :
    Additive (LineBundleClass A.toScheme) →+ HeightClass (A.Points Ω) :=
  haveI := A.isProjectiveOver
  (HeightClass.pullback (Points.schemePointsEquiv A Ω)).toAddMonoidHom.comp
    (TauCeti.AlgebraicGeometry.weilHeight K Ω)

/-- The Weil height on the group `A(Ω)` is the Weil height of the projective scheme `A`, read along
the bijection `TauCeti.AlgebraicGeometry.AbelianVariety.Points.schemePointsEquiv` from `A(Ω)` to the
points of the scheme `A` over `K` with values in `Ω`. -/
theorem weilHeight_apply (c : Additive (LineBundleClass A.toScheme)) :
    haveI := A.isProjectiveOver
    A.weilHeight Ω c =
      HeightClass.pullback (Points.schemePointsEquiv A Ω)
        (TauCeti.AlgebraicGeometry.weilHeight K Ω c) :=
  (rfl)

/-- If the finitely many global sections `s i` of `L` have no common zero, then the Weil height of
`L` is the class of the height for the `s i`. -/
theorem weilHeight_mk {J : Type*} [Finite J] (L : InvertibleSheaf A.toScheme) {s : J → Γ(L.obj, ⊤)}
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    A.weilHeight Ω (.ofMul (.mk L)) =
      HeightClass.mk fun P : A.Points Ω ↦ L.sectionsHeight K s P.toMul.left := by
  have := A.isProjectiveOver
  rw [weilHeight_apply, TauCeti.AlgebraicGeometry.weilHeight_mk K Ω L hs, HeightClass.pullback_mk]
  simp only [Function.comp_def, Points.schemePointsEquiv_apply_val]

variable {A}

/-- **Functoriality of the Weil height.** For a morphism `f : A ⟶ B` of schemes over `K`, not
necessarily a homomorphism, the Weil height of `f^* c` is the Weil height of `c` composed with the
map `A(Ω) → B(Ω)` defined by `f`. -/
theorem weilHeight_pullback_left (f : A.toOver ⟶ B.toOver) (c : LineBundleClass B.toScheme) :
    A.weilHeight Ω (.ofMul (LineBundleClass.pullback f.left c)) =
      HeightClass.pullback (fun P : A.Points Ω ↦ (.ofMul (P.toMul ≫ f) : B.Points Ω))
        (B.weilHeight Ω (.ofMul c)) := by
  have := A.isProjectiveOver
  have := B.isProjectiveOver
  have : f.left.IsOver (Spec (.of K)) := ⟨Over.w f⟩
  rw [weilHeight_apply, weilHeight_apply,
    TauCeti.AlgebraicGeometry.weilHeight_pullback K Ω f.left c, ← LinearMap.comp_apply,
    ← HeightClass.pullback_comp, ← LinearMap.comp_apply, ← HeightClass.pullback_comp]
  congr 2
  funext P
  refine Subtype.ext ?_
  simp only [Function.comp_apply, SchemePointTopology.map_val, Points.schemePointsEquiv_apply_val,
    toMul_ofMul, Over.comp_left]

/-- For a homomorphism `φ : A ⟶ B` of abelian varieties, the Weil height of `φ^* c` is the Weil
height of `c` composed with the homomorphism `A(Ω) → B(Ω)` defined by `φ`. -/
theorem weilHeight_pullback_toSchemeHom (φ : A ⟶ B) (c : LineBundleClass B.toScheme) :
    A.weilHeight Ω (.ofMul (LineBundleClass.pullback (Hom.toSchemeHom φ) c)) =
      HeightClass.pullback (Points.mapHom Ω φ) (B.weilHeight Ω (.ofMul c)) := by
  rw [Hom.toSchemeHom, weilHeight_pullback_left]
  congr 2
  funext P
  exact Additive.toMul.injective (Points.toMul_mapHom φ P).symm

/-- **Extension of the field of values.** The Weil height on `A(Ω)` is the restriction of the Weil
height on `A(Ω')` along the map `A(Ω) → A(Ω')` of a homomorphism `f : Ω → Ω'` of algebraic
extensions of `K`. -/
theorem pullback_map_weilHeight {Ω' : Type u} [Field Ω'] [Algebra K Ω'] [Algebra.IsAlgebraic K Ω']
    (f : Ω →ₐ[K] Ω') (c : Additive (LineBundleClass A.toScheme)) :
    HeightClass.pullback (Points.map f) (A.weilHeight Ω' c) = A.weilHeight Ω c := by
  have := A.isProjectiveOver
  have h : Points.schemePointsEquiv A Ω' ∘ Points.map f =
      SchemePointTopology.mapAlgHom f ∘ Points.schemePointsEquiv A Ω := by
    funext P
    refine Subtype.ext ?_
    simp only [Function.comp_apply, SchemePointTopology.mapAlgHom_val,
      Points.schemePointsEquiv_apply_val, Points.toMul_map_left]
  rw [weilHeight_apply, weilHeight_apply, ← pullback_mapAlgHom_weilHeight K Ω f c,
    ← LinearMap.comp_apply, ← HeightClass.pullback_comp, h, HeightClass.pullback_comp,
    LinearMap.comp_apply]

/-- **Change of the base field.** Let `K'` be a finite extension of `K` inside `Ω`, with the places
extended from `K`. Under the identification `A_{K'}(Ω) = A(Ω)`, the Weil height relative to `K'` of
the base change of `c` to `A_{K'}` is `[K' : K]` times the Weil height of `c` relative to `K`. -/
theorem weilHeight_pullback_baseChangeπ (K' : Type u) [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [Algebra K' Ω] [IsScalarTower K K' Ω] [Algebra.IsAlgebraic K' Ω]
    (c : LineBundleClass A.toScheme) :
    (letI := Height.GeneralizedGlobalField.extend K K';
      (A.baseChange K').weilHeight Ω (.ofMul (LineBundleClass.pullback (A.baseChangeπ K') c))) =
      Module.finrank K K' • HeightClass.pullback (Points.baseChangeEquiv A K' Ω)
        (A.weilHeight Ω (.ofMul c)) := by
  let := Height.GeneralizedGlobalField.extend K K'
  have := A.isProjectiveOver
  have := (A.baseChange K').isProjectiveOver
  have hf : A.baseChangeπ K' ≫ (A.toScheme ↘ Spec (.of K)) =
      ((A.baseChange K').toScheme ↘ Spec (.of K')) ≫ Spec.algebraMap K K' :=
    (A.isPullback_baseChangeπ K').w
  rw [weilHeight_apply, weilHeight_apply, weilHeight_pullback_extend K Ω K' _ hf c,
    map_nsmul, ← LinearMap.comp_apply, ← HeightClass.pullback_comp, ← LinearMap.comp_apply,
    ← HeightClass.pullback_comp]
  refine congrArg (Module.finrank K K' • HeightClass.pullback · _) (funext fun P ↦ ?_)
  refine Subtype.ext ?_
  simp only [Function.comp_apply, SchemePointTopology.map_val, SchemePointTopology.restrictBase_val,
    Points.schemePointsEquiv_apply_val, Points.toMul_baseChangeEquiv_left]

private theorem pullback_zsmul_weilHeight {c : LineBundleClass A.toScheme} {n m : ℤ}
    (h : LineBundleClass.pullback (Hom.toSchemeHom (mulBy A n)) c = c ^ m) :
    HeightClass.pullback (fun P : A.Points Ω ↦ n • P) (A.weilHeight Ω (.ofMul c)) =
      (m : ℝ) • A.weilHeight Ω (.ofMul c) := by
  have hn : (fun P : A.Points Ω ↦ n • P) = Points.mapHom Ω (mulBy A n) :=
    funext fun P ↦ (Points.mapHom_mulBy n P).symm
  rw [hn, ← weilHeight_pullback_toSchemeHom, h, ofMul_zpow, map_zsmul, Int.cast_smul_eq_zsmul]

/-- **Multiplication by `n` multiplies the Weil height of a symmetric class by `n²`**, up to a
bounded function. -/
theorem pullback_zsmul_weilHeight_of_symmetric {c : LineBundleClass A.toScheme}
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c) (n : ℤ) :
    HeightClass.pullback (fun P : A.Points Ω ↦ n • P) (A.weilHeight Ω (.ofMul c)) =
      (n : ℝ) ^ 2 • A.weilHeight Ω (.ofMul c) := by
  simpa using pullback_zsmul_weilHeight Ω (A.pullback_toSchemeHom_mulBy_of_symmetric hc n)

/-- **Multiplication by `n` multiplies the Weil height of an antisymmetric class by `n`**, up to a
bounded function. -/
theorem pullback_zsmul_weilHeight_of_antisymmetric {c : LineBundleClass A.toScheme}
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c⁻¹) (n : ℤ) :
    HeightClass.pullback (fun P : A.Points Ω ↦ n • P) (A.weilHeight Ω (.ofMul c)) =
      (n : ℝ) • A.weilHeight Ω (.ofMul c) :=
  pullback_zsmul_weilHeight Ω (A.pullback_toSchemeHom_mulBy_of_antisymmetric hc n)

end TauCeti.AlgebraicGeometry.AbelianVariety
