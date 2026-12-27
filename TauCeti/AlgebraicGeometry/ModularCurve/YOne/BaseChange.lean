/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Level.Four
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Smooth
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import TauCeti.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# `Y₁(N)` over a scheme `B` is the base change of `Y₁(N)` over `ℤ`

Let `T = Spec ℤ[A, B][Δ⁻¹]` be the base of the universal Tate normal form
`Y² + AXY + BY = X³ + BX²`, with its point `(0, 0)`. The scheme `Y₁(N)` is constructed twice in
`TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic`:

* over `ℤ`, as the subscheme `UniversalTate.yOne N` of `T` on which `N • (0, 0) = 0` and none of
  the multiples `k • (0, 0)`, `0 < k < N`, meets the zero section;
* over a scheme `B`, as the base of `EllObj.yOne B N`, the subscheme of `B × T` on which the point
  `(0, 0)` of the universal Tate normal form over `B` has naive exact order `N`. For `N ≥ 4`
  invertible on `B` it is smooth of relative dimension one over `B`
  (`EllObj.smoothOfRelativeDimension_one_yOne_structureMap`).

The two agree. A morphism `Z ⟶ B × T` factors through the second exactly when its component
`Z ⟶ T` factors through the first (`EllObj.exists_comp_yOneι_base_eq_iff`): both conditions say
that the pullback of `(0, 0)` to `Z` has naive exact order `N`. Hence the base of
`EllObj.yOne B N` is the product `B × Y₁(N)` (`EllObj.yOneBaseIso`). Since `Y₁(N)` over `ℤ` is an
affine scheme (`UniversalTate.isAffine_yOne`), `Y₁(N)` over `B` is affine over `B`, for every `B`
(`EllObj.isAffineHom_yOne_structureMap`). Moreover `Y₁(N)` over `ℤ` becomes smooth of relative
dimension one over every base `B` on which `N` is invertible
(`UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne`), for example over `ℤ[1/N]`
(`UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne_away`) and over `ℂ`. No bound on `N`
is needed: for `0 < N < 4` the scheme `Y₁(N)` is empty (`UniversalTate.isEmpty_yOne`), since
`(0, 0)`, `2 • (0, 0)` and `3 • (0, 0)` miss the zero section everywhere
(`UniversalTate.exactOrderOpens_four`).

## Main definitions

* `TauCeti.AlgebraicGeometry.EllObj.yOneBaseIso`: the isomorphism from the base of
  `EllObj.yOne B N` to `B × UniversalTate.yOne N`.

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.exists_comp_yOneι_base_eq_iff`: the two constructions of
  `Y₁(N)` classify the same morphisms to `B × T`.
* `TauCeti.AlgebraicGeometry.EllObj.yOneBaseIso_hom_prodMap`,
  `TauCeti.AlgebraicGeometry.EllObj.yOneBaseIso_inv_naiveExactOrderPreimageι` and
  `TauCeti.AlgebraicGeometry.EllObj.yOneBaseIso_hom_fst`: `yOneBaseIso` is compatible with the
  inclusions into `B × T` and with the projections to `B`.
* `TauCeti.AlgebraicGeometry.EllObj.isAffineHom_yOne_structureMap`: `Y₁(N)` is affine over every
  scheme `B`.
* `TauCeti.AlgebraicGeometry.UniversalTate.isClosedImmersion_prodMap_yOneι`: the base change of
  `Y₁(N)` to a scheme on which `N` is invertible, or to any scheme for `N ≤ 4`, is closed in that
  of `Spec ℤ[A, B][Δ⁻¹]`.
* `TauCeti.AlgebraicGeometry.UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne`: the base
  change of `Y₁(N)` to a scheme on which `N` is invertible is smooth of relative dimension one.
* `TauCeti.AlgebraicGeometry.UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne_away`:
  `Y₁(N)` is smooth of relative dimension one over `ℤ[1/N]`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.2.3 (Tate normal form) and Chapter 4.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry WeierstrassCurve

namespace TauCeti.AlgebraicGeometry

namespace EllObj

variable (B : Scheme.{u}) (N : ℕ) [NeZero N]

/-- **The two constructions of `Y₁(N)` agree.** A morphism `f : Z ⟶ B × Spec ℤ[A, B][Δ⁻¹]`
factors through the base of `EllObj.yOne B N` exactly when its second component factors through
`UniversalTate.yOne N`. Both say that the pullback of `(0, 0)` to `Z` has naive exact order
`N`. -/
theorem exists_comp_yOneι_base_eq_iff {Z : Scheme.{u}} (f : Z ⟶ (universalTate B).base) :
    (∃ l : Z ⟶ (yOne B N).base, l ≫ (yOneι B N).base = f) ↔
      ∃ h : Z ⟶ UniversalTate.yOne.{u} N, h ≫ UniversalTate.yOneι N = f ≫ prod.snd := by
  -- the pullback `P` of `(0, 0)` along `f`, on the base change of the universal Tate normal form
  let k := (universalTate B).baseChangeFunctorHom (Over.mk f)
  have hk : k.base = f := baseChangeFunctorHom_base _
  let P := EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (universalTatePoint B)
  obtain ⟨hg, h₀⟩ := (homProdCurveEquiv _ k).property
  have hP := (pointsPullback_prodCurvePoint_eq_iff k UniversalTate.pointHom P).mp
    (by rw [← universalTatePoint_def])
  rw [homProdCurveEquiv_apply_fst, homProdCurveEquiv_apply_snd, hk] at hg h₀ hP
  -- `f` factors through the base of `yOne B N` exactly when `P` has naive exact order `N`
  have key := EllipticCurveGeom.exists_lift_naiveExactOrderPreimageι_iff N (universalTatePoint B)
    (Z := Over.mk k.base)
    (x := EllipticCurveGeom.pointsBaseChangeEquiv k.isPullback k.zero_total P) (by
      rw [EllipticCurveGeom.pointsBaseChangeEquiv_left, EllipticCurveGeom.pointsPullback_left_comp]
      simp only [Over.mk_hom])
  rw [EllipticCurveGeom.isOfNaiveExactOrder_pointsBaseChangeEquiv_iff,
    EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt] at key
  simp only [EllipticCurveGeom.isEmpty_equalizer_one_iff] at key
  rw [yOneι_base]
  refine Iff.trans ?_
    (key.trans (EllipticCurveGeom.exists_comp_yOneι_eq_iff_of_isPullback hg h₀ hP N).symm)
  -- `key` quantifies over the same morphisms `Z ⟶ (yOne B N).base`: by definition
  -- `(Over.mk k.base).left` is `Z` (`Over.mk_left`) and `(yOne B N).base` is the locus
  -- `naiveExactOrderPreimage N (universalTatePoint B)` (`yOne_base`)
  have hl (l : Z ⟶ (yOne B N).base) :
      l ≫ EllipticCurveGeom.naiveExactOrderPreimageι N (universalTatePoint B) = f ↔
        (l : (Over.mk k.base).left ⟶
            EllipticCurveGeom.naiveExactOrderPreimage N (universalTatePoint B)) ≫
          EllipticCurveGeom.naiveExactOrderPreimageι N (universalTatePoint B) =
            (Over.mk k.base).hom := by
    -- `(Over.mk k.base).hom` is `k.base`, which is `f`
    simp only [Over.mk_hom, hk]
  exact exists_congr hl

private theorem subobject_mk_yOneι_base :
    Subobject.mk (yOneι B N).base = Subobject.mk (prod.map (𝟙 B) (UniversalTate.yOneι.{u} N)) := by
  obtain ⟨h, hh⟩ :=
    (exists_comp_yOneι_base_eq_iff B N (yOneι B N).base).mp ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨l, hl⟩ :=
    (exists_comp_yOneι_base_eq_iff B N (prod.map (𝟙 B) (UniversalTate.yOneι N))).mpr
      ⟨prod.snd, by simp⟩
  refine le_antisymm (Subobject.mk_le_mk_of_comm (prod.lift ((yOneι B N).base ≫ prod.fst) h) ?_)
    (Subobject.mk_le_mk_of_comm l hl)
  ext <;> simp [hh]

/-- **`Y₁(N)` over `B` is the base change of `Y₁(N)` over `ℤ`**: the base of `EllObj.yOne B N`,
the subscheme of `B × Spec ℤ[A, B][Δ⁻¹]` on which `(0, 0)` has naive exact order `N`, is the
product of `B` with `UniversalTate.yOne N`. -/
noncomputable def yOneBaseIso : (yOne B N).base ≅ B ⨯ UniversalTate.yOne.{u} N :=
  Subobject.isoOfMkEqMk _ _ (subobject_mk_yOneι_base B N)

/-- Under `yOneBaseIso`, the inclusion of `B × Y₁(N)` into `B × Spec ℤ[A, B][Δ⁻¹]` is the
inclusion of the base of `EllObj.yOne B N`. -/
@[reassoc (attr := simp)]
theorem yOneBaseIso_hom_prodMap :
    (yOneBaseIso B N).hom ≫ prod.map (𝟙 B) (UniversalTate.yOneι N) = (yOneι B N).base :=
  Subobject.ofMkLEMk_comp (subobject_mk_yOneι_base B N).le

/-- Under `yOneBaseIso`, the inclusion of the base of `EllObj.yOne B N` into
`B × Spec ℤ[A, B][Δ⁻¹]`, the locus where `(0, 0)` has naive exact order `N` (`yOneι_base`), is the
inclusion of `B × Y₁(N)`. -/
@[simp]
theorem yOneBaseIso_inv_naiveExactOrderPreimageι :
    (yOneBaseIso B N).inv ≫ EllipticCurveGeom.naiveExactOrderPreimageι N (universalTatePoint B) =
      prod.map (𝟙 B) (UniversalTate.yOneι N) := by
  rw [← yOneι_base]
  exact Subobject.ofMkLEMk_comp (subobject_mk_yOneι_base B N).ge

-- Stated by hand: `reassoc` would leave this composite left-associated, because its middle objects
-- `(yOne B N).base` and `naiveExactOrderPreimage N (universalTatePoint B)` agree only after
-- unfolding `yOne`, and simp would then prove that lemma from the one above.
/-- `yOneBaseIso_inv_naiveExactOrderPreimageι`, followed by a morphism `h`. -/
@[simp]
theorem yOneBaseIso_inv_naiveExactOrderPreimageι_assoc {Z : Scheme.{u}}
    (h : (universalTate B).base ⟶ Z) :
    (yOneBaseIso B N).inv ≫ EllipticCurveGeom.naiveExactOrderPreimageι N (universalTatePoint B) ≫
      h = prod.map (𝟙 B) (UniversalTate.yOneι N) ≫ h :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ h) (yOneBaseIso_inv_naiveExactOrderPreimageι B N))

/-- Under `yOneBaseIso`, the first projection of `B × Y₁(N)` is the structure morphism of
`EllObj.yOne B N`. -/
@[reassoc (attr := simp)]
theorem yOneBaseIso_hom_fst : (yOneBaseIso B N).hom ≫ prod.fst = (yOne B N).structureMap := by
  rw [yOne_structureMap, ← yOneBaseIso_hom_prodMap, Category.assoc, prod.map_fst, Category.comp_id]

/-- **`Y₁(N)` is affine over `B`**, for every scheme `B`: it is the base change to `B` of the affine
scheme `Y₁(N)` over `ℤ`. -/
instance isAffineHom_yOne_structureMap : IsAffineHom (yOne B N).structureMap := by
  have : IsAffineHom (prod.fst : B ⨯ UniversalTate.yOne.{u} N ⟶ B) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _).flip inferInstance
  rw [← yOneBaseIso_hom_fst]
  infer_instance

/-- `Y₁(N)` is affine when `B` is, for example for `B = Spec ℤ[1/N]`. -/
instance isAffine_yOne_base [IsAffine B] : IsAffine (yOne B N).base :=
  isAffine_of_isAffineHom (yOne B N).structureMap

end EllObj

namespace UniversalTate

variable {N : ℕ}

variable {B : Scheme.{u}}

/-- `B × Y₁(N)` is a closed subscheme of `B × Spec ℤ[A, B][Δ⁻¹]` when `N` is invertible on `B`.
For `N ≤ 4` this holds over every `B`: the two are isomorphic for `N = 0`, `Y₁(N)` is empty for
`0 < N < 4`, and `Y₁(4)` is closed in `Spec ℤ[A, B][Δ⁻¹]`. -/
theorem isClosedImmersion_prodMap_yOneι (hN : 4 < N → ∀ b : B, (N : B.residueField b) ≠ 0) :
    IsClosedImmersion (prod.map (𝟙 B) (yOneι.{u} N)) := by
  obtain rfl | hN0 := eq_or_ne N 0
  · infer_instance
  obtain h4 | rfl | h4 := lt_trichotomy N 4
  · have := isEmpty_yOne.{u} hN0 h4
    have : IsEmpty ↥(B ⨯ yOne.{u} N) := Function.isEmpty (prod.snd : B ⨯ yOne.{u} N ⟶ _)
    infer_instance
  · exact MorphismProperty.of_isPullback (IsPullback.of_prod_snd_with_id B (yOneι.{u} 4))
      isClosedImmersion_yOneι_four
  · have : NeZero N := ⟨hN0⟩
    have := EllObj.isClosedImmersion_yOneι_base B N (hN h4)
    rw [← EllObj.yOneBaseIso_inv_naiveExactOrderPreimageι, ← EllObj.yOneι_base]
    infer_instance

/-- **`Y₁(N)` is a smooth curve where `N` is invertible.** The base change `B × Y₁(N) ⟶ B` of
`Y₁(N)` over `ℤ` to a scheme `B` on which `N` is invertible is smooth of relative dimension one.
For `N ≥ 4` it is the base of the fine moduli scheme `EllObj.yOne B N`, and for `N < 4` it is
empty. -/
theorem smoothOfRelativeDimension_one_prod_fst_yOne (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    SmoothOfRelativeDimension 1 (prod.fst : B ⨯ yOne.{u} N ⟶ B) := by
  by_cases h4 : 4 ≤ N
  · have : NeZero N := ⟨by omega⟩
    have := EllObj.smoothOfRelativeDimension_one_yOne_structureMap B N hN h4
    rw [← EllObj.yOneBaseIso_hom_fst] at this
    exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1) _ _).mp this
  · -- `B × Y₁(N)` is empty: a point lies over a point of `B`, where `N ≠ 0`, and `N < 4`
    refine ⟨fun x ↦ ?_⟩
    have hN0 : N ≠ 0 := by
      obtain ⟨b⟩ : Nonempty B := ⟨(prod.fst : B ⨯ yOne.{u} N ⟶ B) x⟩
      rintro rfl
      exact hN b Nat.cast_zero
    exact (isEmpty_yOne hN0 (by omega)).elim ((prod.snd : B ⨯ yOne.{u} N ⟶ _) x)

/-- **`Y₁(N)` is smooth of relative dimension one over `ℤ[1/N]`**: its base change
`Spec ℤ[1/N] × Y₁(N) ⟶ Spec ℤ[1/N]` is smooth of relative dimension one. For `N = 0` the ring
`ℤ[1/0]` is zero, so both schemes are empty. -/
theorem smoothOfRelativeDimension_one_prod_fst_yOne_away :
    SmoothOfRelativeDimension 1
      (prod.fst : Spec (.of (Localization.Away (N : ℤ))) ⨯ yOne.{0} N ⟶ _) :=
  -- `N` is a unit of `ℤ[1/N]`, so it is nonzero in every residue field
  smoothOfRelativeDimension_one_prod_fst_yOne <|
    (Scheme.isInvertibleOn_iff_forall_residueField_ne_zero _ _).mp <|
      (Scheme.isInvertibleOn_Spec_iff _ _).mpr <| by
        exact_mod_cast IsLocalization.Away.algebraMap_isUnit (N : ℤ)

end UniversalTate

end TauCeti.AlgebraicGeometry
