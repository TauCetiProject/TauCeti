/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Fan
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.RayIdeal
public import TauCeti.Geometry.Toric.Algebraic.Fan.OppositeRays

import TauCeti.Algebra.Group.UniqueProds.Submonoid
import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Algebra.Module.Torsion.Hom
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

/-!
# Opposite-ray blowup atlas for elementary transformations

Let `v` be a primitive vector in an integral lattice `i : N →+ V`, let `m : N →+ ℤ` satisfy
`m v = 0`, and let `c : Rˣ` be a unit of a commutative ring `R`. Let `P = X_{Φ,R}` be the toric
scheme of the fan `Φ = {0, ℝ≥0 v, ℝ≥0 (-v)}` over `R`, with boundary divisor ideal sheaves `D_v`
(`TauCeti.ElementaryTransformation.boundaryIdealPos`) and `D_{-v}`
(`TauCeti.ElementaryTransformation.boundaryIdealNeg`), the binomial zero subscheme
`H = V(1 + c z^m)` (`TauCeti.ElementaryTransformation.binomialIdeal`), and opposite blowup centers
`Z = D_v ∩ H` (`TauCeti.ElementaryTransformation.centerIdealPos`) and `Z' = D_{-v} ∩ H`
(`TauCeti.ElementaryTransformation.centerIdealNeg`).

Under these general hypotheses, `m = 0` is permitted: when `m = 0` and `c = -1` (for example over
`ℚ`), `1 + c z^m = 0`, so `H = P`, both centers degenerate to the codimension-one boundary divisors
`D_v` and `D_{-v}`, and `chartH` is empty; when `m = 0` and `1 + c` is a unit, `H` is empty. When
`m ≠ 0`, `1 + c z^m` is a nonzerodivisor on every affine chart
(`TauCeti.ElementaryTransformation.isSMulRegular_binomial`) and `binomialIdeal` cuts out an
effective Cartier divisor (`TauCeti.ElementaryTransformation.isEffectiveCartier_binomialIdeal`).
When `R` is a field and `m ∈ v^⊥` is primitive (hence `m ≠ 0`), `P` is a toric `ℙ¹`-bundle over
`(N / ℤv) ⊗ 𝔾_m`, `H` is a hypersurface (the closure of `{1 + c z^m = 0}` in the dense torus),
and `Z = D_v ∩ H` and `Z' = D_{-v} ∩ H` have codimension two in `P`.

This file sets up the blowup `X = Bl_Z P`: its canonical affine open cover
`TauCeti.ElementaryTransformation.elemTransCover` by the two positive-ray blowup charts
(`chartH` and `chartX`) and the negative-ray chart (`chartNeg`), together with the structure
morphism compatibilities and the opposite-ray blowup symmetry `blowupNegIsoPosNeg`.

## References

* P. Hacking and S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, §3.2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits AddMonoidAlgebra TauCeti.AlgebraicGeometry
open scoped AlgebraMonoidAlgebra

namespace TauCeti.ElementaryTransformation

open Toric Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i)
  {v : N} (hv : IsPrimitive v)

omit hv in
/-- Scoped `Algebra` structure from `affineChartRing R hi (posRayCone i v)` to
`affineChartRing R hi ⊥`. -/
noncomputable scoped instance instPosRayToBotAlgebra :
    Algebra (affineChartRing R hi (posRayCone i v))
      (affineChartRing R hi (⊥ : PointedCone ℝ V)) :=
  posRayToBotAlgebra R hi v

omit hv in
scoped instance instIsLocalizationAwayPosRayMonomial (e : N →+ ℤ) (he : e v = 1) :
    IsLocalization.Away (posRayMonomial R hi e he)
      (affineChartRing R hi (⊥ : PointedCone ℝ V)) :=
  isLocalization_away_faceAffineChartRingMap_posRay R hi he

/-- The canonical isomorphism between the toric schemes of `oppositeRays hi hv.neg` and
`oppositeRays hi hv`. -/
noncomputable def oppIso :
    (oppositeRays hi hv.neg).finiteFanScheme R ≅ (oppositeRays hi hv).finiteFanScheme R :=
  eqToIso (congrArg (fun Φ ↦ Φ.finiteFanScheme R) (oppositeRays_neg hi hv))

/-- Pullback of a chart inclusion along `oppIso.inv` identifies the chart of `oppositeRays hi hv`
with the corresponding chart of `oppositeRays hi hv.neg`. -/
@[simp]
theorem affineChartι_oppIso_inv (σ : (oppositeRays hi hv).cones) :
    (oppositeRays hi hv).affineChartι R σ ≫ (oppIso R hi hv).inv =
      (oppositeRays hi hv.neg).affineChartι R
        ⟨σ.val, (oppositeRays_neg hi hv).symm ▸ σ.property⟩ := by
  have : ∀ {Φ₁ Φ₂ : Fan i} (h : Φ₁ = Φ₂) (τ : Φ₂.cones),
      Φ₂.affineChartι R τ ≫ (eqToIso (congrArg (fun Φ ↦ Φ.finiteFanScheme R) h)).inv =
        Φ₁.affineChartι R ⟨τ.val, h.symm ▸ τ.property⟩ := by
    rintro Φ₁ _ rfl τ; simp
  exact this (oppositeRays_neg hi hv) σ

/-! ### Ideal sheaves on `P = X_{Φ,R}` -/

section Ideals

private theorem comap_ofIdealSpec_face {τ σ : (oppositeRays hi hv).cones} (h : τ ≤ σ)
    (K : Ideal (affineChartRing R hi σ.val)) :
    (Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi σ.val)) K).comap
        (faceAffineChartMap R hi ((oppositeRays hi hv).isFaceOf_of_le σ.property τ.property h)) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi τ.val))
        (K.map (faceAffineChartRingMap R hi
          ((oppositeRays hi hv).isFaceOf_of_le σ.property τ.property h)).toRingHom) := by
  rw [faceAffineChartMap_def, Scheme.IdealSheafData.comap_ofIdealSpec, CommRingCat.hom_ofHom]

/-- The binomial `1 + c z^m` on a cone `σ` of `oppositeRays hi hv`. -/
noncomputable def binomial (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (σ : (oppositeRays hi hv).cones) : affineChartRing R hi σ.val :=
  1 + single ⟨m, mem_dualSemigroup_oppositeRays_of_eval_eq_zero hi hv σ.property hmv⟩ (c : R)

/-- Unfolding `binomial` into `1 + single ⟨m, _⟩ c`. -/
theorem binomial_def (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (σ : (oppositeRays hi hv).cones) :
    binomial R hi hv m hmv c σ =
      1 + single ⟨m, mem_dualSemigroup_oppositeRays_of_eval_eq_zero hi hv σ.property hmv⟩
        (c : R) := by
  rw [binomial]

/-- Restricting `binomial` along a face inclusion preserves `1 + c z^m`. -/
@[simp]
theorem faceAffineChartRingMap_binomial (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    {τ σ : (oppositeRays hi hv).cones} (h : τ ≤ σ) :
    faceAffineChartRingMap R hi ((oppositeRays hi hv).isFaceOf_of_le σ.property τ.property h)
      (binomial R hi hv m hmv c σ) = binomial R hi hv m hmv c τ := by
  rw [binomial_def, binomial_def, map_add, map_one, faceAffineChartRingMap_single]
  exact congrArg (1 + single · (c : R)) (Subtype.ext rfl)

private theorem binomialIdeal_trans (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    {τ σ : ((oppositeRays hi hv).affineChartOpenCover R).I₀} (f : τ ⟶ σ) :
    (Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi σ.val))
        (Ideal.span {binomial R hi hv m hmv c σ})).comap
        (((oppositeRays hi hv).affineChartOpenCover R).trans f) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi τ.val))
        (Ideal.span {binomial R hi hv m hmv c τ}) := by
  have htr : ((oppositeRays hi hv).affineChartOpenCover R).trans f =
      faceAffineChartMap R hi
        ((oppositeRays hi hv).isFaceOf_of_le σ.property τ.property (leOfHom f)) := rfl
  refine (congrArg (Scheme.IdealSheafData.comap _) htr).trans ?_
  refine (comap_ofIdealSpec_face R hi hv (leOfHom f) _).trans ?_
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi τ.val)))
    (congrArg (fun a ↦ Ideal.span {a})
      (faceAffineChartRingMap_binomial R hi hv m hmv c (leOfHom f)))

/-- The ideal sheaf of the binomial zero subscheme `H = V(1 + c z^m)` on `X_{Φ,R}`. When `R` is a
field and `m` is primitive in `v^⊥`, this cuts out a hypersurface (the closure of `{1 + c z^m = 0}`
in the dense torus). -/
noncomputable def binomialIdeal (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    ((oppositeRays hi hv).finiteFanScheme R).IdealSheafData :=
  Scheme.IdealSheafData.glueOfLocallyDirected ((oppositeRays hi hv).affineChartOpenCover R)
    (fun σ ↦ Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi σ.val))
      (Ideal.span {binomial R hi hv m hmv c σ}))
    (binomialIdeal_trans R hi hv m hmv c)

/-- Restriction of `binomialIdeal` to any affine chart `U_σ`. -/
@[simp]
theorem comap_binomialIdeal (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (σ : (oppositeRays hi hv).cones) :
    (binomialIdeal R hi hv m hmv c).comap ((oppositeRays hi hv).affineChartι R σ) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi σ.val))
        (Ideal.span {binomial R hi hv m hmv c σ}) :=
  Scheme.IdealSheafData.comap_glueOfLocallyDirected
    ((oppositeRays hi hv).affineChartOpenCover R)
    (fun σ ↦ Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi σ.val))
      (Ideal.span {binomial R hi hv m hmv c σ}))
    (binomialIdeal_trans R hi hv m hmv c) σ

/-- For `m ≠ 0`, the binomial `1 + c z^m` is a nonzerodivisor on every affine chart of
`oppositeRays hi hv`. -/
theorem isSMulRegular_binomial (m : N →+ ℤ) (hmv : m v = 0) (hm : m ≠ 0) (c : Rˣ)
    (σ : (oppositeRays hi hv).cones) :
    IsSMulRegular (affineChartRing R hi σ.val) (binomial R hi hv m hmv c σ) := by
  rw [binomial_def]
  exact TauCeti.AddMonoidAlgebra.isSMulRegular_one_add_single_of_uniqueSums
    (fun h ↦ hm (congrArg Subtype.val h)) c.isUnit.isRegular.left

/-- For `m ≠ 0`, `binomialIdeal` cuts out an effective Cartier divisor on `X_{Φ,R}`. In
particular, when `R` is a field and `m` is primitive in `v^⊥` (so `m ≠ 0`), `H = V(1 + c z^m)` is
a hypersurface. -/
theorem isEffectiveCartier_binomialIdeal (m : N →+ ℤ) (hmv : m v = 0) (hm : m ≠ 0) (c : Rˣ) :
    (binomialIdeal R hi hv m hmv c).IsEffectiveCartier := by
  refine Scheme.IdealSheafData.isEffectiveCartier_of_forall_exists_isOpenImmersion _ fun x ↦ ?_
  obtain ⟨σ, y, hy⟩ := (oppositeRays hi hv).exists_affineChartι_apply_eq R x
  refine ⟨_, (oppositeRays hi hv).affineChartι R σ, inferInstance, ⟨y, hy⟩, ?_⟩
  rw [comap_binomialIdeal, Scheme.IdealSheafData.ofIdealSpec_eq_ofIdealTop, Ideal.map_span,
    Set.image_singleton]
  exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_ΓSpecIso_inv
    (isSMulRegular_binomial R hi hv m hmv hm c σ)

private noncomputable def boundaryIdealPosPiece
    (σ : (oppositeRays hi hv).cones) : (affineChart R hi σ.val).IdealSheafData := by
  classical
  have hiv : i v ≠ 0 := (map_ne_zero_iff i hi.injective).mpr hv.ne_zero
  exact if hσ : σ.val = posRayCone i v then
    Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi σ.val))
      (hσ ▸ rayChartIdeal hi (isRegularCone_posRayCone hi hv).toIsToricCone R (posRayConeRay hiv))
  else ⊤

private theorem boundaryIdealPosPiece_pos :
    boundaryIdealPosPiece R hi hv ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩ =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi (posRayCone i v)))
        (rayChartIdeal hi (isRegularCone_posRayCone hi hv).toIsToricCone R
          (posRayConeRay ((map_ne_zero_iff i hi.injective).mpr hv.ne_zero))) := by
  classical
  dsimp only [boundaryIdealPosPiece]
  split_ifs with h
  · rfl
  · exact absurd rfl h

private theorem boundaryIdealPosPiece_of_ne {σ : (oppositeRays hi hv).cones}
    (hσ : σ.val ≠ posRayCone i v) :
    boundaryIdealPosPiece R hi hv σ = ⊤ := by
  classical
  dsimp only [boundaryIdealPosPiece]
  split_ifs with h
  · exact absurd h hσ
  · rfl

private theorem boundaryIdealPos_trans_bot {hiv : i v ≠ 0}
    (hbot : (⟨⊥, bot_mem_oppositeRays hi hv⟩ : (oppositeRays hi hv).cones) ≤
      ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩) :
    (Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi (posRayCone i v)))
        (rayChartIdeal hi (isRegularCone_posRayCone hi hv).toIsToricCone R
          (posRayConeRay hiv))).comap
        (faceAffineChartMap R hi ((oppositeRays hi hv).isFaceOf_of_le
          (posRayCone_mem_oppositeRays hi hv) (bot_mem_oppositeRays hi hv) hbot)) = ⊤ := by
  refine (comap_ofIdealSpec_face R hi hv hbot _).trans ?_
  obtain ⟨e', he'⟩ := isPrimitive_def.mp hv
  let e : N →+ ℤ := e'.toAddMonoidHom
  have he : e v = 1 := he'
  rw [rayChartIdeal_posRayCone_eq_span R hi hv e he, Ideal.map_span, Set.image_singleton]
  let x := (faceAffineChartRingMap R hi ((oppositeRays hi hv).isFaceOf_of_le
    (posRayCone_mem_oppositeRays hi hv) (bot_mem_oppositeRays hi hv) hbot)).toRingHom
    (posRayMonomial R hi e he)
  have htop : Ideal.span {x} = ⊤ :=
    Ideal.span_singleton_eq_top.mpr (IsLocalization.Away.algebraMap_isUnit
      (S := affineChartRing R hi (⊥ : PointedCone ℝ V)) (posRayMonomial R hi e he))
  rw [show Ideal.span {((faceAffineChartRingMap R hi ((oppositeRays hi hv).isFaceOf_of_le
        (posRayCone_mem_oppositeRays hi hv) (bot_mem_oppositeRays hi hv) hbot)).toRingHom
      (posRayMonomial R hi e he))} = Ideal.span {x} from rfl, htop,
    Scheme.IdealSheafData.ofIdealSpec_top]

private theorem boundaryIdealPos_trans {τ σ : ((oppositeRays hi hv).affineChartOpenCover R).I₀}
    (f : τ ⟶ σ) :
    (boundaryIdealPosPiece R hi hv σ).comap
        (((oppositeRays hi hv).affineChartOpenCover R).trans f) =
      boundaryIdealPosPiece R hi hv τ := by
  have htr : ((oppositeRays hi hv).affineChartOpenCover R).trans f =
      faceAffineChartMap R hi
        ((oppositeRays hi hv).isFaceOf_of_le σ.property τ.property (leOfHom f)) := rfl
  refine (congrArg (Scheme.IdealSheafData.comap _) htr).trans ?_
  have hiv : i v ≠ 0 := (map_ne_zero_iff i hi.injective).mpr hv.ne_zero
  have hle : τ.val ≤ σ.val := leOfHom f
  by_cases hσ : σ.val = posRayCone i v <;> by_cases hτ : τ.val = posRayCone i v
  · rcases τ with ⟨τ₀, hτ₀⟩; rcases σ with ⟨σ₀, hσ₀⟩
    dsimp only at hσ hτ hle; subst hσ hτ
    have hself : faceAffineChartMap R hi ((oppositeRays hi hv).isFaceOf_of_le hσ₀ hτ₀ hle) =
        𝟙 _ := by rw [faceAffineChartMap_def]; simp
    rw [hself]
    exact Scheme.IdealSheafData.comap_id _
  · rw [boundaryIdealPosPiece_of_ne R hi hv hτ]
    rcases τ with ⟨τ₀, hτ₀⟩; rcases σ with ⟨σ₀, hσ₀⟩
    dsimp only at hσ hτ hle; subst hσ
    have hbot : τ₀ = ⊥ := by
      rcases (mem_oppositeRays_cones_iff hi hv τ₀).mp hτ₀ with rfl | h | h
      · rfl
      · exact (hτ h).elim
      · exact le_antisymm (by
          rw [← posRayCone_inf_neg hiv]; exact le_inf hle (h ▸ le_rfl)) bot_le
    subst hbot
    rw [boundaryIdealPosPiece_pos]
    exact boundaryIdealPos_trans_bot R hi hv hle
  · exfalso
    rcases (mem_oppositeRays_cones_iff hi hv σ.val).mp σ.property with h | h | h
    · exact posRayCone_ne_bot hiv (le_antisymm ((hτ ▸ hle).trans h.le) bot_le)
    · exact hσ h
    · exact posRayCone_ne_bot hiv (le_antisymm (by
        rw [← posRayCone_inf_neg hiv]; exact le_inf le_rfl (hτ ▸ h ▸ hle)) bot_le)
  · rw [boundaryIdealPosPiece_of_ne R hi hv hσ, boundaryIdealPosPiece_of_ne R hi hv hτ]
    exact Scheme.IdealSheafData.comap_top _

/-- The ideal sheaf of the boundary divisor `D_v` on `X_{Φ,R}`: the ray ideal on `posRayCone i v`,
and `⊤` elsewhere. -/
noncomputable def boundaryIdealPos :
    ((oppositeRays hi hv).finiteFanScheme R).IdealSheafData :=
  Scheme.IdealSheafData.glueOfLocallyDirected ((oppositeRays hi hv).affineChartOpenCover R)
    (boundaryIdealPosPiece R hi hv) (boundaryIdealPos_trans R hi hv)

/-- Restriction of `boundaryIdealPos` to the positive ray chart `U_+`. -/
@[simp]
theorem comap_boundaryIdealPos_pos :
    (boundaryIdealPos R hi hv).comap
        ((oppositeRays hi hv).affineChartι R ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi (posRayCone i v)))
        (rayChartIdeal hi (isRegularCone_posRayCone hi hv).toIsToricCone R
          (posRayConeRay ((map_ne_zero_iff i hi.injective).mpr hv.ne_zero))) := by
  refine (Scheme.IdealSheafData.comap_glueOfLocallyDirected
    ((oppositeRays hi hv).affineChartOpenCover R)
    (boundaryIdealPosPiece R hi hv) (boundaryIdealPos_trans R hi hv)
    ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩).trans ?_
  exact boundaryIdealPosPiece_pos R hi hv

/-- Restriction of `boundaryIdealPos` to the dense torus chart `U_⊥` is trivial (`⊤`). -/
@[simp]
theorem comap_boundaryIdealPos_bot :
    (boundaryIdealPos R hi hv).comap
        ((oppositeRays hi hv).affineChartι R ⟨⊥, bot_mem_oppositeRays hi hv⟩) = ⊤ := by
  refine (Scheme.IdealSheafData.comap_glueOfLocallyDirected
    ((oppositeRays hi hv).affineChartOpenCover R)
    (boundaryIdealPosPiece R hi hv) (boundaryIdealPos_trans R hi hv)
    ⟨⊥, bot_mem_oppositeRays hi hv⟩).trans ?_
  exact boundaryIdealPosPiece_of_ne R hi hv
    (posRayCone_ne_bot ((map_ne_zero_iff i hi.injective).mpr hv.ne_zero)).symm

/-- Restriction of `boundaryIdealPos` to the negative ray chart `U_-` is trivial (`⊤`). -/
@[simp]
theorem comap_boundaryIdealPos_neg :
    (boundaryIdealPos R hi hv).comap ((oppositeRays hi hv).affineChartι R
      ⟨posRayCone i (-v), posRayCone_neg_mem_oppositeRays hi hv⟩) = ⊤ := by
  refine (Scheme.IdealSheafData.comap_glueOfLocallyDirected
    ((oppositeRays hi hv).affineChartOpenCover R)
    (boundaryIdealPosPiece R hi hv) (boundaryIdealPos_trans R hi hv)
    ⟨posRayCone i (-v), posRayCone_neg_mem_oppositeRays hi hv⟩).trans ?_
  exact boundaryIdealPosPiece_of_ne R hi hv
    (posRayCone_neg_ne_pos ((map_ne_zero_iff i hi.injective).mpr hv.ne_zero))

/-- The ideal sheaf of the boundary divisor `D_{-v}` on `X_{Φ,R}`. -/
noncomputable def boundaryIdealNeg :
    ((oppositeRays hi hv).finiteFanScheme R).IdealSheafData :=
  (boundaryIdealPos R hi hv.neg).comap (oppIso R hi hv).inv

/-- Restriction of `boundaryIdealNeg` to the positive ray chart `U_+` is trivial (`⊤`). -/
@[simp]
theorem comap_boundaryIdealNeg_pos :
    (boundaryIdealNeg R hi hv).comap
        ((oppositeRays hi hv).affineChartι R ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩) =
      ⊤ := by
  rw [boundaryIdealNeg, ← Scheme.IdealSheafData.comap_comp, affineChartι_oppIso_inv]
  refine (Scheme.IdealSheafData.comap_glueOfLocallyDirected
    ((oppositeRays hi hv.neg).affineChartOpenCover R)
    (boundaryIdealPosPiece R hi hv.neg) (boundaryIdealPos_trans R hi hv.neg) _).trans ?_
  exact boundaryIdealPosPiece_of_ne R hi hv.neg
    (posRayCone_neg_ne_pos ((map_ne_zero_iff i hi.injective).mpr hv.ne_zero)).symm

/-- Restriction of `boundaryIdealNeg` to the dense torus chart `U_⊥` is trivial (`⊤`). -/
@[simp]
theorem comap_boundaryIdealNeg_bot :
    (boundaryIdealNeg R hi hv).comap
        ((oppositeRays hi hv).affineChartι R ⟨⊥, bot_mem_oppositeRays hi hv⟩) = ⊤ := by
  rw [boundaryIdealNeg, ← Scheme.IdealSheafData.comap_comp, affineChartι_oppIso_inv]
  exact comap_boundaryIdealPos_bot R hi hv.neg

/-- Restriction of `boundaryIdealNeg` to the negative ray chart `U_-`. -/
@[simp]
theorem comap_boundaryIdealNeg_neg :
    (boundaryIdealNeg R hi hv).comap ((oppositeRays hi hv).affineChartι R
        ⟨posRayCone i (-v), posRayCone_neg_mem_oppositeRays hi hv⟩) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi (posRayCone i (-v))))
        (rayChartIdeal hi (isRegularCone_posRayCone hi hv.neg).toIsToricCone R
          (posRayConeRay ((map_ne_zero_iff i hi.injective).mpr hv.neg.ne_zero))) := by
  rw [boundaryIdealNeg, ← Scheme.IdealSheafData.comap_comp, affineChartι_oppIso_inv]
  exact comap_boundaryIdealPos_pos R hi hv.neg

/-- The ideal sheaf of the blowup center `Z = D_v ∩ H` on `X_{Φ,R}` (of codimension two when `R`
is a field and `m` is primitive in `v^⊥`). -/
noncomputable def centerIdealPos (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    ((oppositeRays hi hv).finiteFanScheme R).IdealSheafData :=
  boundaryIdealPos R hi hv ⊔ binomialIdeal R hi hv m hmv c

/-- The ideal sheaf of the opposite blowup center `Z' = D_{-v} ∩ H` on `X_{Φ,R}` (of codimension
two when `R` is a field and `m` is primitive in `v^⊥`). -/
noncomputable def centerIdealNeg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    ((oppositeRays hi hv).finiteFanScheme R).IdealSheafData :=
  boundaryIdealNeg R hi hv ⊔ binomialIdeal R hi hv m hmv c

/-- Pullback of `centerIdealPos` for `-v` along `oppIso.inv` is `centerIdealNeg`. -/
theorem comap_centerIdealPos_oppIso_inv (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    (centerIdealPos R hi hv.neg m (by simp [hmv]) c).comap (oppIso R hi hv).inv =
      centerIdealNeg R hi hv m hmv c := by
  rw [centerIdealPos, Scheme.IdealSheafData.comap_sup, ← boundaryIdealNeg, centerIdealNeg]
  congr 1
  refine Scheme.IdealSheafData.ext_of_comap_openCover
    ((oppositeRays hi hv).affineChartOpenCover R) fun σ ↦ ?_
  let σ' : (oppositeRays hi hv).cones := ⟨σ.val, σ.property⟩
  let σNeg : (oppositeRays hi hv.neg).cones := ⟨σ.val, (oppositeRays_neg hi hv).symm ▸ σ.property⟩
  have hcomp : ((oppositeRays hi hv).affineChartOpenCover R).f σ ≫ (oppIso R hi hv).inv =
      (oppositeRays hi hv.neg).affineChartι R σNeg :=
    affineChartι_oppIso_inv R hi hv σ'
  have hf : ((oppositeRays hi hv).affineChartOpenCover R).f σ =
      (oppositeRays hi hv).affineChartι R σ' := rfl
  refine (Scheme.IdealSheafData.comap_comp _ _ _).symm.trans ?_
  refine (congrArg (Scheme.IdealSheafData.comap _) hcomp).trans ?_
  refine Eq.trans ?_ (congrArg (Scheme.IdealSheafData.comap _) hf.symm)
  refine (comap_binomialIdeal R hi hv.neg m (by simp [hmv]) c σNeg).trans ?_
  exact (comap_binomialIdeal R hi hv m hmv c σ').symm

/-- Restriction of `centerIdealNeg` to the positive ray chart `U_+` is trivial (`⊤`). -/
@[simp]
theorem comap_centerIdealNeg_pos (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    (centerIdealNeg R hi hv m hmv c).comap
        ((oppositeRays hi hv).affineChartι R ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩) =
      ⊤ := by
  simp [centerIdealNeg]

/-- The canonical isomorphism `Bl_{Z'} P ≅ Bl_{Z(-v)} P(-v)` induced by `oppIso`. -/
noncomputable def blowupNegIsoPosNeg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    (centerIdealNeg R hi hv m hmv c).blowup ≅
      (centerIdealPos R hi hv.neg m (by simp [hmv]) c).blowup :=
  Scheme.IdealSheafData.blowupIso (oppIso R hi hv).symm
    (comap_centerIdealPos_oppIso_inv R hi hv m hmv c).symm

/-- Compatibility of `blowupNegIsoPosNeg` with the structure morphisms to `P`. -/
@[reassoc (attr := simp)]
theorem blowupNegIsoPosNeg_hom_blowupToBase (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    (blowupNegIsoPosNeg R hi hv m hmv c).hom ≫
        (centerIdealPos R hi hv.neg m (by simp [hmv]) c).blowupToBase =
      (centerIdealNeg R hi hv m hmv c).blowupToBase ≫ (oppIso R hi hv).inv :=
  Scheme.IdealSheafData.blowupIso_hom_blowupToBase (oppIso R hi hv).symm
    (comap_centerIdealPos_oppIso_inv R hi hv m hmv c).symm

end Ideals

/-! ### Affine blowup atlas for `Bl_Z P` -/

section Atlas

/-- The center ideal on the positive ray chart: `I_Z = (x, h_+)`. -/
noncomputable abbrev centerChartIdeal (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    Ideal (affineChartRing R hi (posRayCone i v)) :=
  Ideal.span {posRayMonomial R hi e he,
    binomial R hi hv m hmv c ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩}

/-- Restriction of `centerIdealPos` to the positive ray chart `U_+`. -/
theorem comap_centerIdealPos_pos (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    (centerIdealPos R hi hv m hmv c).comap ((oppositeRays hi hv).affineChartι R
        ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi (posRayCone i v)))
        (centerChartIdeal R hi hv m hmv c e he) := by
  have hray := rayChartIdeal_posRayCone_eq_span R hi hv
    (hiv := (map_ne_zero_iff i hi.injective).mpr hv.ne_zero) e he
  rw [centerIdealPos, Scheme.IdealSheafData.comap_sup, comap_boundaryIdealPos_pos,
    comap_binomialIdeal, hray, ← Scheme.IdealSheafData.ofIdealSpec_sup, centerChartIdeal,
    Ideal.span_insert, sup_comm]

/-- Restriction of `centerIdealPos` to the negative ray chart `U_-` is trivial (`⊤`). -/
@[simp]
theorem comap_centerIdealPos_neg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    (centerIdealPos R hi hv m hmv c).comap
        ((oppositeRays hi hv).affineChartι R
          ⟨posRayCone i (-v), posRayCone_neg_mem_oppositeRays hi hv⟩) = ⊤ := by
  simp [centerIdealPos]

/-- Restriction of `centerIdealNeg` to the negative ray chart `U_-`. -/
theorem comap_centerIdealNeg_neg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e (-v) = 1) :
    (centerIdealNeg R hi hv m hmv c).comap ((oppositeRays hi hv).affineChartι R
        ⟨posRayCone i (-v), posRayCone_neg_mem_oppositeRays hi hv⟩) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi (posRayCone i (-v))))
        (centerChartIdeal R hi hv.neg m (by simp [hmv]) c e he) := by
  rw [← comap_centerIdealPos_oppIso_inv, ← Scheme.IdealSheafData.comap_comp,
    affineChartι_oppIso_inv]
  exact comap_centerIdealPos_pos R hi hv.neg m (by simp [hmv]) c e he

/-- The open immersion `Proj (grade I_Z) ⟶ (centerIdealPos ...).blowup`. -/
noncomputable def posChartProjToBlowup (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    Proj (reesAlgebra.grade (centerChartIdeal R hi hv m hmv c e he)) ⟶
      (centerIdealPos R hi hv m hmv c).blowup :=
  (projReesAlgebraIsoBlowup (centerChartIdeal R hi hv m hmv c e he)).hom ≫
    (centerIdealPos R hi hv m hmv c).blowupMapOfEq
      (comap_centerIdealPos_pos R hi hv m hmv c e he).symm

instance (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    IsOpenImmersion (posChartProjToBlowup R hi hv m hmv c e he) := by
  dsimp only [posChartProjToBlowup]
  infer_instance

/-- Structure morphism compatibility of `posChartProjToBlowup` with `blowupToBase`. -/
@[reassoc (attr := simp)]
theorem posChartProjToBlowup_blowupToBase (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    posChartProjToBlowup R hi hv m hmv c e he ≫ (centerIdealPos R hi hv m hmv c).blowupToBase =
      Proj.toSpecCoeff (reesAlgebra.grade (centerChartIdeal R hi hv m hmv c e he)) ≫
        (oppositeRays hi hv).affineChartι R
          ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩ := by
  dsimp only [posChartProjToBlowup]
  rw [Category.assoc, Scheme.IdealSheafData.blowupMapOfEq_blowupToBase, ← Category.assoc,
    projReesAlgebraIsoBlowup_hom_blowupToBase]

/-- Open range of `posChartProjToBlowup` inside `Bl_Z P`. -/
theorem opensRange_posChartProjToBlowup (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    (posChartProjToBlowup R hi hv m hmv c e he).opensRange =
      (centerIdealPos R hi hv m hmv c).blowupToBase ⁻¹ᵁ
        ((oppositeRays hi hv).affineChartι R
          ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩).opensRange := by
  dsimp only [posChartProjToBlowup]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.IdealSheafData.opensRange_blowupMapOfEq]

/-- The `h`-chart of `X = (centerIdealPos ...).blowup`: the affine blowup chart over `U_+` where
`h_+ = 1 + c z^m` (`binomial R hi hv m hmv c ⟨posRayCone i v, _⟩`) generates the pulled-back center
ideal `(x, h_+)` (`centerChartIdeal`). It is `Spec` of the affine blowup algebra inside `A_+[1/h_+]`
mapping to the open set `D₊(h_+ t)` of `Bl_Z P` via `posChartProjToBlowup`. -/
noncomputable def chartH (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    Spec (.of ((centerChartIdeal R hi hv m hmv c e he).affineBlowup
      (binomial R hi hv m hmv c ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩)
      (Localization.Away (binomial R hi hv m hmv c
        ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩)))) ⟶
      (centerIdealPos R hi hv m hmv c).blowup :=
  affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
    (Localization.Away (binomial R hi hv m hmv c
      ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩))
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) ≫
    posChartProjToBlowup R hi hv m hmv c e he

instance (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    IsOpenImmersion (chartH R hi hv m hmv c e he) := by
  dsimp only [chartH]
  infer_instance

/-- Structure morphism compatibility of `chartH` with `blowupToBase`. -/
@[reassoc (attr := simp)]
theorem chartH_blowupToBase (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    chartH R hi hv m hmv c e he ≫ (centerIdealPos R hi hv m hmv c).blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap (affineChartRing R hi (posRayCone i v))
        ((centerChartIdeal R hi hv m hmv c e he).affineBlowup
          (binomial R hi hv m hmv c ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩)
          (Localization.Away (binomial R hi hv m hmv c
            ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩))))) ≫
        (oppositeRays hi hv).affineChartι R
          ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩ := by
  dsimp only [chartH]
  rw [Category.assoc, posChartProjToBlowup_blowupToBase, affineBlowupι_toSpecCoeff_assoc]

/-- The affine coordinate ring of the `x`-chart of `X = (centerIdealPos ...).blowup`. -/
noncomputable abbrev chartXRing (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    Subalgebra (affineChartRing R hi (posRayCone i v))
      (affineChartRing R hi (⊥ : PointedCone ℝ V)) :=
  (centerChartIdeal R hi hv m hmv c e he).affineBlowup
    (posRayMonomial R hi e he) (affineChartRing R hi (⊥ : PointedCone ℝ V))

/-- The `x`-chart of `X = (centerIdealPos ...).blowup`, using `A_⊥` as the localization of `A_+`
away from `x`. -/
noncomputable def chartX (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    Spec (.of (chartXRing R hi hv m hmv c e he)) ⟶
      (centerIdealPos R hi hv m hmv c).blowup :=
  affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
    (affineChartRing R hi (⊥ : PointedCone ℝ V))
    (Ideal.subset_span (Set.mem_insert _ _)) ≫
    posChartProjToBlowup R hi hv m hmv c e he

instance (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    IsOpenImmersion (chartX R hi hv m hmv c e he) := by
  dsimp only [chartX]
  infer_instance

/-- Structure morphism compatibility of `chartX` with `blowupToBase`. -/
@[reassoc (attr := simp)]
theorem chartX_blowupToBase (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    chartX R hi hv m hmv c e he ≫ (centerIdealPos R hi hv m hmv c).blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap (affineChartRing R hi (posRayCone i v))
        (chartXRing R hi hv m hmv c e he))) ≫
        (oppositeRays hi hv).affineChartι R
          ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩ := by
  dsimp only [chartX]
  rw [Category.assoc, posChartProjToBlowup_blowupToBase, affineBlowupι_toSpecCoeff_assoc]

/-- The negative-ray chart of `X = (centerIdealPos ...).blowup`, isomorphic to `U_-`. -/
noncomputable def chartNeg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    affineChart R hi (posRayCone i (-v)) ⟶ (centerIdealPos R hi hv m hmv c).blowup :=
  (centerIdealPos R hi hv m hmv c).blowupLift
    ((oppositeRays hi hv).affineChartι R
      ⟨posRayCone i (-v), posRayCone_neg_mem_oppositeRays hi hv⟩)
    (by
      rw [comap_centerIdealPos_neg]
      exact Scheme.IdealSheafData.isEffectiveCartier_top _)

instance (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    IsOpenImmersion (chartNeg R hi hv m hmv c) :=
  Scheme.IdealSheafData.isOpenImmersion_blowupLift _ _ _

/-- Structure morphism compatibility of `chartNeg` with `blowupToBase`. -/
@[reassoc (attr := simp)]
theorem chartNeg_blowupToBase (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    chartNeg R hi hv m hmv c ≫ (centerIdealPos R hi hv m hmv c).blowupToBase =
      (oppositeRays hi hv).affineChartι R
        ⟨posRayCone i (-v), posRayCone_neg_mem_oppositeRays hi hv⟩ :=
  (centerIdealPos R hi hv m hmv c).blowupLift_blowupToBase _ _

/-- Open range of `chartNeg` inside `Bl_Z P`. -/
theorem opensRange_chartNeg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    (chartNeg R hi hv m hmv c).opensRange =
      (centerIdealPos R hi hv m hmv c).blowupToBase ⁻¹ᵁ
        ((oppositeRays hi hv).affineChartι R
          ⟨posRayCone i (-v), posRayCone_neg_mem_oppositeRays hi hv⟩).opensRange :=
  Scheme.IdealSheafData.opensRange_blowupLift _ _ _

private theorem exists_chartH_or_chartX_of_blowupToBase_pos (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) (p : (centerIdealPos R hi hv m hmv c).blowup) {z}
    (hz : (centerIdealPos R hi hv m hmv c).blowupToBase p =
      (oppositeRays hi hv).affineChartι R
        ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩ z) :
    (∃ q, chartH R hi hv m hmv c e he q = p) ∨ (∃ q, chartX R hi hv m hmv c e he q = p) := by
  have hp : p ∈ (posChartProjToBlowup R hi hv m hmv c e he).opensRange := by
    rw [opensRange_posChartProjToBlowup]; exact ⟨z, hz.symm⟩
  obtain ⟨w, rfl⟩ := hp
  have hcov : (affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
        (Localization.Away (binomial R hi hv m hmv c
          ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩))
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))).opensRange ⊔
      (affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
        (affineChartRing R hi (⊥ : PointedCone ℝ V))
        (Ideal.subset_span (Set.mem_insert (posRayMonomial R hi e he) _))).opensRange = ⊤ := by
    simp_rw [opensRange_affineBlowupι]
    rw [sup_comm]
    exact sup_basicOpen_monomialDegreeOne_span_pair _ _
  rcases TopologicalSpace.Opens.mem_sup.mp (hcov.ge (Set.mem_univ w)) with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact Or.inl ⟨q, congrArg (posChartProjToBlowup R hi hv m hmv c e he).base hq⟩
  · exact Or.inr ⟨q, congrArg (posChartProjToBlowup R hi hv m hmv c e he).base hq⟩

/-- The affine open cover of `X = (centerIdealPos ...).blowup` by `chartH`, `chartX`, and
`chartNeg`. -/
-- Expose the cover so that its index type `Fin 3` and chart schemes are visible in public
-- signatures (such as `elemTransCover_f_zero`).
@[expose]
noncomputable def elemTransCover (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    ((centerIdealPos R hi hv m hmv c).blowup).OpenCover :=
  let X : Fin 3 → Scheme.{u}
    | 0 => Spec (.of ((centerChartIdeal R hi hv m hmv c e he).affineBlowup
        (binomial R hi hv m hmv c ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩)
        (Localization.Away (binomial R hi hv m hmv c
          ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩))))
    | 1 => Spec (.of (chartXRing R hi hv m hmv c e he))
    | 2 => affineChart R hi (posRayCone i (-v))
  let f : ∀ k : Fin 3, X k ⟶ (centerIdealPos R hi hv m hmv c).blowup
    | 0 => chartH R hi hv m hmv c e he
    | 1 => chartX R hi hv m hmv c e he
    | 2 => chartNeg R hi hv m hmv c
  Scheme.Cover.mkOfCovers (Fin 3) X f
    (map_prop := fun k ↦ match k with
      | 0 => inferInstanceAs (IsOpenImmersion (chartH R hi hv m hmv c e he))
      | 1 => inferInstanceAs (IsOpenImmersion (chartX R hi hv m hmv c e he))
      | 2 => inferInstanceAs (IsOpenImmersion (chartNeg R hi hv m hmv c)))
    (fun p ↦ by
      obtain ⟨⟨σ, hσ⟩, y, hy⟩ := (oppositeRays hi hv).exists_affineChartι_apply_eq R
        ((centerIdealPos R hi hv m hmv c).blowupToBase p)
      by_cases hneg : σ = posRayCone i (-v)
      · subst hneg
        obtain ⟨w, hw⟩ : p ∈ (chartNeg R hi hv m hmv c).opensRange := by
          rw [opensRange_chartNeg]; exact ⟨y, hy⟩
        exact ⟨2, w, hw⟩
      · have hz : ∃ z, (centerIdealPos R hi hv m hmv c).blowupToBase p =
            (oppositeRays hi hv).affineChartι R
              ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩ z := by
          rcases (mem_oppositeRays_cones_iff hi hv σ).mp hσ with rfl | rfl | h
          · have hface := (isRegularCone_posRayCone hi hv).salient.bot_isFaceOf
            refine ⟨faceAffineChartMap R hi hface y, ?_⟩
            rw [← hy, ← Scheme.Hom.comp_apply,
              (oppositeRays hi hv).faceAffineChartMap_comp_affineChartι R
                (τ := ⟨⊥, hσ⟩) (σ := ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩) hface]
          · exact ⟨y, hy.symm⟩
          · exact (hneg h).elim
        rcases exists_chartH_or_chartX_of_blowupToBase_pos R hi hv m hmv c e he p hz.choose_spec
          with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨0, q, hq⟩
        · exact ⟨1, q, hq⟩)

/-- The `0`-th chart of `elemTransCover` is `chartH`. -/
@[simp]
theorem elemTransCover_f_zero (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    (elemTransCover R hi hv m hmv c e he).f (0 : Fin 3) = chartH R hi hv m hmv c e he :=
  (rfl)

/-- The `1`-st chart of `elemTransCover` is `chartX`. -/
@[simp]
theorem elemTransCover_f_one (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    (elemTransCover R hi hv m hmv c e he).f (1 : Fin 3) = chartX R hi hv m hmv c e he :=
  (rfl)

/-- The `2`-nd chart of `elemTransCover` is `chartNeg`. -/
@[simp]
theorem elemTransCover_f_two (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    (elemTransCover R hi hv m hmv c e he).f (2 : Fin 3) = chartNeg R hi hv m hmv c :=
  (rfl)

end Atlas

end TauCeti.ElementaryTransformation
