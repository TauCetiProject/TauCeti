/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.OppositeRays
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

This file sets up the blowup `X = Bl_Z P`. Given a character `e : N →+ ℤ` with `e v = 1`, it
constructs the affine open cover `TauCeti.ElementaryTransformation.elemTransCover` by the two
positive-ray blowup charts
(`chartH` and `chartX`) and the negative-ray chart (`chartNeg`), together with the structure
morphism compatibilities and the opposite-ray blowup symmetry `blowupNegIsoPosNeg`.

Write `x` for the ray monomial `rayMonomial e` and `h_+ = 1 + c z^m` for the binomial on the
positive ray chart. The coordinates `u = x/h_+` (`chartU` on `chartH`) and `s = h_+/x`
(`chartS` on `chartX`) satisfy `h_+ u = x` and `x s = h_+`. When `m ≠ 0`, `s` is a
nonzerodivisor, as shown by `isSMulRegular_chartS`.

## References

* P. Hacking and S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, §3.2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits AddMonoidAlgebra TauCeti.AlgebraicGeometry
open scoped AlgebraMonoidAlgebra TauCeti.Toric

namespace TauCeti.ElementaryTransformation

open Toric Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i)
  {v : N} (hv : IsPrimitive v)

/-- The canonical isomorphism between the toric schemes of `oppositeRays hi hv.neg` and
`oppositeRays hi hv`. -/
noncomputable def finiteFanSchemeOppositeRaysNegIso :
    (oppositeRays hi hv.neg).finiteFanScheme R ≅ (oppositeRays hi hv).finiteFanScheme R :=
  eqToIso (congrArg (fun Φ ↦ Φ.finiteFanScheme R) (oppositeRays_neg hi hv))

/-- Composing a chart inclusion with `finiteFanSchemeOppositeRaysNegIso.inv` gives the
corresponding chart inclusion for the fan with the generator reversed. -/
@[simp]
theorem affineChartι_finiteFanSchemeOppositeRaysNegIso_inv (σ : (oppositeRays hi hv).cones) :
    (oppositeRays hi hv).affineChartι R σ ≫ (finiteFanSchemeOppositeRaysNegIso R hi hv).inv =
      (oppositeRays hi hv.neg).affineChartι R
        ⟨σ.val, (oppositeRays_neg hi hv).symm ▸ σ.property⟩ := by
  have : ∀ {Φ₁ Φ₂ : Fan i} (h : Φ₁ = Φ₂) (τ : Φ₂.cones),
      Φ₂.affineChartι R τ ≫ (eqToIso (congrArg (fun Φ ↦ Φ.finiteFanScheme R) h)).inv =
        Φ₁.affineChartι R ⟨τ.val, h.symm ▸ τ.property⟩ := by
    rintro Φ₁ _ rfl τ; simp
  exact this (oppositeRays_neg hi hv) σ

/-- A chart of the fan for `-v` maps to the chart of the fan for `v` indexed by the same cone. -/
@[simp]
theorem affineChartι_finiteFanSchemeOppositeRaysNegIso_hom (σ : (oppositeRays hi hv.neg).cones) :
    (oppositeRays hi hv.neg).affineChartι R σ ≫ (finiteFanSchemeOppositeRaysNegIso R hi hv).hom =
      (oppositeRays hi hv).affineChartι R ⟨σ.val, oppositeRays_neg hi hv ▸ σ.property⟩ := by
  apply (cancel_mono (finiteFanSchemeOppositeRaysNegIso R hi hv).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    affineChartι_finiteFanSchemeOppositeRaysNegIso_inv]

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
  refine (congrArg (Scheme.IdealSheafData.comap _)
    ((oppositeRays hi hv).affineChartOpenCover_trans R f)).trans ?_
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

/-- Reversing the ray generator preserves the binomial ideal sheaf. -/
theorem comap_binomialIdeal_finiteFanSchemeOppositeRaysNegIso_inv (m : N →+ ℤ)
    (hmv : m v = 0) (c : Rˣ) :
    (binomialIdeal R hi hv.neg m (by simp [hmv]) c).comap
        (finiteFanSchemeOppositeRaysNegIso R hi hv).inv = binomialIdeal R hi hv m hmv c := by
  refine Scheme.IdealSheafData.ext_of_comap_iSup_opensRange_eq_top
    ((oppositeRays hi hv).affineChartι R) ?_ fun σ ↦ ?_
  · apply top_unique
    intro x _
    obtain ⟨σ, y, rfl⟩ := (oppositeRays hi hv).exists_affineChartι_apply_eq R x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨σ, ⟨y, rfl⟩⟩
  · rw [← Scheme.IdealSheafData.comap_comp, affineChartι_finiteFanSchemeOppositeRaysNegIso_inv,
      comap_binomialIdeal, comap_binomialIdeal, binomial_def, binomial_def]

/-- For `m ≠ 0`, the binomial `1 + c z^m` is a nonzerodivisor on every affine chart of
`oppositeRays hi hv`. -/
theorem isSMulRegular_binomial (m : N →+ ℤ) (hmv : m v = 0) (hm : m ≠ 0) (c : Rˣ)
    (σ : (oppositeRays hi hv).cones) :
    IsSMulRegular (affineChartRing R hi σ.val) (binomial R hi hv m hmv c σ) := by
  rw [binomial_def]
  exact TauCeti.AddMonoidAlgebra.isSMulRegular_one_add_single_of_uniqueSums
    (fun h ↦ hm (congrArg Subtype.val h))

/-- For `m ≠ 0`, `binomialIdeal` cuts out an effective Cartier divisor on `X_{Φ,R}`. In
particular, when `R` is a field and `m` is primitive in `v^⊥` (so `m ≠ 0`), `H = V(1 + c z^m)` is
a hypersurface. -/
theorem isEffectiveCartier_binomialIdeal (m : N →+ ℤ) (hmv : m v = 0) (hm : m ≠ 0) (c : Rˣ) :
    (binomialIdeal R hi hv m hmv c).IsEffectiveCartier := by
  refine Scheme.IdealSheafData.isEffectiveCartier_of_forall_exists_isOpenImmersion _ fun x ↦ ?_
  obtain ⟨σ, y, hy⟩ := (oppositeRays hi hv).exists_affineChartι_apply_eq R x
  refine ⟨_, (oppositeRays hi hv).affineChartι R σ, inferInstance, ⟨y, hy⟩, ?_⟩
  rw [comap_binomialIdeal, Scheme.IdealSheafData.ofIdealSpec, Ideal.map_span,
    Set.image_singleton]
  exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_ΓSpecIso_inv
    (isSMulRegular_binomial R hi hv m hmv hm c σ)

private noncomputable def boundaryIdealPosPiece
    (σ : (oppositeRays hi hv).cones) : (affineChart R hi σ.val).IdealSheafData := by
  classical
  have hiv : i v ≠ 0 := hv.map_ne_zero hi.injective
  exact if hσ : σ.val = rayCone i v then
    Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi σ.val))
      (hσ ▸ rayChartIdeal hi (isRegularCone_rayCone hi hv).toIsToricCone R (rayConeRay hiv))
  else ⊤

private theorem boundaryIdealPosPiece_pos :
    boundaryIdealPosPiece R hi hv ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩ =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi (rayCone i v)))
        (rayChartIdeal hi (isRegularCone_rayCone hi hv).toIsToricCone R
          (rayConeRay (hv.map_ne_zero hi.injective))) := by
  classical
  dsimp only [boundaryIdealPosPiece]
  split_ifs with h
  · rfl
  · exact absurd rfl h

private theorem boundaryIdealPosPiece_of_ne {σ : (oppositeRays hi hv).cones}
    (hσ : σ.val ≠ rayCone i v) :
    boundaryIdealPosPiece R hi hv σ = ⊤ := by
  classical
  dsimp only [boundaryIdealPosPiece]
  split_ifs with h
  · exact absurd h hσ
  · rfl

private theorem boundaryIdealPos_trans_bot {hiv : i v ≠ 0}
    (hbot : (⟨⊥, bot_mem_oppositeRays hi hv⟩ : (oppositeRays hi hv).cones) ≤
      ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) :
    (Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi (rayCone i v)))
        (rayChartIdeal hi (isRegularCone_rayCone hi hv).toIsToricCone R
          (rayConeRay hiv))).comap
        (faceAffineChartMap R hi ((oppositeRays hi hv).isFaceOf_of_le
          (rayCone_mem_oppositeRays hi hv) (bot_mem_oppositeRays hi hv) hbot)) = ⊤ := by
  refine (comap_ofIdealSpec_face R hi hv hbot _).trans ?_
  obtain ⟨e', he'⟩ := isPrimitive_def.mp hv
  let e : N →+ ℤ := e'.toAddMonoidHom
  have he : e v = 1 := he'
  rw [rayChartIdeal_rayConeRay_eq_span_singleton R hi hv e he, Ideal.map_span, Set.image_singleton]
  have hunit : IsUnit ((faceAffineChartRingMap R hi ((oppositeRays hi hv).isFaceOf_of_le
      (rayCone_mem_oppositeRays hi hv) (bot_mem_oppositeRays hi hv) hbot)).toRingHom
        (rayMonomial R hi e he)) :=
    IsLocalization.Away.algebraMap_isUnit
      (S := affineChartRing R hi (⊥ : PointedCone ℝ V)) (rayMonomial R hi e he)
  rw [Ideal.span_singleton_eq_top.mpr hunit, Scheme.IdealSheafData.ofIdealSpec_top]

private theorem boundaryIdealPos_trans {τ σ : ((oppositeRays hi hv).affineChartOpenCover R).I₀}
    (f : τ ⟶ σ) :
    (boundaryIdealPosPiece R hi hv σ).comap
        (((oppositeRays hi hv).affineChartOpenCover R).trans f) =
      boundaryIdealPosPiece R hi hv τ := by
  refine (congrArg (Scheme.IdealSheafData.comap _)
    ((oppositeRays hi hv).affineChartOpenCover_trans R f)).trans ?_
  have hle : τ.val ≤ σ.val := leOfHom f
  by_cases hσ : σ.val = rayCone i v <;> by_cases hτ : τ.val = rayCone i v
  · rcases τ with ⟨τ₀, hτ₀⟩; rcases σ with ⟨σ₀, hσ₀⟩
    dsimp only at hσ hτ hle; subst hσ hτ
    have hself : faceAffineChartMap R hi ((oppositeRays hi hv).isFaceOf_of_le hσ₀ hτ₀ hle) =
        𝟙 _ := by rw [faceAffineChartMap_def]; simp
    rw [hself]
    exact Scheme.IdealSheafData.comap_id _
  · rw [boundaryIdealPosPiece_of_ne R hi hv hτ]
    rcases τ with ⟨τ₀, hτ₀⟩; rcases σ with ⟨σ₀, hσ₀⟩
    dsimp only at hσ hτ hle; subst hσ
    have hbot : τ₀ = ⊥ :=
      (eq_bot_or_eq_rayCone_of_le hi hv hτ₀ hle).resolve_right hτ
    subst hbot
    rw [boundaryIdealPosPiece_pos]
    exact boundaryIdealPos_trans_bot R hi hv hle
  · exact (hσ (eq_rayCone_of_rayCone_le hi hv σ.property (hτ ▸ hle))).elim
  · rw [boundaryIdealPosPiece_of_ne R hi hv hσ, boundaryIdealPosPiece_of_ne R hi hv hτ]
    exact Scheme.IdealSheafData.comap_top _

/-- The ideal sheaf of the boundary divisor `D_v` on `X_{Φ,R}`: the ray ideal on `rayCone i v`,
and `⊤` elsewhere. -/
noncomputable def boundaryIdealPos :
    ((oppositeRays hi hv).finiteFanScheme R).IdealSheafData :=
  Scheme.IdealSheafData.glueOfLocallyDirected ((oppositeRays hi hv).affineChartOpenCover R)
    (boundaryIdealPosPiece R hi hv) (boundaryIdealPos_trans R hi hv)

private theorem comap_boundaryIdealPos (σ : (oppositeRays hi hv).cones) :
    (boundaryIdealPos R hi hv).comap ((oppositeRays hi hv).affineChartι R σ) =
      boundaryIdealPosPiece R hi hv σ :=
  Scheme.IdealSheafData.comap_glueOfLocallyDirected ((oppositeRays hi hv).affineChartOpenCover R)
    (boundaryIdealPosPiece R hi hv) (boundaryIdealPos_trans R hi hv) σ

/-- Restriction of `boundaryIdealPos` to the positive ray chart `U_+`. -/
@[simp]
theorem comap_boundaryIdealPos_pos :
    (boundaryIdealPos R hi hv).comap
        ((oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi (rayCone i v)))
        (rayChartIdeal hi (isRegularCone_rayCone hi hv).toIsToricCone R
          (rayConeRay (hv.map_ne_zero hi.injective))) := by
  rw [comap_boundaryIdealPos, boundaryIdealPosPiece_pos]

/-- Restriction of `boundaryIdealPos` to the dense torus chart `U_⊥` is trivial (`⊤`). -/
@[simp]
theorem comap_boundaryIdealPos_bot :
    (boundaryIdealPos R hi hv).comap
        ((oppositeRays hi hv).affineChartι R ⟨⊥, bot_mem_oppositeRays hi hv⟩) = ⊤ := by
  rw [comap_boundaryIdealPos]
  exact boundaryIdealPosPiece_of_ne R hi hv
    (rayCone_ne_bot (hv.map_ne_zero hi.injective)).symm

/-- Restriction of `boundaryIdealPos` to the negative ray chart `U_-` is trivial (`⊤`). -/
@[simp]
theorem comap_boundaryIdealPos_neg :
    (boundaryIdealPos R hi hv).comap ((oppositeRays hi hv).affineChartι R
      ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) = ⊤ := by
  rw [comap_boundaryIdealPos]
  exact boundaryIdealPosPiece_of_ne R hi hv
    (rayCone_neg_ne_rayCone (hv.map_ne_zero hi.injective))

/-- The ideal sheaf of the boundary divisor `D_{-v}` on `X_{Φ,R}`. -/
noncomputable def boundaryIdealNeg :
    ((oppositeRays hi hv).finiteFanScheme R).IdealSheafData :=
  (boundaryIdealPos R hi hv.neg).comap (finiteFanSchemeOppositeRaysNegIso R hi hv).inv

/-- Restriction of `boundaryIdealNeg` to the positive ray chart `U_+` is trivial (`⊤`). -/
@[simp]
theorem comap_boundaryIdealNeg_pos :
    (boundaryIdealNeg R hi hv).comap
        ((oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) =
      ⊤ := by
  rw [boundaryIdealNeg, ← Scheme.IdealSheafData.comap_comp,
    affineChartι_finiteFanSchemeOppositeRaysNegIso_inv, comap_boundaryIdealPos]
  exact boundaryIdealPosPiece_of_ne R hi hv.neg
    (rayCone_neg_ne_rayCone (hv.map_ne_zero hi.injective)).symm

/-- Restriction of `boundaryIdealNeg` to the dense torus chart `U_⊥` is trivial (`⊤`). -/
@[simp]
theorem comap_boundaryIdealNeg_bot :
    (boundaryIdealNeg R hi hv).comap
        ((oppositeRays hi hv).affineChartι R ⟨⊥, bot_mem_oppositeRays hi hv⟩) = ⊤ := by
  rw [boundaryIdealNeg, ← Scheme.IdealSheafData.comap_comp,
    affineChartι_finiteFanSchemeOppositeRaysNegIso_inv]
  exact comap_boundaryIdealPos_bot R hi hv.neg

/-- Restriction of `boundaryIdealNeg` to the negative ray chart `U_-`. -/
@[simp]
theorem comap_boundaryIdealNeg_neg :
    (boundaryIdealNeg R hi hv).comap ((oppositeRays hi hv).affineChartι R
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi (rayCone i (-v))))
        (rayChartIdeal hi (isRegularCone_rayCone hi hv.neg).toIsToricCone R
          (rayConeRay (hv.neg.map_ne_zero hi.injective))) := by
  rw [boundaryIdealNeg, ← Scheme.IdealSheafData.comap_comp,
    affineChartι_finiteFanSchemeOppositeRaysNegIso_inv]
  exact comap_boundaryIdealPos_pos R hi hv.neg

/-- The ideal sheaf of the blowup center `Z = D_v ∩ H` on `X_{Φ,R}` (of codimension two when `R`
is a field and `m` is primitive in `v^⊥`). -/
noncomputable def centerIdealPos (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    ((oppositeRays hi hv).finiteFanScheme R).IdealSheafData :=
  boundaryIdealPos R hi hv ⊔ binomialIdeal R hi hv m hmv c

/-- The positive center is defined by the sum of the boundary and binomial ideal sheaves. -/
theorem centerIdealPos_def (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    centerIdealPos R hi hv m hmv c = boundaryIdealPos R hi hv ⊔ binomialIdeal R hi hv m hmv c :=
  (rfl)

/-- The ideal sheaf of the opposite blowup center `Z' = D_{-v} ∩ H` on `X_{Φ,R}` (of codimension
two when `R` is a field and `m` is primitive in `v^⊥`). -/
noncomputable def centerIdealNeg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    ((oppositeRays hi hv).finiteFanScheme R).IdealSheafData :=
  boundaryIdealNeg R hi hv ⊔ binomialIdeal R hi hv m hmv c

/-- The negative center is defined by the sum of the boundary and binomial ideal sheaves. -/
theorem centerIdealNeg_def (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    centerIdealNeg R hi hv m hmv c = boundaryIdealNeg R hi hv ⊔ binomialIdeal R hi hv m hmv c :=
  (rfl)

/-- Pulling back `centerIdealPos` for `-v` along
`finiteFanSchemeOppositeRaysNegIso.inv` gives `centerIdealNeg`. -/
theorem comap_centerIdealPos_finiteFanSchemeOppositeRaysNegIso_inv (m : N →+ ℤ)
    (hmv : m v = 0) (c : Rˣ) :
    (centerIdealPos R hi hv.neg m (by simp [hmv]) c).comap
        (finiteFanSchemeOppositeRaysNegIso R hi hv).inv = centerIdealNeg R hi hv m hmv c := by
  rw [centerIdealPos, Scheme.IdealSheafData.comap_sup, ← boundaryIdealNeg,
    comap_binomialIdeal_finiteFanSchemeOppositeRaysNegIso_inv, centerIdealNeg]

/-- Restriction of `centerIdealNeg` to the positive ray chart `U_+` is trivial (`⊤`). -/
@[simp]
theorem comap_centerIdealNeg_pos (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    (centerIdealNeg R hi hv m hmv c).comap
        ((oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) =
      ⊤ := by
  simp [centerIdealNeg]

/-- The canonical isomorphism `Bl_{Z'} P ≅ Bl_{Z(-v)} P(-v)` induced by
`finiteFanSchemeOppositeRaysNegIso`. -/
noncomputable def blowupNegIsoPosNeg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    (centerIdealNeg R hi hv m hmv c).blowup ≅
      (centerIdealPos R hi hv.neg m (by simp [hmv]) c).blowup :=
  Scheme.IdealSheafData.blowupIso (finiteFanSchemeOppositeRaysNegIso R hi hv).symm
    (comap_centerIdealPos_finiteFanSchemeOppositeRaysNegIso_inv R hi hv m hmv c).symm

/-- Compatibility of `blowupNegIsoPosNeg` with the structure morphisms to `P`. -/
@[reassoc (attr := simp)]
theorem blowupNegIsoPosNeg_hom_blowupToBase (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    (blowupNegIsoPosNeg R hi hv m hmv c).hom ≫
        (centerIdealPos R hi hv.neg m (by simp [hmv]) c).blowupToBase =
      (centerIdealNeg R hi hv m hmv c).blowupToBase ≫
        (finiteFanSchemeOppositeRaysNegIso R hi hv).inv :=
  Scheme.IdealSheafData.blowupIso_hom_blowupToBase (finiteFanSchemeOppositeRaysNegIso R hi hv).symm
    (comap_centerIdealPos_finiteFanSchemeOppositeRaysNegIso_inv R hi hv m hmv c).symm

/-- The inverse blowup isomorphism lies over `finiteFanSchemeOppositeRaysNegIso.hom`. -/
@[reassoc (attr := simp)]
theorem blowupNegIsoPosNeg_inv_blowupToBase (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    (blowupNegIsoPosNeg R hi hv m hmv c).inv ≫ (centerIdealNeg R hi hv m hmv c).blowupToBase =
      (centerIdealPos R hi hv.neg m (by simp [hmv]) c).blowupToBase ≫
        (finiteFanSchemeOppositeRaysNegIso R hi hv).hom :=
  Scheme.IdealSheafData.blowupIso_inv_blowupToBase (finiteFanSchemeOppositeRaysNegIso R hi hv).symm
    (comap_centerIdealPos_finiteFanSchemeOppositeRaysNegIso_inv R hi hv m hmv c).symm

end Ideals

/-! ### Affine blowup atlas for `Bl_Z P` -/

section Atlas

/-- The center ideal on the positive ray chart: `I_Z = (x, h_+)`. -/
noncomputable abbrev centerChartIdeal (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    Ideal (affineChartRing R hi (rayCone i v)) :=
  Ideal.span {rayMonomial R hi e he,
    binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩}

/-- Restriction of `centerIdealPos` to the positive ray chart `U_+`. -/
theorem comap_centerIdealPos_pos (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    (centerIdealPos R hi hv m hmv c).comap ((oppositeRays hi hv).affineChartι R
        ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi (rayCone i v)))
        (centerChartIdeal R hi hv m hmv c e he) := by
  have hray := rayChartIdeal_rayConeRay_eq_span_singleton R hi hv
    (hiv := hv.map_ne_zero hi.injective) e he
  rw [centerIdealPos, Scheme.IdealSheafData.comap_sup, comap_boundaryIdealPos_pos,
    comap_binomialIdeal, hray, ← Scheme.IdealSheafData.ofIdealSpec_sup, centerChartIdeal,
    Ideal.span_insert, sup_comm]

/-- Restriction of `centerIdealPos` to the negative ray chart `U_-` is trivial (`⊤`). -/
@[simp]
theorem comap_centerIdealPos_neg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    (centerIdealPos R hi hv m hmv c).comap
        ((oppositeRays hi hv).affineChartι R
          ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) = ⊤ := by
  simp [centerIdealPos]

/-- Restriction of `centerIdealNeg` to the negative ray chart `U_-`. -/
theorem comap_centerIdealNeg_neg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e (-v) = 1) :
    (centerIdealNeg R hi hv m hmv c).comap ((oppositeRays hi hv).affineChartι R
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi (rayCone i (-v))))
        (centerChartIdeal R hi hv.neg m (by simp [hmv]) c e he) := by
  rw [← comap_centerIdealPos_finiteFanSchemeOppositeRaysNegIso_inv,
    ← Scheme.IdealSheafData.comap_comp,
    affineChartι_finiteFanSchemeOppositeRaysNegIso_inv]
  exact comap_centerIdealPos_pos R hi hv.neg m (by simp [hmv]) c e he

private noncomputable abbrev posChartProjToBlowup (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    Proj (reesAlgebra.grade (centerChartIdeal R hi hv m hmv c e he)) ⟶
      (centerIdealPos R hi hv m hmv c).blowup :=
  (centerIdealPos R hi hv m hmv c).blowupChartSpec
    ((oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
    (comap_centerIdealPos_pos R hi hv m hmv c e he)

/-- The `h`-chart of `X = (centerIdealPos ...).blowup`: the affine blowup chart over `U_+` where
`h_+ = 1 + c z^m` (`binomial R hi hv m hmv c ⟨rayCone i v, _⟩`) generates the pulled-back center
ideal `(x, h_+)` (`centerChartIdeal`). It is `Spec` of the affine blowup algebra inside `A_+[1/h_+]`
mapping to the open set `D₊(h_+ t)` of `Bl_Z P` over `U_+`. -/
noncomputable def chartH (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    Spec (.of ((centerChartIdeal R hi hv m hmv c e he).affineBlowup
      (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
      (Localization.Away (binomial R hi hv m hmv c
        ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)))) ⟶
      (centerIdealPos R hi hv m hmv c).blowup :=
  affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
    (Localization.Away (binomial R hi hv m hmv c
      ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩))
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) ≫
    posChartProjToBlowup R hi hv m hmv c e he

/-- The `h`-chart inclusion factors through the restriction of the blowup over `U_+`. -/
theorem chartH_def (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    chartH R hi hv m hmv c e he =
      affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
        (Localization.Away (binomial R hi hv m hmv c
          ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩))
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) ≫
      (centerIdealPos R hi hv m hmv c).blowupChartSpec
        ((oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
        (comap_centerIdealPos_pos R hi hv m hmv c e he) :=
  (rfl)

instance (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    IsOpenImmersion (chartH R hi hv m hmv c e he) := by
  dsimp only [chartH]
  infer_instance

/-- Structure morphism compatibility of `chartH` with `blowupToBase`. -/
@[reassoc (attr := simp)]
theorem chartH_blowupToBase (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    chartH R hi hv m hmv c e he ≫ (centerIdealPos R hi hv m hmv c).blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap (affineChartRing R hi (rayCone i v))
        ((centerChartIdeal R hi hv m hmv c e he).affineBlowup
          (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
          (Localization.Away (binomial R hi hv m hmv c
            ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩))))) ≫
        (oppositeRays hi hv).affineChartι R
          ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩ := by
  rw [chartH_def, Category.assoc, Scheme.IdealSheafData.blowupChartSpec_blowupToBase,
    affineBlowupι_toSpecCoeff_assoc]

/-- The affine coordinate ring of the `x`-chart of `X = (centerIdealPos ...).blowup`. -/
noncomputable abbrev chartXRing (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    Subalgebra (affineChartRing R hi (rayCone i v))
      (affineChartRing R hi (⊥ : PointedCone ℝ V)) :=
  (centerChartIdeal R hi hv m hmv c e he).affineBlowup
    (rayMonomial R hi e he) (affineChartRing R hi (⊥ : PointedCone ℝ V))

/-- The `x`-chart of `X = (centerIdealPos ...).blowup`, using `A_⊥` as the localization of `A_+`
away from `x`. -/
noncomputable def chartX (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    Spec (.of (chartXRing R hi hv m hmv c e he)) ⟶
      (centerIdealPos R hi hv m hmv c).blowup :=
  affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
    (affineChartRing R hi (⊥ : PointedCone ℝ V))
    (Ideal.subset_span (Set.mem_insert _ _)) ≫
    posChartProjToBlowup R hi hv m hmv c e he

/-- The `x`-chart inclusion factors through the restriction of the blowup over `U_+`. -/
theorem chartX_def (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    chartX R hi hv m hmv c e he =
      affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
        (affineChartRing R hi (⊥ : PointedCone ℝ V))
        (Ideal.subset_span (Set.mem_insert _ _)) ≫
      (centerIdealPos R hi hv m hmv c).blowupChartSpec
        ((oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
        (comap_centerIdealPos_pos R hi hv m hmv c e he) :=
  (rfl)

instance (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    IsOpenImmersion (chartX R hi hv m hmv c e he) := by
  dsimp only [chartX]
  infer_instance

/-- Structure morphism compatibility of `chartX` with `blowupToBase`. -/
@[reassoc (attr := simp)]
theorem chartX_blowupToBase (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    chartX R hi hv m hmv c e he ≫ (centerIdealPos R hi hv m hmv c).blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap (affineChartRing R hi (rayCone i v))
        (chartXRing R hi hv m hmv c e he))) ≫
        (oppositeRays hi hv).affineChartι R
          ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩ := by
  rw [chartX_def, Category.assoc, Scheme.IdealSheafData.blowupChartSpec_blowupToBase,
    affineBlowupι_toSpecCoeff_assoc]

/-- The negative-ray chart of `X = (centerIdealPos ...).blowup`, isomorphic to `U_-`. -/
noncomputable def chartNeg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    affineChart R hi (rayCone i (-v)) ⟶ (centerIdealPos R hi hv m hmv c).blowup :=
  (centerIdealPos R hi hv m hmv c).blowupLift
    ((oppositeRays hi hv).affineChartι R
      ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩)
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
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ :=
  (centerIdealPos R hi hv m hmv c).blowupLift_blowupToBase _ _

/-- Open range of `chartNeg` inside `Bl_Z P`. -/
theorem opensRange_chartNeg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    (chartNeg R hi hv m hmv c).opensRange =
      (centerIdealPos R hi hv m hmv c).blowupToBase ⁻¹ᵁ
        ((oppositeRays hi hv).affineChartι R
          ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩).opensRange :=
  Scheme.IdealSheafData.opensRange_blowupLift _ _ _

private theorem exists_chartH_or_chartX_of_blowupToBase_pos (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) (p : (centerIdealPos R hi hv m hmv c).blowup) {z}
    (hz : (centerIdealPos R hi hv m hmv c).blowupToBase p =
      (oppositeRays hi hv).affineChartι R
        ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩ z) :
    (∃ q, chartH R hi hv m hmv c e he q = p) ∨ (∃ q, chartX R hi hv m hmv c e he q = p) := by
  have hp : p ∈ (posChartProjToBlowup R hi hv m hmv c e he).opensRange := by
    rw [Scheme.IdealSheafData.opensRange_blowupChartSpec]
    exact ⟨z, hz.symm⟩
  obtain ⟨w, rfl⟩ := hp
  have hcov : (affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
        (Localization.Away (binomial R hi hv m hmv c
          ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩))
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))).opensRange ⊔
      (affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
        (affineChartRing R hi (⊥ : PointedCone ℝ V))
        (Ideal.subset_span (Set.mem_insert (rayMonomial R hi e he) _))).opensRange = ⊤ := by
    simp_rw [opensRange_affineBlowupι]
    rw [sup_comm]
    exact sup_basicOpen_monomialDegreeOne_span_pair _ _
  rcases TopologicalSpace.Opens.mem_sup.mp (hcov.ge (Set.mem_univ w)) with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact Or.inl ⟨q, by rw [chartH, Scheme.Hom.comp_apply, hq]⟩
  · exact Or.inr ⟨q, by rw [chartX, Scheme.Hom.comp_apply, hq]⟩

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
        (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
        (Localization.Away (binomial R hi hv m hmv c
          ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩))))
    | 1 => Spec (.of (chartXRing R hi hv m hmv c e he))
    | 2 => affineChart R hi (rayCone i (-v))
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
      by_cases hneg : σ = rayCone i (-v)
      · subst hneg
        obtain ⟨w, hw⟩ : p ∈ (chartNeg R hi hv m hmv c).opensRange := by
          rw [opensRange_chartNeg]; exact ⟨y, hy⟩
        exact ⟨2, w, hw⟩
      · have hz : ∃ z, (centerIdealPos R hi hv m hmv c).blowupToBase p =
            (oppositeRays hi hv).affineChartι R
              ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩ z := by
          have hcones := (mem_oppositeRays_cones_iff hi hv σ).mp hσ
          rw [← or_assoc] at hcones
          rcases hcones.resolve_right hneg with rfl | rfl
          · have hface := (isRegularCone_rayCone hi hv).salient.bot_isFaceOf
            refine ⟨faceAffineChartMap R hi hface y, ?_⟩
            rw [← hy, ← Scheme.Hom.comp_apply,
              (oppositeRays hi hv).faceAffineChartMap_comp_affineChartι R
                (τ := ⟨⊥, hσ⟩) (σ := ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) hface]
          · exact ⟨y, hy.symm⟩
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

variable (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1)

/-- The affine coordinate ring of the `h`-chart of `Bl_Z P`, inside `A_+[1/h_+]`. -/
noncomputable abbrev chartHRing :
    Subalgebra (affineChartRing R hi (rayCone i v))
      (Localization.Away (binomial R hi hv m hmv c
        ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)) :=
  (centerChartIdeal R hi hv m hmv c e he).affineBlowup
    (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
    (Localization.Away (binomial R hi hv m hmv c
      ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩))

/-- The object of the cover at index zero is the spectrum of the `h`-chart ring. -/
theorem elemTransCover_X_zero : (elemTransCover R hi hv m hmv c e he).X (0 : Fin 3) =
    Spec (.of (chartHRing R hi hv m hmv c e he)) := (rfl)

/-- The object of the cover at index one is the spectrum of the `x`-chart ring. -/
theorem elemTransCover_X_one : (elemTransCover R hi hv m hmv c e he).X (1 : Fin 3) =
    Spec (.of (chartXRing R hi hv m hmv c e he)) := (rfl)

/-- The object of the cover at index two is the negative ray chart. -/
theorem elemTransCover_X_two : (elemTransCover R hi hv m hmv c e he).X (2 : Fin 3) =
    affineChart R hi (rayCone i (-v)) := (rfl)

/-- The blowup coordinate `u = x / h_+` on the `h`-chart of `Bl_Z P`. -/
noncomputable def chartU : chartHRing R hi hv m hmv c e he :=
  ⟨TauCeti.Localization.divBy (rayMonomial R hi e he)
      (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩),
    Ideal.divBy_mem_affineBlowup (Ideal.subset_span (Set.mem_insert _ _))⟩

/-- The blowup coordinate `s = h_+ / x` on the `x`-chart of `Bl_Z P`. -/
noncomputable def chartS : chartXRing R hi hv m hmv c e he :=
  ⟨TauCeti.Localization.divBy
      (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
      (rayMonomial R hi e he),
    Ideal.divBy_mem_affineBlowup (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩

theorem chartU_def :
    chartU R hi hv m hmv c e he =
      ⟨TauCeti.Localization.divBy (rayMonomial R hi e he)
          (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩),
        Ideal.divBy_mem_affineBlowup (Ideal.subset_span (Set.mem_insert _ _))⟩ := (rfl)

@[simp] theorem coe_chartU :
    (chartU R hi hv m hmv c e he).val = TauCeti.Localization.divBy (rayMonomial R hi e he)
      (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) := (rfl)

theorem chartS_def :
    chartS R hi hv m hmv c e he =
      ⟨TauCeti.Localization.divBy
          (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
          (rayMonomial R hi e he),
        Ideal.divBy_mem_affineBlowup (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩ := (rfl)

@[simp] theorem coe_chartS :
    (chartS R hi hv m hmv c e he).val = TauCeti.Localization.divBy
      (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
      (rayMonomial R hi e he) := (rfl)

/-- Defining relation `h_+ · u = x` on the `h`-chart. -/
@[simp] theorem binomial_mul_chartU :
    algebraMap (affineChartRing R hi (rayCone i v)) (chartHRing R hi hv m hmv c e he)
        (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) *
      chartU R hi hv m hmv c e he =
    algebraMap (affineChartRing R hi (rayCone i v)) (chartHRing R hi hv m hmv c e he)
      (rayMonomial R hi e he) :=
  Subtype.ext (TauCeti.Localization.algebraMap_mul_divBy _ _)

/-- Defining relation `x · s = h_+` on the `x`-chart. -/
@[simp] theorem rayMonomial_mul_chartS :
    algebraMap (affineChartRing R hi (rayCone i v)) (chartXRing R hi hv m hmv c e he)
        (rayMonomial R hi e he) *
      chartS R hi hv m hmv c e he =
    algebraMap (affineChartRing R hi (rayCone i v)) (chartXRing R hi hv m hmv c e he)
      (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) :=
  Subtype.ext (TauCeti.Localization.algebraMap_mul_divBy _ _)

/-- The chart coordinate `s` is a nonzerodivisor when `m ≠ 0`. -/
theorem isSMulRegular_chartS (hm : m ≠ 0) :
    IsSMulRegular (chartXRing R hi hv m hmv c e he) (chartS R hi hv m hmv c e he) := by
  let := rayToBotAlgebra R hi v
  have h := Ideal.isSMulRegular_algebraMap_affineBlowup
    (I := centerChartIdeal R hi hv m hmv c e he) (a := rayMonomial R hi e he)
    (S := affineChartRing R hi (⊥ : PointedCone ℝ V))
    (isSMulRegular_binomial R hi hv m hmv hm c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
  rw [← rayMonomial_mul_chartS] at h
  exact h.of_mul

/-- Reversing the chosen ray leaves the binomial on the negative chart unchanged. -/
theorem binomial_opposite :
    binomial R hi hv.neg m (by simp [hmv]) c
      ⟨rayCone i (-v), rayCone_mem_oppositeRays hi hv.neg⟩ =
      binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ := by
  simp [binomial_def]

/-- Along a map through the negative ray chart, the opposite center `Z' = D_{-v} ∩ H`
pulls back to the ideal generated by the images of the negative ray monomial and the binomial. -/
theorem comap_centerIdealNeg_specMap {B : Type u} [CommRing B] [Algebra R B]
    (φ : affineChartRing R hi (rayCone i (-v)) →ₐ[R] B) :
    (centerIdealNeg R hi hv m hmv c).comap
      (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (oppositeRays hi hv).affineChartι R
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of B)
        (Ideal.span {φ (rayMonomial R hi (v := -v) (-e) (by simp [he])),
          φ (binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩)}) := by
  rw [Scheme.IdealSheafData.comap_comp,
    comap_centerIdealNeg_neg R hi hv m hmv c (-e) (by simp [he]),
    Scheme.IdealSheafData.comap_ofIdealSpec, CommRingCat.hom_ofHom, centerChartIdeal,
    Ideal.map_span, Set.image_pair, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    binomial_opposite R hi hv m hmv c]

/-- The two positive charts agree on functions pulled back from the base on their overlap. -/
theorem chartHX_agree_on_base {P : Scheme.{u}}
    (p₀ : P ⟶ Spec (.of (chartHRing R hi hv m hmv c e he)))
    (p₁ : P ⟶ Spec (.of (chartXRing R hi hv m hmv c e he)))
    (hcond : p₀ ≫ chartH R hi hv m hmv c e he = p₁ ≫ chartX R hi hv m hmv c e he)
    (x : affineChartRing R hi (rayCone i v)) :
      p₀.specHomRingHom (algebraMap (affineChartRing R hi (rayCone i v))
        (chartHRing R hi hv m hmv c e he) x) =
      p₁.specHomRingHom (algebraMap (affineChartRing R hi (rayCone i v))
        (chartXRing R hi hv m hmv c e he) x) := by
    have h := congrArg (· ≫ (centerIdealPos R hi hv m hmv c).blowupToBase) hcond
    simp only [Category.assoc, chartH_blowupToBase, chartX_blowupToBase] at h
    rw [← Category.assoc, ← Category.assoc] at h
    simpa only [Scheme.Hom.specHomRingHom_comp_SpecMap, RingHom.comp_apply] using congrArg
      (fun g ↦ g.specHomRingHom x)
      ((cancel_mono ((oppositeRays hi hv).affineChartι R
        ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)).mp h)

end Atlas

/-- Torus factorization and coordinate identities on a positive chart's overlap with the
negative ray chart of the blowup. -/
structure ChartNegOverlap
    (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    {B : Type u} [CommRing B] [Algebra (affineChartRing R hi (rayCone i v)) B]
    [Algebra R B]
    (f : Spec (.of B) ⟶ (centerIdealPos R hi hv m hmv c).blowup) where
  /-- The map from the overlap to the torus. -/
  torusMap : pullback f (chartNeg R hi hv m hmv c) ⟶ affineChart R hi ⊥
  /-- Functions from the positive ray chart can be evaluated through the torus map. -/
  positive_apply (x : affineChartRing R hi (rayCone i v)) :
    (pullback.fst f (chartNeg R hi hv m hmv c)).specHomRingHom (algebraMap _ B x) =
      torusMap.specHomRingHom (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i v) x)
  /-- Functions from the negative ray chart can be evaluated through the torus map. -/
  negative_apply (x : affineChartRing R hi (rayCone i (-v))) :
    (pullback.snd f (chartNeg R hi hv m hmv c)).specHomRingHom x =
      torusMap.specHomRingHom (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i (-v)) x)
  /-- The two projections agree on scalars from the base ring. -/
  algebraMap_apply (r : R) :
    (pullback.fst f (chartNeg R hi hv m hmv c)).specHomRingHom (algebraMap R B r) =
      (pullback.snd f (chartNeg R hi hv m hmv c)).specHomRingHom (algebraMap R _ r)
  /-- Evaluations of the centre binomial from the two ray charts agree. -/
  binomial_apply :
    (pullback.fst f (chartNeg R hi hv m hmv c)).specHomRingHom (algebraMap _ B
        (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)) =
      (pullback.snd f (chartNeg R hi hv m hmv c)).specHomRingHom
        (binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩)

/-- On the overlap of a positive chart with the negative chart, both evaluations factor
through the torus and agree on scalars and the binomial defining the centre. -/
noncomputable def chartNegOverlap
    (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    {B : Type u} [CommRing B] [Algebra (affineChartRing R hi (rayCone i v)) B]
    [Algebra R B] [IsScalarTower R (affineChartRing R hi (rayCone i v)) B]
    {f : Spec (.of B) ⟶ (centerIdealPos R hi hv m hmv c).blowup}
    (hf : f ≫ (centerIdealPos R hi hv m hmv c).blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap (affineChartRing R hi (rayCone i v)) B)) ≫
        (oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) :
    ChartNegOverlap R hi hv m hmv c f := by
  let p₁ := pullback.fst f (chartNeg R hi hv m hmv c)
  let p₂ := pullback.snd f (chartNeg R hi hv m hmv c)
  have hbase : (p₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap _ B))) ≫
        (oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩ =
      p₂ ≫ (oppositeRays hi hv).affineChartι R
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ := by
    simpa only [Category.assoc, hf, chartNeg_blowupToBase] using
      congrArg (· ≫ (centerIdealPos R hi hv m hmv c).blowupToBase)
        (pullback.condition (f := f) (g := chartNeg R hi hv m hmv c))
  let q := (isPullback_affineChartι_pos_neg R hi hv).lift _ _ hbase
  have hpos (x : affineChartRing R hi (rayCone i v)) :
      p₁.specHomRingHom (algebraMap _ B x) =
        q.specHomRingHom (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i v) x) := by
    have h := congrArg (fun g ↦ g.specHomRingHom x)
      ((isPullback_affineChartι_pos_neg R hi hv).lift_fst _ _ hbase)
    rw [specHomRingHom_comp_faceAffineChartMap, Scheme.Hom.specHomRingHom_comp_SpecMap] at h
    exact h.symm
  have hneg (x : affineChartRing R hi (rayCone i (-v))) :
      p₂.specHomRingHom x =
        q.specHomRingHom (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i (-v)) x) := by
    have h := congrArg (fun g ↦ g.specHomRingHom x)
      ((isPullback_affineChartι_pos_neg R hi hv).lift_snd _ _ hbase)
    rw [specHomRingHom_comp_faceAffineChartMap] at h; exact h.symm
  refine ⟨q, hpos, hneg, ?_, ?_⟩
  · intro r
    rw [IsScalarTower.algebraMap_apply R (affineChartRing R hi (rayCone i v)) B,
      hpos, hneg, AlgHom.commutes, AlgHom.commutes]
  rw [hpos, hneg,
    faceAffineChartRingMap_binomial R hi hv m hmv c (τ := ⟨⊥, bot_mem_oppositeRays hi hv⟩)
      (σ :=
        ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) (show (⊥ : PointedCone ℝ V) ≤ _ from bot_le),
    faceAffineChartRingMap_binomial R hi hv m hmv c (τ := ⟨⊥, bot_mem_oppositeRays hi hv⟩)
      (σ :=
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩)
        (show (⊥ : PointedCone ℝ V) ≤ _ from bot_le)]

end TauCeti.ElementaryTransformation
