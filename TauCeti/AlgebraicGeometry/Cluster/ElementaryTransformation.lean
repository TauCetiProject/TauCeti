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
(`TauCeti.ElementaryTransformation.isSMulRegular_binomialEq`) and `binomialIdeal` cuts out an
effective Cartier divisor (`TauCeti.ElementaryTransformation.isEffectiveCartier_binomialIdeal`). In
the roadmap §4.5 setting where `R` is a field and `m ∈ v^⊥` is primitive (hence `m ≠ 0`), `P` is a
toric `ℙ¹`-bundle over `(N / ℤv) ⊗ 𝔾_m`, `H` is the hypersurface (the closure of `{1 + c z^m = 0}`
in the dense torus), and `Z = D_v ∩ H` and `Z' = D_{-v} ∩ H` have codimension two in `P`.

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

/-- The canonical isomorphism between the toric schemes of `oppositeRays hi hv.neg` and
`oppositeRays hi hv`. -/
noncomputable def oppIso :
    (oppositeRays hi hv.neg).finiteFanScheme R ≅ (oppositeRays hi hv).finiteFanScheme R :=
  eqToIso (congrArg (fun Φ ↦ Φ.finiteFanScheme R) (oppositeRays_neg hi hv))

private theorem affineChartι_oppIso_inv (σ : (oppositeRays hi hv).cones) :
    (oppositeRays hi hv).affineChartι R σ ≫ (oppIso R hi hv).inv =
      (oppositeRays hi hv.neg).affineChartι R
        ⟨σ.val, (oppositeRays_neg hi hv).symm ▸ σ.property⟩ := by
  have : ∀ {Φ₁ Φ₂ : Fan i} (h : Φ₁ = Φ₂) (τ : Φ₂.cones),
      Φ₂.affineChartι R τ ≫ (eqToIso (congrArg (fun Φ ↦ Φ.finiteFanScheme R) h)).inv =
        Φ₁.affineChartι R ⟨τ.val, h.symm ▸ τ.property⟩ := by
    rintro Φ₁ _ rfl τ; simp
  exact this (oppositeRays_neg hi hv) σ

/-- The ideal sheaf on `Spec (.of A)` associated to an ideal `K : Ideal A`. -/
noncomputable abbrev specIdeal (A : Type u) [CommRing A] (K : Ideal A) :
    (Spec (.of A)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (K.map (Scheme.ΓSpecIso (.of A)).inv.hom)

private theorem specIdeal_top (A : Type u) [CommRing A] : specIdeal A ⊤ = ⊤ := by
  ext U : 2
  simp [specIdeal, Ideal.map_top]

private theorem specIdeal_sup (A : Type u) [CommRing A] (I J : Ideal A) :
    specIdeal A (I ⊔ J) = specIdeal A I ⊔ specIdeal A J := by
  ext U : 2
  simp [specIdeal, Ideal.map_sup]

private theorem comap_specIdeal {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (K : Ideal A) :
    (specIdeal A K).comap (Spec.map (CommRingCat.ofHom φ)) = specIdeal B (K.map φ) :=
  Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv (CommRingCat.ofHom φ) K

/-! ### Ideal sheaves on `P = X_{Φ,R}` -/

section Ideals

/-- The character `e` viewed in `dualSemigroup hi (posRayCone i v)`. -/
noncomputable def ePos (e : N →+ ℤ) (he : e v = 1) : dualSemigroup hi (posRayCone i v) :=
  ⟨e, (mem_dualSemigroup_posRayCone_iff hi v e).mpr (by omega)⟩

/-- The monomial generator `x = z^e` of the ray ideal on `posRayCone i v`. -/
noncomputable abbrev xMon (e : N →+ ℤ) (he : e v = 1) : affineChartRing R hi (posRayCone i v) :=
  single (ePos hi e he) 1

private theorem posRayCone_ne_bot (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    posRayCone i v ≠ ⊥ := by
  intro h
  have hiv : i v ∈ (⊥ : PointedCone ℝ V) := h ▸ mem_posRayCone_self i v
  exact hv.ne_zero (hi.injective (by simpa using hiv))

private theorem posRayCone_neg_ne_pos (hi : IsIntegralLattice i) {v : N} (hv : IsPrimitive v) :
    posRayCone i (-v) ≠ posRayCone i v := fun h ↦
  posRayCone_ne_bot hi hv (by rw [← posRayCone_inf_neg hi hv.ne_zero, h, inf_idem])

private theorem rayChartIdeal_posRayCone_eq_span (hi : IsIntegralLattice i) {v : N}
    (hv : IsPrimitive v) {hiv : i v ≠ 0} (e : N →+ ℤ) (he : e v = 1) :
    rayChartIdeal hi (isRegularCone_posRayCone hi hv).toIsToricCone R (posRayConeRay hiv) =
      Ideal.span {xMon R hi e he} := by
  have hmem : i v ∈ (posRayConeRay hiv).toPointedCone := by
    rw [toPointedCone_posRayConeRay hiv]
    exact mem_posRayCone_self i v
  have hpg' : IsPrimitiveGenerator i (posRayConeRay hiv) v :=
    isPrimitiveGenerator_iff.mpr ⟨hmem, hv⟩
  have hpg : primitiveGenerator hi (isRegularCone_posRayCone hi hv).toIsToricCone
      (posRayConeRay hiv) = v :=
    (hpg'.eq_primitiveGenerator hi (isRegularCone_posRayCone hi hv).toIsToricCone).symm
  exact rayChartIdeal_eq_span_singleton hi (isRegularCone_posRayCone hi hv).toIsToricCone R
    (toPointedCone_posRayConeRay hiv) (ePos hi e he) (by simp [ePos, hpg, he])

private theorem comap_specIdeal_face {τ σ : (oppositeRays hi hv).cones} (h : τ ≤ σ)
    (K : Ideal (affineChartRing R hi σ.val)) :
    (specIdeal (affineChartRing R hi σ.val) K).comap
        (faceAffineChartMap R hi ((oppositeRays hi hv).isFaceOf_of_le σ.property τ.property h)) =
      specIdeal (affineChartRing R hi τ.val) (K.map (faceAffineChartRingMap R hi
        ((oppositeRays hi hv).isFaceOf_of_le σ.property τ.property h)).toRingHom) := by
  rw [faceAffineChartMap_def, comap_specIdeal]

/-- The binomial equation `1 + c z^m` on a cone `σ` of `oppositeRays hi hv`. -/
noncomputable def binomialEq (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (σ : (oppositeRays hi hv).cones) : affineChartRing R hi σ.val :=
  1 + single ⟨m, by
    rcases (mem_oppositeRays_cones_iff hi hv σ.val).mp σ.property with h | h | h <;> rw [h]
    · simp
    · exact (mem_dualSemigroup_posRayCone_iff hi v m).mpr (by omega)
    · exact (mem_dualSemigroup_negRayCone_iff hi v m).mpr (by omega)⟩ (c : R)

private theorem faceAffineChartRingMap_binomialEq (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    {τ σ : (oppositeRays hi hv).cones} (h : τ ≤ σ) :
    faceAffineChartRingMap R hi ((oppositeRays hi hv).isFaceOf_of_le σ.property τ.property h)
      (binomialEq R hi hv m hmv c σ) = binomialEq R hi hv m hmv c τ := by
  simp [binomialEq]
  rfl

private theorem binomialIdeal_trans (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    {τ σ : ((oppositeRays hi hv).affineChartOpenCover R).I₀} (f : τ ⟶ σ) :
    (specIdeal (affineChartRing R hi σ.val)
        (Ideal.span {binomialEq R hi hv m hmv c σ})).comap
        (((oppositeRays hi hv).affineChartOpenCover R).trans f) =
      specIdeal (affineChartRing R hi τ.val) (Ideal.span {binomialEq R hi hv m hmv c τ}) := by
  have htr : ((oppositeRays hi hv).affineChartOpenCover R).trans f =
      faceAffineChartMap R hi
        ((oppositeRays hi hv).isFaceOf_of_le σ.property τ.property (leOfHom f)) := rfl
  refine (congrArg (Scheme.IdealSheafData.comap _) htr).trans ?_
  refine (comap_specIdeal_face R hi hv (leOfHom f) _).trans ?_
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (specIdeal _) (congrArg (fun a ↦ Ideal.span {a})
    (faceAffineChartRingMap_binomialEq R hi hv m hmv c (leOfHom f)))

/-- The ideal sheaf of the binomial zero subscheme `H = V(1 + c z^m)` on `X_{Φ,R}`. When `R` is a
field and `m` is primitive in `v^⊥`, this cuts out the hypersurface of roadmap §4.5 (the closure
of `{1 + c z^m = 0}` in the dense torus). -/
noncomputable def binomialIdeal (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    ((oppositeRays hi hv).finiteFanScheme R).IdealSheafData :=
  Scheme.IdealSheafData.glueOfLocallyDirected ((oppositeRays hi hv).affineChartOpenCover R)
    (fun σ ↦ specIdeal (affineChartRing R hi σ.val)
      (Ideal.span {binomialEq R hi hv m hmv c σ}))
    (binomialIdeal_trans R hi hv m hmv c)

/-- Restriction of `binomialIdeal` to any affine chart `U_σ`. -/
@[simp]
theorem comap_binomialIdeal (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (σ : (oppositeRays hi hv).cones) :
    (binomialIdeal R hi hv m hmv c).comap ((oppositeRays hi hv).affineChartι R σ) =
      specIdeal (affineChartRing R hi σ.val)
        (Ideal.span {binomialEq R hi hv m hmv c σ}) :=
  Scheme.IdealSheafData.comap_glueOfLocallyDirected
    ((oppositeRays hi hv).affineChartOpenCover R)
    (fun σ ↦ specIdeal (affineChartRing R hi σ.val)
      (Ideal.span {binomialEq R hi hv m hmv c σ}))
    (binomialIdeal_trans R hi hv m hmv c) σ

/-- For `m ≠ 0`, the binomial `1 + c z^m` is a nonzerodivisor on every affine chart of
`oppositeRays hi hv`. -/
theorem isSMulRegular_binomialEq (m : N →+ ℤ) (hmv : m v = 0) (hm : m ≠ 0) (c : Rˣ)
    (σ : (oppositeRays hi hv).cones) :
    IsSMulRegular (affineChartRing R hi σ.val) (binomialEq R hi hv m hmv c σ) := by
  have hmem : m ∈ dualSemigroup hi σ.val := by
    rcases (mem_oppositeRays_cones_iff hi hv σ.val).mp σ.property with h | h | h <;> rw [h]
    · simp
    · exact (mem_dualSemigroup_posRayCone_iff hi v m).mpr (by omega)
    · exact (mem_dualSemigroup_negRayCone_iff hi v m).mpr (by omega)
  let m' : dualSemigroup hi σ.val := ⟨m, hmem⟩
  have hm' : m' ≠ 0 := fun h ↦ hm (congrArg Subtype.val h)
  change IsSMulRegular (affineChartRing R hi σ.val) (1 + single m' (c : R))
  intro f g hfg
  rw [← sub_eq_zero]
  set d : affineChartRing R hi σ.val := f - g
  have hd0 : (1 + single m' (c : R)) * d = 0 := by
    simpa [d, mul_sub, sub_eq_zero] using hfg
  by_contra hd
  classical
  let A : Finset (dualSemigroup hi σ.val) := {0, m'}
  obtain ⟨a, haA, b, hb, hu⟩ := UniqueSums.uniqueAdd_of_nonempty
    (A := A) (B := d.coeff.support) ⟨0, by simp [A]⟩
    (Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hd))
  have hcoeff : ((1 + single m' (c : R)) * d).coeff (a + b) = 0 := by rw [hd0]; rfl
  rw [add_mul, one_mul, coeff_add, Finsupp.coe_add, Pi.add_apply] at hcoeff
  rcases Finset.mem_insert.mp haA with rfl | ha_mem
  · rw [zero_add] at hcoeff
    have hmul : (single m' (c : R) * d).coeff b = 0 := by
      rw [coeff_mul, coeff_single, Finsupp.sum_single_index (by simp),
        Finsupp.sum, Finset.sum_eq_zero]
      intro b' hb'
      have hne : m' + b' ≠ b := fun h ↦
        hm' (hu (by simp [A]) hb' (h.trans (zero_add b).symm)).1
      simp [hne]
    rw [hmul, add_zero] at hcoeff
    exact Finsupp.mem_support_iff.mp hb hcoeff
  · rw [Finset.mem_singleton] at ha_mem
    subst ha_mem
    have hd0' : d.coeff (m' + b) = 0 := by
      by_contra hc
      exact hm' (hu (by simp [A]) (Finsupp.mem_support_iff.mpr hc) (zero_add _)).1.symm
    have hmul : (single m' (c : R) * d).coeff (m' + b) = (c : R) * d.coeff b :=
      coeff_single_mul_eq_mul_coeff b fun _ _ ↦ add_right_inj m'
    rw [hd0', zero_add, hmul] at hcoeff
    exact Finsupp.mem_support_iff.mp hb (c.isUnit.mul_right_eq_zero.mp hcoeff)

/-- For `m ≠ 0`, `binomialIdeal` cuts out an effective Cartier divisor on `X_{Φ,R}`. In
particular, in the roadmap §4.5 setting (`R` a field and `m` primitive in `v^⊥`, so `m ≠ 0`),
`H = V(1 + c z^m)` is a hypersurface. -/
theorem isEffectiveCartier_binomialIdeal (m : N →+ ℤ) (hmv : m v = 0) (hm : m ≠ 0) (c : Rˣ) :
    (binomialIdeal R hi hv m hmv c).IsEffectiveCartier := by
  refine Scheme.IdealSheafData.isEffectiveCartier_of_forall_exists_isOpenImmersion _ fun x ↦ ?_
  obtain ⟨σ, y, hy⟩ := (oppositeRays hi hv).exists_affineChartι_apply_eq R x
  refine ⟨_, (oppositeRays hi hv).affineChartι R σ, inferInstance, ⟨y, hy⟩, ?_⟩
  rw [comap_binomialIdeal, specIdeal, Ideal.map_span, Set.image_singleton]
  exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_ΓSpecIso_inv
    (isSMulRegular_binomialEq R hi hv m hmv hm c σ)

private noncomputable def boundaryIdealPosPiece
    (σ : (oppositeRays hi hv).cones) : (affineChart R hi σ.val).IdealSheafData := by
  classical
  have hiv : i v ≠ 0 := fun h ↦ hv.ne_zero (hi.injective (h.trans (map_zero i).symm))
  exact if hσ : σ.val = posRayCone i v then
    specIdeal (affineChartRing R hi σ.val)
      (hσ ▸ rayChartIdeal hi (isRegularCone_posRayCone hi hv).toIsToricCone R (posRayConeRay hiv))
  else ⊤

private theorem boundaryIdealPos_trans_bot {hiv : i v ≠ 0}
    (hbot : (⟨⊥, bot_mem_oppositeRays hi hv⟩ : (oppositeRays hi hv).cones) ≤
      ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩) :
    (specIdeal (affineChartRing R hi (posRayCone i v))
        (rayChartIdeal hi (isRegularCone_posRayCone hi hv).toIsToricCone R
          (posRayConeRay hiv))).comap
        (faceAffineChartMap R hi ((oppositeRays hi hv).isFaceOf_of_le
          (posRayCone_mem_oppositeRays hi hv) (bot_mem_oppositeRays hi hv) hbot)) = ⊤ := by
  refine (comap_specIdeal_face R hi hv hbot _).trans ?_
  obtain ⟨e', he'⟩ := isPrimitive_def.mp hv
  let e : N →+ ℤ := e'.toAddMonoidHom
  have he : e v = 1 := he'
  rw [rayChartIdeal_posRayCone_eq_span R hi hv e he, Ideal.map_span, Set.image_singleton]
  let hface := (isRegularCone_posRayCone hi hv).salient.bot_isFaceOf
  let := (faceAffineChartRingMap R hi hface).toRingHom.toAlgebra
  have : IsLocalization.Away (xMon R hi e he) (affineChartRing R hi (⊥ : PointedCone ℝ V)) :=
    isLocalization_away_faceAffineChartRingMap_posRay R hi hv he
  have hmem : xMon R hi e he ∈ Submonoid.powers (xMon R hi e he) := ⟨1, pow_one _⟩
  obtain ⟨u, hu⟩ := IsLocalization.map_units (affineChartRing R hi (⊥ : PointedCone ℝ V))
    ⟨xMon R hi e he, hmem⟩
  have hu' : (faceAffineChartRingMap R hi hface).toRingHom (xMon R hi e he) =
      (u : affineChartRing R hi (⊥ : PointedCone ℝ V)) := hu.symm
  have htop : Ideal.span {(faceAffineChartRingMap R hi hface).toRingHom (xMon R hi e he)} = ⊤ :=
    Ideal.span_singleton_eq_top.mpr (by rw [hu']; exact u.isUnit)
  rw [htop, specIdeal_top]

private theorem boundaryIdealPos_trans {τ σ : ((oppositeRays hi hv).affineChartOpenCover R).I₀}
    (f : τ ⟶ σ) :
    (boundaryIdealPosPiece R hi hv σ).comap
        (((oppositeRays hi hv).affineChartOpenCover R).trans f) =
      boundaryIdealPosPiece R hi hv τ := by
  classical
  have htr : ((oppositeRays hi hv).affineChartOpenCover R).trans f =
      faceAffineChartMap R hi
        ((oppositeRays hi hv).isFaceOf_of_le σ.property τ.property (leOfHom f)) := rfl
  have hle : τ.val ≤ σ.val := leOfHom f
  dsimp only [boundaryIdealPosPiece]
  by_cases hσ : σ.val = posRayCone i v <;> by_cases hτ : τ.val = posRayCone i v
  · rcases τ with ⟨τ₀, hτ₀⟩; rcases σ with ⟨σ₀, hσ₀⟩
    dsimp only at hσ hτ hle; subst hσ hτ
    have hself : faceAffineChartMap R hi ((oppositeRays hi hv).isFaceOf_of_le hσ₀ hτ₀ hle) =
        𝟙 _ := by rw [faceAffineChartMap_def]; simp
    simp only [↓reduceDIte]; rw [htr, hself]; exact Scheme.IdealSheafData.comap_id _
  · simp only [hσ, ↓reduceDIte, hτ]
    rcases τ with ⟨τ₀, hτ₀⟩; rcases σ with ⟨σ₀, hσ₀⟩
    dsimp only at hσ hτ hle; subst hσ
    have hbot : τ₀ = ⊥ := by
      rcases (mem_oppositeRays_cones_iff hi hv τ₀).mp hτ₀ with rfl | h | h
      · rfl
      · exact (hτ h).elim
      · exact le_antisymm (by
          rw [← posRayCone_inf_neg hi hv.ne_zero]; exact le_inf hle (h ▸ le_rfl)) bot_le
    subst hbot
    exact (congrArg (Scheme.IdealSheafData.comap _) htr).trans
      (boundaryIdealPos_trans_bot R hi hv hle)
  · exfalso
    rcases (mem_oppositeRays_cones_iff hi hv σ.val).mp σ.property with h | h | h
    · exact posRayCone_ne_bot hi hv (le_antisymm ((hτ ▸ hle).trans h.le) bot_le)
    · exact hσ h
    · exact posRayCone_ne_bot hi hv (le_antisymm (by
        rw [← posRayCone_inf_neg hi hv.ne_zero]; exact le_inf le_rfl (hτ ▸ h ▸ hle)) bot_le)
  · simp only [hσ, ↓reduceDIte, hτ]; exact Scheme.IdealSheafData.comap_top _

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
      specIdeal (affineChartRing R hi (posRayCone i v))
        (rayChartIdeal hi (isRegularCone_posRayCone hi hv).toIsToricCone R
          (posRayConeRay (fun h ↦ hv.ne_zero (hi.injective (h.trans (map_zero i).symm))))) := by
  classical
  refine (Scheme.IdealSheafData.comap_glueOfLocallyDirected
    ((oppositeRays hi hv).affineChartOpenCover R)
    (boundaryIdealPosPiece R hi hv) (boundaryIdealPos_trans R hi hv)
    ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩).trans ?_
  simp [boundaryIdealPosPiece]
  rfl

/-- Restriction of `boundaryIdealPos` to the dense torus chart `U_⊥` is trivial (`⊤`). -/
@[simp]
theorem comap_boundaryIdealPos_bot :
    (boundaryIdealPos R hi hv).comap
        ((oppositeRays hi hv).affineChartι R ⟨⊥, bot_mem_oppositeRays hi hv⟩) = ⊤ := by
  classical
  refine (Scheme.IdealSheafData.comap_glueOfLocallyDirected
    ((oppositeRays hi hv).affineChartOpenCover R)
    (boundaryIdealPosPiece R hi hv) (boundaryIdealPos_trans R hi hv)
    ⟨⊥, bot_mem_oppositeRays hi hv⟩).trans ?_
  simp [boundaryIdealPosPiece, (posRayCone_ne_bot hi hv).symm]
  rfl

/-- Restriction of `boundaryIdealPos` to the negative ray chart `U_-` is trivial (`⊤`). -/
@[simp]
theorem comap_boundaryIdealPos_neg :
    (boundaryIdealPos R hi hv).comap ((oppositeRays hi hv).affineChartι R
      ⟨posRayCone i (-v), negRayCone_mem_oppositeRays hi hv⟩) = ⊤ := by
  classical
  refine (Scheme.IdealSheafData.comap_glueOfLocallyDirected
    ((oppositeRays hi hv).affineChartOpenCover R)
    (boundaryIdealPosPiece R hi hv) (boundaryIdealPos_trans R hi hv)
    ⟨posRayCone i (-v), negRayCone_mem_oppositeRays hi hv⟩).trans ?_
  simp [boundaryIdealPosPiece, posRayCone_neg_ne_pos hi hv]
  rfl

/-- The ideal sheaf of the boundary divisor `D_{-v}` on `X_{Φ,R}`. -/
noncomputable def boundaryIdealNeg :
    ((oppositeRays hi hv).finiteFanScheme R).IdealSheafData :=
  (boundaryIdealPos R hi hv.neg).comap (oppIso R hi hv).inv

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
  change (binomialIdeal R hi hv.neg m (by simp [hmv]) c).comap
      ((oppositeRays hi hv.neg).affineChartι R σNeg) =
    (binomialIdeal R hi hv m hmv c).comap ((oppositeRays hi hv).affineChartι R σ')
  simp only [comap_binomialIdeal]
  rfl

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
  Ideal.span {xMon R hi e he,
    binomialEq R hi hv m hmv c ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩}

/-- Restriction of `centerIdealPos` to the positive ray chart `U_+`. -/
theorem comap_centerIdealPos_pos (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    (centerIdealPos R hi hv m hmv c).comap ((oppositeRays hi hv).affineChartι R
        ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩) =
      specIdeal (affineChartRing R hi (posRayCone i v))
        (centerChartIdeal R hi hv m hmv c e he) := by
  have hray := rayChartIdeal_posRayCone_eq_span R hi hv
    (hiv := fun h ↦ hv.ne_zero (hi.injective (h.trans (map_zero i).symm))) e he
  rw [centerIdealPos, Scheme.IdealSheafData.comap_sup, comap_boundaryIdealPos_pos,
    comap_binomialIdeal, hray, ← specIdeal_sup, centerChartIdeal,
    Ideal.span_insert, sup_comm]

/-- Restriction of `centerIdealPos` to the negative ray chart `U_-` is trivial (`⊤`). -/
@[simp]
theorem comap_centerIdealPos_neg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    (centerIdealPos R hi hv m hmv c).comap
        ((oppositeRays hi hv).affineChartι R
          ⟨posRayCone i (-v), negRayCone_mem_oppositeRays hi hv⟩) = ⊤ := by
  simp [centerIdealPos]

private noncomputable def projGradeIsoBlowup (A : Type u) [CommRing A] (K : Ideal A) :
    Proj (reesAlgebra.grade K) ≅ (specIdeal A K).blowup :=
  letI J := specIdeal A K
  { hom := J.blowupLift (Proj.toSpecCoeff (reesAlgebra.grade K)) (by
      rw [← affineBlowupExceptionalIdeal_def]
      exact isEffectiveCartier_affineBlowupExceptionalIdeal K)
    inv := projReesAlgebraLift K J.blowupToBase J.isEffectiveCartier_comap_blowupToBase
    hom_inv_id := projReesAlgebra_hom_ext
      (by
        rw [Category.assoc, projReesAlgebraLift_toSpecZero, ← toSpecCoeff_reesAlgebra,
          J.blowupLift_blowupToBase, Category.id_comp, toSpecCoeff_reesAlgebra])
      (by
        rw [Category.assoc, projReesAlgebraLift_toSpecZero, J.blowupLift_blowupToBase,
          ← affineBlowupExceptionalIdeal_def]
        exact isEffectiveCartier_affineBlowupExceptionalIdeal K)
    inv_hom_id := J.blowup_hom_ext
      (by
        rw [Category.assoc, J.blowupLift_blowupToBase, toSpecCoeff_reesAlgebra,
          projReesAlgebraLift_toSpecZero, Category.id_comp])
      (by
        rw [Category.assoc, J.blowupLift_blowupToBase, toSpecCoeff_reesAlgebra,
          projReesAlgebraLift_toSpecZero]
        exact J.isEffectiveCartier_comap_blowupToBase) }

private theorem projGradeIsoBlowup_hom_blowupToBase (A : Type u) [CommRing A] (K : Ideal A) :
    (projGradeIsoBlowup A K).hom ≫ (specIdeal A K).blowupToBase =
      Proj.toSpecCoeff (reesAlgebra.grade K) :=
  (specIdeal A K).blowupLift_blowupToBase _ _

private theorem isOpenImmersion_blowupMapOfEq {X X' : Scheme.{u}} {I : X.IdealSheafData}
    {g : X' ⟶ X} [IsOpenImmersion g] {J : X'.IdealSheafData} (h : J = I.comap g) :
    IsOpenImmersion (I.blowupMapOfEq h) := by
  subst J
  simp only [Scheme.IdealSheafData.blowupMapOfEq_rfl]
  infer_instance

private theorem opensRange_blowupMapOfEq {X X' : Scheme.{u}} {I : X.IdealSheafData}
    {g : X' ⟶ X} [IsOpenImmersion g] {J : X'.IdealSheafData} (h : J = I.comap g) :
    letI := isOpenImmersion_blowupMapOfEq h
    (I.blowupMapOfEq h).opensRange = I.blowupToBase ⁻¹ᵁ g.opensRange := by
  subst J
  ext p
  change p ∈ Set.range (I.blowupMapOfEq rfl).base ↔ _
  rw [Scheme.IdealSheafData.blowupMapOfEq_rfl]
  exact SetLike.ext_iff.mp (Scheme.IdealSheafData.opensRange_blowupMap I g) p

/-- The open immersion `Proj (grade I_Z) ⟶ (centerIdealPos ...).blowup`. -/
noncomputable def posChartProjToBlowup (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    Proj (reesAlgebra.grade (centerChartIdeal R hi hv m hmv c e he)) ⟶
      (centerIdealPos R hi hv m hmv c).blowup :=
  (projGradeIsoBlowup _ _).hom ≫
    (centerIdealPos R hi hv m hmv c).blowupMapOfEq
      (comap_centerIdealPos_pos R hi hv m hmv c e he).symm

instance (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    IsOpenImmersion (posChartProjToBlowup R hi hv m hmv c e he) :=
  letI : IsOpenImmersion ((centerIdealPos R hi hv m hmv c).blowupMapOfEq
      (comap_centerIdealPos_pos R hi hv m hmv c e he).symm) :=
    isOpenImmersion_blowupMapOfEq (comap_centerIdealPos_pos R hi hv m hmv c e he).symm
  @IsOpenImmersion.comp _ _ _ _ _ inferInstance this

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
    projGradeIsoBlowup_hom_blowupToBase]

/-- Open range of `posChartProjToBlowup` inside `Bl_Z P`. -/
theorem opensRange_posChartProjToBlowup (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    (posChartProjToBlowup R hi hv m hmv c e he).opensRange =
      (centerIdealPos R hi hv m hmv c).blowupToBase ⁻¹ᵁ
        ((oppositeRays hi hv).affineChartι R
          ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩).opensRange := by
  have h1 : IsOpenImmersion ((centerIdealPos R hi hv m hmv c).blowupMapOfEq
      (comap_centerIdealPos_pos R hi hv m hmv c e he).symm) :=
    isOpenImmersion_blowupMapOfEq (comap_centerIdealPos_pos R hi hv m hmv c e he).symm
  have h2 := @Scheme.Hom.opensRange_comp_of_isIso _ _ _ _ _
    (Iso.isIso_hom (projGradeIsoBlowup _ _)) h1
  exact h2.trans (opensRange_blowupMapOfEq (comap_centerIdealPos_pos R hi hv m hmv c e he).symm)

/-- `affineChartRing R hi ⊥` is a localization of `affineChartRing R hi (posRayCone i v)` away
from `xMon R hi e he`. -/
theorem isLocalization_away_xMon (e : N →+ ℤ) (he : e v = 1) :
    letI := (faceAffineChartRingMap R hi
      ((isRegularCone_posRayCone hi hv).salient.bot_isFaceOf)).toRingHom.toAlgebra
    IsLocalization.Away (xMon R hi e he) (affineChartRing R hi (⊥ : PointedCone ℝ V)) := by
  dsimp only [xMon, ePos]
  exact isLocalization_away_faceAffineChartRingMap_posRay R hi hv he

/-- The `h`-chart of `X = (centerIdealPos ...).blowup`. -/
noncomputable def chartH (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    Spec (.of ((centerChartIdeal R hi hv m hmv c e he).affineBlowup
      (binomialEq R hi hv m hmv c ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩)
      (Localization.Away (binomialEq R hi hv m hmv c
        ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩)))) ⟶
      (centerIdealPos R hi hv m hmv c).blowup :=
  affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
    (Localization.Away (binomialEq R hi hv m hmv c
      ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩))
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) ≫
    posChartProjToBlowup R hi hv m hmv c e he

instance (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    IsOpenImmersion (chartH R hi hv m hmv c e he) := by
  dsimp only [chartH]
  exact @IsOpenImmersion.comp _ _ _ _ _ (by infer_instance) inferInstance

/-- Structure morphism compatibility of `chartH` with `blowupToBase`. -/
@[reassoc (attr := simp)]
theorem chartH_blowupToBase (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    chartH R hi hv m hmv c e he ≫ (centerIdealPos R hi hv m hmv c).blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap (affineChartRing R hi (posRayCone i v))
        ((centerChartIdeal R hi hv m hmv c e he).affineBlowup
          (binomialEq R hi hv m hmv c ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩)
          (Localization.Away (binomialEq R hi hv m hmv c
            ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩))))) ≫
        (oppositeRays hi hv).affineChartι R
          ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩ := by
  dsimp only [chartH]
  rw [Category.assoc, posChartProjToBlowup_blowupToBase, affineBlowupι_toSpecCoeff_assoc]

/-- The affine coordinate ring of the `x`-chart of `X = (centerIdealPos ...).blowup`. -/
noncomputable abbrev chartXRing (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    letI := (faceAffineChartRingMap R hi
      ((isRegularCone_posRayCone hi hv).salient.bot_isFaceOf)).toRingHom.toAlgebra
    Subalgebra (affineChartRing R hi (posRayCone i v))
      (affineChartRing R hi (⊥ : PointedCone ℝ V)) :=
  letI := (faceAffineChartRingMap R hi
    ((isRegularCone_posRayCone hi hv).salient.bot_isFaceOf)).toRingHom.toAlgebra
  haveI := isLocalization_away_xMon R hi hv e he
  (centerChartIdeal R hi hv m hmv c e he).affineBlowup
    (xMon R hi e he) (affineChartRing R hi (⊥ : PointedCone ℝ V))

/-- The `x`-chart of `X = (centerIdealPos ...).blowup`, using `A_⊥` as the localization of `A_+`
away from `x`. -/
noncomputable def chartX (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    Spec (.of (chartXRing R hi hv m hmv c e he)) ⟶
      (centerIdealPos R hi hv m hmv c).blowup :=
  letI := (faceAffineChartRingMap R hi
    ((isRegularCone_posRayCone hi hv).salient.bot_isFaceOf)).toRingHom.toAlgebra
  haveI := isLocalization_away_xMon R hi hv e he
  affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
    (affineChartRing R hi (⊥ : PointedCone ℝ V))
    (Ideal.subset_span (Set.mem_insert _ _)) ≫
    posChartProjToBlowup R hi hv m hmv c e he

instance (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    IsOpenImmersion (chartX R hi hv m hmv c e he) := by
  let := (faceAffineChartRingMap R hi
    ((isRegularCone_posRayCone hi hv).salient.bot_isFaceOf)).toRingHom.toAlgebra
  have := isLocalization_away_xMon R hi hv e he
  dsimp only [chartX]
  exact @IsOpenImmersion.comp _ _ _ _ _ (by infer_instance) inferInstance

/-- Structure morphism compatibility of `chartX` with `blowupToBase`. -/
@[reassoc (attr := simp)]
theorem chartX_blowupToBase (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1) :
    letI := (faceAffineChartRingMap R hi
      ((isRegularCone_posRayCone hi hv).salient.bot_isFaceOf)).toRingHom.toAlgebra
    chartX R hi hv m hmv c e he ≫ (centerIdealPos R hi hv m hmv c).blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap (affineChartRing R hi (posRayCone i v))
        (chartXRing R hi hv m hmv c e he))) ≫
        (oppositeRays hi hv).affineChartι R
          ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩ := by
  let := (faceAffineChartRingMap R hi
    ((isRegularCone_posRayCone hi hv).salient.bot_isFaceOf)).toRingHom.toAlgebra
  have := isLocalization_away_xMon R hi hv e he
  dsimp only [chartX]
  rw [Category.assoc, posChartProjToBlowup_blowupToBase, affineBlowupι_toSpecCoeff_assoc]

/-- The negative-ray chart of `X = (centerIdealPos ...).blowup`, isomorphic to `U_-`. -/
noncomputable def chartNeg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    affineChart R hi (posRayCone i (-v)) ⟶ (centerIdealPos R hi hv m hmv c).blowup :=
  (centerIdealPos R hi hv m hmv c).blowupLift
    ((oppositeRays hi hv).affineChartι R ⟨posRayCone i (-v), negRayCone_mem_oppositeRays hi hv⟩)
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
        ⟨posRayCone i (-v), negRayCone_mem_oppositeRays hi hv⟩ :=
  (centerIdealPos R hi hv m hmv c).blowupLift_blowupToBase _ _

/-- Open range of `chartNeg` inside `Bl_Z P`. -/
theorem opensRange_chartNeg (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) :
    (chartNeg R hi hv m hmv c).opensRange =
      (centerIdealPos R hi hv m hmv c).blowupToBase ⁻¹ᵁ
        ((oppositeRays hi hv).affineChartι R
          ⟨posRayCone i (-v), negRayCone_mem_oppositeRays hi hv⟩).opensRange :=
  Scheme.IdealSheafData.opensRange_blowupLift _ _ _

private theorem exists_chartH_or_chartX_of_blowupToBase_pos (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) (p : (centerIdealPos R hi hv m hmv c).blowup) {z}
    (hz : (centerIdealPos R hi hv m hmv c).blowupToBase p =
      (oppositeRays hi hv).affineChartι R
        ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩ z) :
    (∃ q, chartH R hi hv m hmv c e he q = p) ∨ (∃ q, chartX R hi hv m hmv c e he q = p) := by
  let := (faceAffineChartRingMap R hi
    ((isRegularCone_posRayCone hi hv).salient.bot_isFaceOf)).toRingHom.toAlgebra
  have := isLocalization_away_xMon R hi hv e he
  have hp : p ∈ (posChartProjToBlowup R hi hv m hmv c e he).opensRange := by
    rw [opensRange_posChartProjToBlowup]; exact ⟨z, hz.symm⟩
  obtain ⟨w, rfl⟩ := hp
  have hcov : (affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
        (Localization.Away (binomialEq R hi hv m hmv c
          ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩))
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))).opensRange ⊔
      (affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
        (affineChartRing R hi (⊥ : PointedCone ℝ V))
        (Ideal.subset_span (Set.mem_insert (xMon R hi e he) _))).opensRange = ⊤ := by
    simp_rw [opensRange_affineBlowupι]
    rw [sup_comm]
    exact sup_basicOpen_monomialDegreeOne_span_pair _ _
  rcases TopologicalSpace.Opens.mem_sup.mp (hcov.ge (Set.mem_univ w)) with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact Or.inl ⟨q, congrArg (posChartProjToBlowup R hi hv m hmv c e he).base hq⟩
  · exact Or.inr ⟨q, congrArg (posChartProjToBlowup R hi hv m hmv c e he).base hq⟩

/-- The affine open cover of `X = (centerIdealPos ...).blowup` by `chartH`, `chartX`, and
`chartNeg`. -/
@[expose]
noncomputable def elemTransCover (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    (e : N →+ ℤ) (he : e v = 1) :
    ((centerIdealPos R hi hv m hmv c).blowup).OpenCover :=
  let X : Fin 3 → Scheme.{u}
    | 0 => Spec (.of ((centerChartIdeal R hi hv m hmv c e he).affineBlowup
        (binomialEq R hi hv m hmv c ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩)
        (Localization.Away (binomialEq R hi hv m hmv c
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
      rcases (mem_oppositeRays_cones_iff hi hv σ).mp hσ with rfl | rfl | rfl
      · have hface := (isRegularCone_posRayCone hi hv).salient.bot_isFaceOf
        have hz : (centerIdealPos R hi hv m hmv c).blowupToBase p =
            (oppositeRays hi hv).affineChartι R
              ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩
              (faceAffineChartMap R hi hface y) := by
          rw [← hy, ← Scheme.Hom.comp_apply,
            (oppositeRays hi hv).faceAffineChartMap_comp_affineChartι R
              (τ := ⟨⊥, hσ⟩) (σ := ⟨posRayCone i v, posRayCone_mem_oppositeRays hi hv⟩) hface]
        rcases exists_chartH_or_chartX_of_blowupToBase_pos R hi hv m hmv c e he p hz with
          ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨0, q, hq⟩
        · exact ⟨1, q, hq⟩
      · rcases exists_chartH_or_chartX_of_blowupToBase_pos R hi hv m hmv c e he p hy.symm with
          ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨0, q, hq⟩
        · exact ⟨1, q, hq⟩
      · obtain ⟨w, hw⟩ : p ∈ (chartNeg R hi hv m hmv c).opensRange := by
          rw [opensRange_chartNeg]; exact ⟨y, hy⟩
        exact ⟨2, w, hw⟩)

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
