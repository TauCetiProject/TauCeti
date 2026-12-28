/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# The relative affine line inside the relative projective line

Let `S` be a scheme over a commutative ring `R`. The relative affine line `𝔸¹_S`, here affine space
over `S` on the index type `ULift (Fin 1)`, embeds into the relative projective line
`S ×_R ℙ¹_R` as the preimage of the standard chart `D₊(X₀)`, by `s ↦ [1 : x]`. This is the open
immersion `AffineSpace.toProjectiveLine`. It is a compactification of `𝔸¹_S` relative to `S`, since
the projection `S ×_R ℙ¹_R ⟶ S` is proper.

Near the points at infinity the functions `x` and `x - 1` on `𝔸¹_S` differ by a unit: if `y = 1 / x`
is the coordinate of the other chart, then `x * (1 - y) = x - 1`, and `1 - y` has the value `1` at
infinity.

## Main declarations

* `AlgebraicGeometry.AffineSpace.lineChart`: the affine line over `Spec R` as the chart `D₊(X₀)`;
* `AlgebraicGeometry.AffineSpace.toProjectiveLine`: the open immersion of `𝔸¹_S` into `S ×_R ℙ¹_R`;
* `AlgebraicGeometry.AffineSpace.isPullback_toProjectiveLine`: it is the base change of the chart
  `D₊(X₀)` of `ℙ¹_R`;
* `AlgebraicGeometry.AffineSpace.opensRange_toProjectiveLine`: its image is the preimage of
  `D₊(X₀)`;
* `AlgebraicGeometry.AffineSpace.exists_isUnit_coord_mul_eq_coord_sub_one`: the functions `x` and
  `x - 1` differ by a unit near each point at infinity.
-/

public section

noncomputable section

open CategoryTheory Limits Polynomial TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AffineSpace

variable (R : Type u) [CommRing R]

/-- The affine line over `Spec R` as the chart `D₊(X₀)` of the projective line: the point with
coordinate `x` goes to `[1 : x]`. -/
def lineChart : 𝔸(ULift.{u} (Fin 1); Spec (.of R)) ⟶ projectiveLine R :=
  (SpecIso _ (.of R)).hom ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).toRingEquiv.symm.toRingHom) ≫
      projectiveLine.polynomialChartι R 0

/-- The map of spectra in the definition of `lineChart` comes from a ring isomorphism. -/
private instance : IsIso (Spec.map (CommRingCat.ofHom
    (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).toRingEquiv.symm.toRingHom)) :=
  inferInstanceAs (IsIso (Spec.map
    (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.hom))

instance : IsOpenImmersion (lineChart R) := by
  rw [lineChart]
  infer_instance

/-- The chart is over the base. -/
@[reassoc (attr := simp)]
lemma lineChart_over : lineChart R ≫ (projectiveLine R ↘ Spec (.of R)) =
    𝔸(ULift.{u} (Fin 1); Spec (.of R)) ↘ Spec (.of R) := by
  rw [lineChart, Category.assoc, Category.assoc, projectiveLine.polynomialChartι_over,
    ← Spec.map_comp, ← Iso.eq_inv_comp, SpecIso_inv_over]
  congr 1
  ext r
  simp

/-- The coordinate `X₁ / X₀` of the projective line restricts to the coordinate of the affine
line. -/
lemma lineChart_appLE_affineCoordinate
    (e : ⊤ ≤ lineChart R ⁻¹ᵁ Proj.basicOpen _ (projectiveLine.coord R 0)) :
    (lineChart R).appLE _ ⊤ e (projectiveLine.affineCoordinate R 0) = coord _ (.up 0) := by
  let φ := (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).toRingEquiv.symm.toRingHom
  let q := (SpecIso (ULift.{u} (Fin 1)) (.of R)).hom ≫ Spec.map (CommRingCat.ofHom φ)
  have hι := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R[X])).hom).injective
    ((projectiveLine.polynomialChartι_appLE_affineCoordinate R 0).trans
      (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of R[X])) (X : R[X])).symm)
  have hq : q.appTop ((Scheme.ΓSpecIso (.of R[X])).inv (X : R[X])) = coord _ (.up 0) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Spec.map_appTop_ΓSpecIso_inv]
    have hφ : CommRingCat.ofHom φ (X : R[X]) = MvPolynomial.X (.up 0) :=
      (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).symm_apply_eq.mpr
        (by simp [MvPolynomial.uniqueAlgEquiv_apply])
    rw [hφ, ← SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      Iso.hom_inv_id, Scheme.Hom.id_appTop, CommRingCat.id_apply]
  have h := Scheme.Hom.appLE_comp_appLE q (projectiveLine.polynomialChartι R 0) _ ⊤ ⊤
    (projectiveLine.top_le_polynomialChartι_preimage_basicOpen_coord R 0) le_top
  have hc := congr($h (projectiveLine.affineCoordinate R 0))
  rw [CommRingCat.comp_apply, hι] at hc
  -- `lineChart R` is by definition the composite of `q` with the chart
  exact hc.symm.trans ((congr($(Scheme.Hom.appLE_eq_app q (U := ⊤)) _)).trans hq)

/-- The image of the chart is the open `D₊(X₀)`. -/
lemma opensRange_lineChart :
    (lineChart R).opensRange = Proj.basicOpen _ (projectiveLine.coord R 0) := by
  rw [← projectiveLine.opensRange_polynomialChartι]
  simp only [lineChart, Scheme.Hom.opensRange_comp_of_isIso]

variable (S : Scheme.{u}) [S.Over (Spec (.of R))]

/-- The relative affine line as an open subscheme of the relative projective line `S ×_R ℙ¹_R`: the
point with coordinate `x` over `s` goes to `(s, [1 : x])`. -/
def toProjectiveLine :
    𝔸(ULift.{u} (Fin 1); S) ⟶ pullback (S ↘ Spec (.of R)) (projectiveLine R ↘ Spec (.of R)) :=
  pullback.lift (𝔸(ULift.{u} (Fin 1); S) ↘ S) (map _ (S ↘ Spec (.of R)) ≫ lineChart R)
    (by rw [Category.assoc, lineChart_over, map_over])

/-- The embedding of the relative affine line into the relative projective line is over the base. -/
@[reassoc (attr := simp)]
lemma toProjectiveLine_fst :
    toProjectiveLine R S ≫ pullback.fst _ _ = 𝔸(ULift.{u} (Fin 1); S) ↘ S :=
  pullback.lift_fst _ _ _

/-- The embedding of the relative affine line into the relative projective line is given by the
chart `D₊(X₀)` of `ℙ¹_R`. -/
@[reassoc (attr := simp)]
lemma toProjectiveLine_snd : toProjectiveLine R S ≫ pullback.snd _ _ =
    map _ (S ↘ Spec (.of R)) ≫ lineChart R :=
  pullback.lift_snd _ _ _

/-- The relative affine line is the preimage of the chart `D₊(X₀)` of `ℙ¹_R` in the relative
projective line. -/
lemma isPullback_toProjectiveLine :
    IsPullback (toProjectiveLine R S) (map _ (S ↘ Spec (.of R)))
      (pullback.snd (S ↘ Spec (.of R)) (projectiveLine R ↘ Spec (.of R))) (lineChart R) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := projectiveLine R ↘ Spec (.of R))
    (v₁₃ := S ↘ Spec (.of R)) ?_ (toProjectiveLine_snd R S) (IsPullback.of_hasPullback _ _)
  rw [toProjectiveLine_fst, lineChart_over]
  exact (isPullback_map _).flip

instance : IsOpenImmersion (toProjectiveLine R S) :=
  MorphismProperty.of_isPullback (isPullback_toProjectiveLine R S).flip inferInstance

/-- The image of the relative affine line is the preimage of the open `D₊(X₀)` of `ℙ¹_R`. -/
lemma opensRange_toProjectiveLine : (toProjectiveLine R S).opensRange =
    pullback.snd (S ↘ Spec (.of R)) (projectiveLine R ↘ Spec (.of R)) ⁻¹ᵁ
      Proj.basicOpen _ (projectiveLine.coord R 0) := by
  rw [← opensRange_lineChart]
  ext1
  simpa using (Scheme.image_preimage_eq_of_isPullback
    (isPullback_toProjectiveLine R S).flip Set.univ)

/-- The coordinate `X₁ / X₀` of the projective line restricts to the coordinate of the relative
affine line. -/
lemma toProjectiveLine_snd_appLE_affineCoordinate (V : 𝔸(ULift.{u} (Fin 1); S).Opens)
    (e : V ≤ (toProjectiveLine R S ≫ pullback.snd _ _) ⁻¹ᵁ
      Proj.basicOpen _ (projectiveLine.coord R 0)) :
    (toProjectiveLine R S ≫ pullback.snd _ _).appLE _ V e (projectiveLine.affineCoordinate R 0) =
      𝔸(ULift.{u} (Fin 1); S).presheaf.map (homOfLE le_top).op (coord S (.up 0)) := by
  have key (t) (ht : t = map _ (S ↘ Spec (.of R)) ≫ lineChart R)
      (e : V ≤ t ⁻¹ᵁ Proj.basicOpen _ (projectiveLine.coord R 0)) :
      t.appLE _ V e (projectiveLine.affineCoordinate R 0) =
        𝔸(ULift.{u} (Fin 1); S).presheaf.map (homOfLE le_top).op (coord S (.up 0)) := by
    subst ht
    have he : ⊤ ≤ lineChart R ⁻¹ᵁ Proj.basicOpen _ (projectiveLine.coord R 0) := by
      rw [← opensRange_lineChart, Scheme.Hom.preimage_opensRange]
    rw [← Scheme.Hom.appLE_comp_appLE _ _ _ ⊤ _ he le_top, CommRingCat.comp_apply,
      lineChart_appLE_affineCoordinate,
      ← Scheme.Hom.appLE_map _ (V := ⊤) le_top (homOfLE le_top).op, CommRingCat.comp_apply]
    exact congrArg _ ((congr($(Scheme.Hom.appLE_eq_app _ (U := ⊤)) _)).trans
      (map_appTop_coord _ _))
  exact key _ (toProjectiveLine_snd R S) e

/-- **The functions `x` and `x - 1` differ by a unit at infinity.** Each point of `S ×_R ℙ¹_R`
outside the relative affine line has an open neighbourhood `U` with a unit `a` such that
`x * a = x - 1` on the part of the affine line in `U`, where `x` is the coordinate. The unit is
`1 - y`, for the coordinate `y = 1 / x` at infinity. -/
theorem exists_isUnit_coord_mul_eq_coord_sub_one
    {z : ↥(pullback (S ↘ Spec (.of R)) (projectiveLine R ↘ Spec (.of R)))}
    (hz : z ∉ Set.range (toProjectiveLine R S)) :
    ∃ U : (pullback (S ↘ Spec (.of R)) (projectiveLine R ↘ Spec (.of R))).Opens, z ∈ U ∧
      ∃ a : Γ(pullback (S ↘ Spec (.of R)) (projectiveLine R ↘ Spec (.of R)), U), IsUnit a ∧
        𝔸(ULift.{u} (Fin 1); S).presheaf.map (homOfLE le_top).op (coord S (.up 0)) *
            (toProjectiveLine R S).app U a =
          𝔸(ULift.{u} (Fin 1); S).presheaf.map
            (homOfLE (le_top : toProjectiveLine R S ⁻¹ᵁ U ≤ ⊤)).op (coord S (.up 0) - 1) := by
  let P := pullback (S ↘ Spec (.of R)) (projectiveLine R ↘ Spec (.of R))
  let j := toProjectiveLine R S
  let q : P ⟶ projectiveLine R := pullback.snd _ _
  let D (i : Fin 2) := Proj.basicOpen
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (projectiveLine.coord R i)
  have hD : (lineChart R).opensRange = D 0 := opensRange_lineChart R
  let y : Γ(P, q ⁻¹ᵁ D 1) := q.app (D 1) (projectiveLine.affineCoordinate R 1)
  have hz0 : q z ∉ D 0 := fun h ↦
    hz ((opensRange_toProjectiveLine R S).ge h)
  have hz1 : q z ∈ D 1 := (TopologicalSpace.Opens.mem_sup.mp
    ((projectiveLine.basicOpen_coord_sup_eq_top R).ge trivial)).resolve_left hz0
  have hy : z ∉ P.basicOpen y := fun h ↦ by
    rw [← Scheme.preimage_basicOpen, projectiveLine.basicOpen_affineCoordinate,
      Proj.basicOpen_mul] at h
    exact hz0 h.1
  have hU : z ∈ P.basicOpen (1 - y) := by
    rw [Scheme.mem_basicOpen _ _ _ (show z ∈ q ⁻¹ᵁ D 1 from hz1)] at hy ⊢
    rw [map_sub, map_one]
    exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hy
  refine ⟨P.basicOpen (1 - y), hU, P.presheaf.map (homOfLE (P.basicOpen_le (1 - y))).op (1 - y),
    RingedSpace.isUnit_res_basicOpen _ (1 - y), ?_⟩
  let V := j ⁻¹ᵁ P.basicOpen (1 - y)
  have h1 : V ≤ (j ≫ q) ⁻¹ᵁ D 1 := j.preimage_mono (P.basicOpen_le _)
  have h0 : V ≤ (j ≫ q) ⁻¹ᵁ D 0 := fun x _ ↦ by
    rw [toProjectiveLine_snd, ← hD]
    exact ⟨_, (Scheme.Hom.comp_apply _ _ x).symm⟩
  have hx := toProjectiveLine_snd_appLE_affineCoordinate R S V h0
  have hy' : j.app _ (P.presheaf.map (homOfLE (P.basicOpen_le (1 - y))).op y) =
      (j ≫ q).appLE (D 1) V h1 (projectiveLine.affineCoordinate R 1) := by
    rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE,
      ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  have h01 : V ≤ (j ≫ q) ⁻¹ᵁ (D 0 ⊓ D 1) := le_inf h0 h1
  have hxy := congr((j ≫ q).appLE (D 0 ⊓ D 1) V h01
    $(projectiveLine.affineCoordinate_res_mul R (D 0 ⊓ D 1) inf_le_left inf_le_right))
  rw [map_mul, map_one, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
    Scheme.Hom.map_appLE, hx, ← hy'] at hxy
  rw [map_sub, map_sub, map_one, map_one, map_sub, map_one, mul_sub, mul_one]
  exact congrArg _ hxy

end AlgebraicGeometry.AffineSpace
