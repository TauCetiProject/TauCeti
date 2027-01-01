/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Northcott
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.SeparatesPoints
public import TauCeti.NumberTheory.Height.LineBundle.WeilHeight
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Ample
import TauCeti.NumberTheory.Height.GeneralizedGlobalField.Extension.NormalizedHeight
import TauCeti.NumberTheory.Height.Northcott
import TauCeti.NumberTheory.Height.Projectivization

/-!
# Northcott's theorem for ample line bundles

Let `K` be a number field, `Ω` an algebraic extension of `K`, for instance an algebraic closure,
and `X` a projective scheme over `K`. For an ample line bundle class `a` on `X`, every function
`h : X(Ω) → ℝ` in the Weil height class of `a` has the Northcott property for points of bounded
degree: for all `D` and `B`, only finitely many points of `X` with values in `Ω` are defined over a
subfield of degree at most `D` over `K` and have `h x ≤ B`
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.finite_setOf_le_of_mk_eq_weilHeight`). In
particular `h` is a Northcott function on the points of `X` with values in `K`
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.northcott_of_mk_eq_weilHeight`). The Weil height
is relative to `K`, that is `[K : ℚ]` times the absolute height, which does not affect finiteness.
Both statements hold for every representative of the height class, so they are unaffected by a
bounded change of the height function.

The proof reduces to projective space. If finitely many sections `s i` of a line bundle separate
the points of `X` over `K`, then a point is determined by its homogeneous coordinates for the
`s i` up to a common factor, and its height for the `s i` is the height of these coordinates. A
point defined over a subfield `F` of degree at most `D` over `K` has coordinates in `F`, of degree
at most `D [K : ℚ]` over `ℚ`, so Northcott's theorem for projective space over an algebraic
closure of `ℚ`, `TauCeti.finite_setOf_absoluteProjectiveTupleHeight_le`, leaves finitely many
such points of bounded height
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.SeparatesPointsOver.finite_setOf_sectionsHeight_le`).
A positive power `a ^ n` of an ample class has such separating sections, since they define an
immersion into projective space
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isImmersion_projectiveMap_of_isAmple`), and
`n h` differs from their height by a bounded function.

## References

* P. Deligne, *Preuve des conjectures de Tate et de Shafarevitch (d'après G. Faltings)*,
  Séminaire Bourbaki 616 (1983), §1.7 and Rappel 1.8.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Theorem 2.4.9, for projective
  space.
* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Theorem B.3.2.
-/

public section

open CategoryTheory AlgebraicGeometry Module Height.GeneralizedGlobalField
  TauCeti.SchemePointTopology

universe u

namespace TauCeti.AlgebraicGeometry

variable {K : Type u} [Field K] {X : Scheme.{u}} {Ω : Type u} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

namespace InvertibleSheaf.SeparatesPointsOver

/-- A point of `X` defined over an intermediate field `F` of `Ω / K` has a vector of homogeneous
coordinates with entries in `F`, whose height relative to `K` is its height for the sections. -/
private theorem exists_coordinates_mem [Height.GeneralizedGlobalField K] {ι : Type*} [Finite ι]
    {L : InvertibleSheaf X} {s : ι → Γ(L.obj, ⊤)} (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
    (F : IntermediateField K Ω) (y : Spec (.of F) ⟶ X) :
    ∃ r : ι → Ω, r ≠ 0 ∧ (∀ i, r i ∈ F) ∧
      (Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫ y).IsHomogeneousCoordinates L.obj s
        (fun i ↦ (Scheme.ΓSpecIso (.of Ω)).inv (r i)) ∧
      L.sectionsHeight K s (Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫ y) =
        normalizedHeight K r := by
  obtain ⟨w, hw⟩ := y.exists_isHomogeneousCoordinates_of_isLocalRing L s
  have hw' := hw.comp (Spec.map (CommRingCat.ofHom (algebraMap F Ω)))
  have hr (i : ι) : (Scheme.ΓSpecIso (.of Ω)).hom
      ((Spec.map (CommRingCat.ofHom (algebraMap F Ω))).appTop (w i)) =
      algebraMap F Ω ((Scheme.ΓSpecIso (.of F)).hom (w i)) :=
    congrArg (fun g ↦ g.hom (w i))
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap F Ω)))
  refine ⟨_, hw'.ΓSpecIso_hom_comp_ne_zero hs, fun i ↦ ?_, ?_, sectionsHeight_eq K hw'⟩
  · rw [hr]
    exact SetLike.coe_mem _
  · simpa using hw'

variable [NumberField K] [X.Over (Spec (.of K))] {ι : Type*} [Finite ι] {L : InvertibleSheaf X}
  {s : ι → Γ(L.obj, ⊤)}

/-- **Northcott's theorem for separating sections.** If finitely many sections `s i` of a line
bundle separate the points of a scheme `X` over a number field `K`, then for all `D`
and `B` only finitely many points of `X` with values in an algebraic extension `Ω` of `K` are
defined over an intermediate field of degree at most `D` over `K` and have height at most `B` for
the `s i`. -/
theorem finite_setOf_sectionsHeight_le (hs : L.SeparatesPointsOver s (X ↘ Spec (.of K)))
    (D : ℕ) (B : ℝ) :
    {x : Points (R := Ω) (X ↘ Spec (.of K)) |
      (∃ F : IntermediateField K Ω, FiniteDimensional K F ∧ finrank K F ≤ D ∧
        ∃ y : Spec (.of F) ⟶ X, Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫ y = x.val) ∧
      L.sectionsHeight K s x.val ≤ B}.Finite := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Algebra.IsAlgebraic ℚ Ω := .trans ℚ K Ω
  -- A vector of homogeneous coordinates `c x` of each point `x`; the point of projective space
  -- that it defines determines `x`.
  choose v hv using fun x : Points (R := Ω) (X ↘ Spec (.of K)) ↦
    x.val.exists_isHomogeneousCoordinates_of_isLocalRing L s
  let c x i := (Scheme.ΓSpecIso (.of Ω)).hom (v x i)
  have hc x : c x ≠ 0 := (hv x).ΓSpecIso_hom_comp_ne_zero hs.iSup_nonvanishingLocus_eq_top
  refine Set.Finite.of_finite_image (f := fun x ↦ Projectivization.mk Ω (c x) (hc x))
    ((finite_setOf_absoluteProjectiveTupleHeight_le (finrank ℚ K * D)
      (Real.exp (B / finrank ℚ K))).subset ?_) fun x _ y _ hxy ↦ ?_
  · -- Points of bounded degree and height have coordinates of bounded degree and height.
    rintro _ ⟨x, ⟨⟨F, _, hF, y, hy⟩, hB⟩, rfl⟩
    obtain ⟨r, hr0, hrF, hr, hrh⟩ :=
      exists_coordinates_mem (K := K) hs.iSup_nonvanishingLocus_eq_top F y
    rw [hy] at hr hrh
    obtain ⟨u, hu⟩ := hr.exists_units_eq_mul (hv x)
    refine ⟨r, hr0, ((Projectivization.mk_eq_mk_iff' Ω (c x) r (hc x) hr0).mpr
      ⟨(Scheme.ΓSpecIso (.of Ω)).hom u, funext fun i ↦ ?_⟩).symm,
      fun i ↦ Algebra.IsAlgebraic.isAlgebraic _, ?_, Real.le_exp_of_log_le ?_⟩
    · simp [c, hu]
    · -- `F.restrictScalars ℚ` has the carrier and the `ℚ`-module structure of `F`, so its
      -- finiteness and its `ℚ`-finrank are those of `F`.
      have : FiniteDimensional ℚ F := .trans ℚ K F
      have : FiniteDimensional ℚ (F.restrictScalars ℚ) := inferInstanceAs (FiniteDimensional ℚ F)
      calc finrank ℚ (IntermediateField.adjoin ℚ (Set.range r))
          ≤ finrank ℚ (F.restrictScalars ℚ) :=
            IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_le_iff.mpr
              (Set.range_subset_iff.mpr hrF))
        _ = finrank ℚ F := rfl
        _ = finrank ℚ K * finrank K F := (finrank_mul_finrank ℚ K F).symm
        _ ≤ finrank ℚ K * D := Nat.mul_le_mul_left _ hF
    · have hK : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
      rw [← normalizedHeight_rat_eq_log_absoluteProjectiveTupleHeight, le_div_iff₀ hK, mul_comm,
        ← normalizedHeight_eq_finrank_mul_of_numberField ℚ K r, ← hrh]
      exact hB
  · -- Points with proportional coordinates are equal, since the sections separate points.
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff Ω _ _ (hc x) (hc y)).mp hxy
    refine Subtype.ext
      (hs.eq_of_isHomogeneousCoordinates (x.property.trans y.property.symm) (hv x) ?_)
    convert (hv y).units_mul (Units.map (Scheme.ΓSpecIso (.of Ω)).inv.hom.toMonoidHom a) using 1
    funext i
    simpa [c, Units.smul_def] using congrArg (Scheme.ΓSpecIso (.of Ω)).inv (congrFun ha i).symm

end InvertibleSheaf.SeparatesPointsOver

namespace LineBundleClass

variable [NumberField K] [X.Over (Spec (.of K))] [X.IsProjectiveOver K]

/-- **Northcott's theorem for ample line bundles.** Let `X` be a projective scheme over a number
field `K`, `Ω` an algebraic extension of `K`, and `h` a function on the points of `X` with values
in `Ω` representing the Weil height of an ample line bundle class `a`. For all `D` and `B`, only
finitely many points of `X` with values in `Ω` are defined over an intermediate field of degree at
most `D` over `K` and have `h x ≤ B`. -/
theorem IsAmple.finite_setOf_le_of_mk_eq_weilHeight {a : LineBundleClass X} (ha : a.IsAmple)
    {h : Points (R := Ω) (X ↘ Spec (.of K)) → ℝ}
    (hh : HeightClass.mk h = weilHeight K Ω (Additive.ofMul a)) (D : ℕ) (B : ℝ) :
    {x : Points (R := Ω) (X ↘ Spec (.of K)) |
      (∃ F : IntermediateField K Ω, FiniteDimensional K F ∧ finrank K F ≤ D ∧
        ∃ y : Spec (.of F) ⟶ X, Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫ y = x.val) ∧
      h x ≤ B}.Finite := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  -- Sections of a power `a ^ n` that separate points, since they define an immersion.
  obtain ⟨n, -, M, hM, J, _, t, ht, _⟩ :=
    L.exists_isImmersion_projectiveMap_of_isAmple ha (X ↘ Spec (.of K))
  have hsep : M.SeparatesPointsOver t (X ↘ Spec (.of K)) :=
    (InvertibleSheaf.separatesPointsOver_iff_mono_projectiveMap ht).mpr inferInstance
  -- `n h` differs from the height for these sections by a bounded function.
  have hclass : HeightClass.mk ((n : ℝ) • h) =
      HeightClass.mk fun x : Points (R := Ω) (X ↘ Spec (.of K)) ↦ M.sectionsHeight K t x.val := by
    rw [← weilHeight_mk K Ω M ht, hM, ofMul_pow, map_nsmul, ← hh, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Submodule.Quotient.mk_smul]
  obtain ⟨C, hC⟩ := HeightClass.mk_eq_mk_iff.1 hclass
  refine (hsep.finite_setOf_sectionsHeight_le D (n * B + C)).subset fun x ⟨hx, hxB⟩ ↦ ⟨hx, ?_⟩
  have h₁ := (abs_le.mp (hC x)).1
  have h₂ : (n : ℝ) * h x ≤ n * B := mul_le_mul_of_nonneg_left hxB (Nat.cast_nonneg n)
  simp only [Pi.smul_apply, smul_eq_mul] at h₁
  linarith

/-- **Northcott's theorem for ample line bundles over a number field.** On a projective scheme `X`
over a number field `K`, a function on the points of `X` with values in `K` that represents the
Weil height of an ample line bundle class has the Northcott property: only finitely many points
have height at most `B`, for every `B`. -/
theorem IsAmple.northcott_of_mk_eq_weilHeight {a : LineBundleClass X} (ha : a.IsAmple)
    {h : Points (R := K) (X ↘ Spec (.of K)) → ℝ}
    (hh : HeightClass.mk h = weilHeight K K (Additive.ofMul a)) : Northcott h where
  finite_le B := (ha.finite_setOf_le_of_mk_eq_weilHeight hh 1 B).subset fun x hx ↦
    ⟨⟨⊥, inferInstance, by simp,
      Spec.map (CommRingCat.ofHom (algebraMap K (⊥ : IntermediateField K K))) ≫ x.val, by
        rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq,
          Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]⟩, hx⟩

end LineBundleClass

end TauCeti.AlgebraicGeometry
