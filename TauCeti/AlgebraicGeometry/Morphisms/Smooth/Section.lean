/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Regular.Flat
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
public import TauCeti.RingTheory.Smooth.Section
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.Retraction

/-!
# Sections of smooth morphisms and the smooth locus

On a standard smooth chart around a quasi-compact section, étale coordinates generate its ideal
locally (`Scheme.Hom.exists_affineOpen_etale_mvPolynomial_ker_eq`).

Let `f : X ⟶ S` be locally of finite presentation and let `σ : S ⟶ X` be a section of `f`. If
`s` is a point of `S` such that the local rings of `S` at `s` and of `X` at `σ s` are both regular,
then `f` is smooth at `σ s`. No flatness of `f` is assumed: the regularity of both local rings
forces it at `σ s`.

The local statement is `Algebra.IsSmoothAt.of_isRegularLocalRing`: the stalk map
`𝒪_{S,s} → 𝒪_{X,σ s}` has the left inverse induced by `σ`, and a regular local algebra over a
regular local ring with such a retraction is flat, with regular closed fibre whose residue field
is that of the base.

The main application is to a regular model `X` of a curve over a discrete valuation ring `R`:
every section of `X ⟶ Spec R`, for instance the extension of a rational point of the generic
fibre, lies in the smooth locus of the structure morphism, so the special fibre is smooth along
it. Regularity of `X` cannot be dropped: the section `x = y = π` of the node `xy = π²` over `R`
passes through its singular point.

Over a field, an integral scheme with a rational point at which it is regular has a nonempty, hence
dense, smooth locus, which is geometrically integral because it contains the rational point. So the
scheme is geometrically integral, over imperfect fields too.

## Main results

* `AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_of_isRegularLocalRing`: a section passes through
  the smooth locus at every point where the base and the source are regular.
* `AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_of_valuationRing`: a section passes through the
  smooth locus at every point where the base is a valuation ring and the source is regular.
* `AlgebraicGeometry.Scheme.Hom.range_subset_smoothLocus_of_isRegularLocalRing`: if the base and
  the source have regular local rings, the image of every section lies in the smooth locus.
* `AlgebraicGeometry.Scheme.Hom.geometricallyIntegral_of_section_of_isRegularLocalRing`: an integral
  scheme over a field with a rational point at which it is regular is geometrically integral.
* `AlgebraicGeometry.Scheme.Hom.exists_isWeaklyRegular_and_ker_stalkMap_eq_ofList`: the ideal
  of a section of a smooth morphism is generated, in the local ring at a point of the section, by a
  regular sequence.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.1 (sections of regular fibred
  surfaces).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

/-- **A section passes through the smooth locus at its regular points.** Let `f : X ⟶ S` be
locally of finite presentation with a section `σ`. If the local rings of `S` at `s` and of `X` at
`σ s` are regular, then `σ s` lies in the smooth locus of `f`. -/
theorem mem_smoothLocus_of_isRegularLocalRing (f : X ⟶ S) [LocallyOfFinitePresentation f]
    {σ : S ⟶ X} (hσ : σ ≫ f = 𝟙 S) (s : S) [IsRegularLocalRing (S.presheaf.stalk s)]
    [IsRegularLocalRing (X.presheaf.stalk (σ s))] : σ s ∈ f.smoothLocus := by
  have hfs : f (σ s) = s := by simp [← Scheme.Hom.comp_apply, hσ]
  have : IsRegularLocalRing (S.presheaf.stalk (f (σ s))) := by rw [hfs]; infer_instance
  -- the stalk map of `f` at `σ s` has a left inverse, induced by `σ`; `stalkMap_congr_hom`
  -- transports `hσ` across the dependent stalk types via `stalkCongr`
  have : IsIso (f.stalkMap (σ s) ≫ σ.stalkMap s) := by
    rw [← Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_congr_hom _ _ hσ, Scheme.Hom.stalkMap_id]
    exact IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.id _)
  have hr : f.stalkMap (σ s) ≫ σ.stalkMap s ≫ inv (f.stalkMap (σ s) ≫ σ.stalkMap s) = 𝟙 _ := by
    simp only [← Category.assoc, IsIso.hom_inv_id]
  -- pass to affine charts around `s` and `σ s`
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f (σ s))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.is_open'.preimage f.continuous)
  have := f.finitePresentation_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  rw [mem_smoothLocus, formallySmooth_stalkMap_iff U hU V hV hVU hxV]
  let p := (hU.primeIdealOf ⟨f (σ s), hVU hxV⟩).asIdeal
  let q := (hV.primeIdealOf ⟨σ s, hxV⟩).asIdeal
  have : q.LiesOver p :=
    ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV).asIdeal).symm⟩
  let e := IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hxV
  have : IsRegularLocalRing (Localization.AtPrime p) :=
    .of_ringEquiv (R := S.presheaf.stalk (f (σ s)))
      (Arrow.leftFunc.mapIso e).commRingCatIsoToRingEquiv
  have : IsRegularLocalRing (Localization.AtPrime q) :=
    .of_ringEquiv (R := X.presheaf.stalk (σ s))
      (Arrow.rightFunc.mapIso e).commRingCatIsoToRingEquiv
  -- transport the left inverse along the identification of the stalk map with `R_p → S_q`
  have hg := e.inv.w =≫ (σ.stalkMap s ≫ inv (f.stalkMap (σ s) ≫ σ.stalkMap s) ≫ e.hom.left)
  simp only [Arrow.mk_hom, Category.assoc] at hg
  rw [reassoc_of% hr, ← Arrow.comp_left, e.inv_hom_id, Arrow.id_left] at hg
  exact Algebra.IsSmoothAt.of_isRegularLocalRing p q _ congr(($hg.symm).hom)

/-- **A section passes through the smooth locus over a valuation ring.** Let `f : X ⟶ S` be
locally of finite presentation with a section `σ`. If the local ring of `S` at `s` is a valuation
ring and the local ring of `X` at `σ s` is regular, then `σ s` lies in the smooth locus of `f`.
No Noetherian hypothesis on `S` is needed: the local ring of `S` at `s` is a quotient of the
Noetherian local ring of `X` at `σ s`, so it is a Noetherian valuation ring and hence regular. -/
theorem mem_smoothLocus_of_valuationRing (f : X ⟶ S) [LocallyOfFinitePresentation f]
    {σ : S ⟶ X} (hσ : σ ≫ f = 𝟙 S) (s : S) [IsDomain (S.presheaf.stalk s)]
    [ValuationRing (S.presheaf.stalk s)] [IsRegularLocalRing (X.presheaf.stalk (σ s))] :
    σ s ∈ f.smoothLocus := by
  have : SurjectiveOnStalks (σ ≫ f) := by rw [hσ]; infer_instance
  have := SurjectiveOnStalks.of_comp σ f
  have := isNoetherianRing_of_surjective _ _ _ (σ.stalkMap_surjective s)
  exact f.mem_smoothLocus_of_isRegularLocalRing hσ s

/-- **Sections of a regular scheme over a regular base lie in the smooth locus.** If `f : X ⟶ S`
is locally of finite presentation and all local rings of `S` and of `X` are regular, then the
image of every section of `f` is contained in the smooth locus of `f`. -/
theorem range_subset_smoothLocus_of_isRegularLocalRing (f : X ⟶ S)
    [LocallyOfFinitePresentation f] {σ : S ⟶ X} (hσ : σ ≫ f = 𝟙 S)
    [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] :
    Set.range σ ⊆ f.smoothLocus := by
  rintro _ ⟨s, rfl⟩
  exact f.mem_smoothLocus_of_isRegularLocalRing hσ s

/-- **An integral scheme over a field with a regular rational point is geometrically integral.**
Let `X` be an integral scheme locally of finite presentation over a field `k`, with a section `σ` of
`f : X ⟶ Spec k`. If the local ring of `X` at the image of `σ` is regular, then `X` is geometrically
integral over `k`. The field need not be perfect. -/
theorem geometricallyIntegral_of_section_of_isRegularLocalRing {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation f] [IsIntegral X] {σ : Spec (.of k) ⟶ X}
    (hσ : σ ≫ f = 𝟙 _) (s : Spec (.of k)) [IsRegularLocalRing (X.presheaf.stalk (σ s))] :
    GeometricallyIntegral f := by
  have hs : σ s ∈ f.smoothLocus := f.mem_smoothLocus_of_isRegularLocalRing hσ s
  have : Nonempty f.smoothLocus := ⟨⟨_, hs⟩⟩
  have hdense : Dense (f.smoothLocus : Set X) := f.smoothLocus.isOpen.dense ⟨_, hs⟩
  have hrange : Set.range σ ⊆ Set.range f.smoothLocus.ι := by
    rintro _ ⟨t, rfl⟩
    rwa [Scheme.Opens.range_ι, Subsingleton.elim t s]
  -- The section factors through the smooth locus, which is therefore geometrically integral.
  have : GeometricallyIntegral (f.smoothLocus.ι ≫ f) :=
    TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral_of_section
      (s := IsOpenImmersion.lift f.smoothLocus.ι σ hrange) (by simp [hσ])
  have := Opens.isDominant_ι hdense
  have := f.geometricallyReduced_of_dense_smoothLocus hdense
  have := TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant
    f.smoothLocus.ι f
  exact .of_geometricallyReduced_of_geometricallyIrreducible f

section LocalCoordinates

open TopologicalSpace
open scoped Pointwise

variable {f : X ⟶ S} (s : S ⟶ X)

/-- Around a point of a quasi-compact section, a standard smooth chart can be shrunk so that
the section ideal is generated by the variables of an étale coordinate map. -/
theorem exists_affineOpen_etale_mvPolynomial_ker_eq {d : ℕ} (hs : s ≫ f = 𝟙 S)
    [QuasiCompact s] {y : S} (hchart : HasStandardSmoothChart f d (s y)) :
    ∃ (W : S.affineOpens) (V : X.affineOpens) (_ : y ∈ W.val) (_ : s y ∈ V.val)
      (e : V.val ≤ f ⁻¹ᵁ W.val) (hsV : s ⁻¹ᵁ V.val = W.val),
      letI : Algebra Γ(S, W) Γ(X, V) := (f.appLE W V e).hom.toAlgebra
      ∃ φ : MvPolynomial (Fin d) Γ(S, W) →ₐ[Γ(S, W)] Γ(X, V),
        φ.toRingHom.Etale ∧
        s.ker.ideal V = (MvPolynomial.idealOfVars (Fin d) Γ(S, W)).map φ.toRingHom ∧
        s.ker.ideal V = RingHom.ker (s.appLE V W hsV.ge).hom := by
  obtain ⟨W, V, hyW, e, hsV, h⟩ := s.exists_isStandardSmoothOfRelativeDimension_of_section hs hchart
  have hσ := appLE_comp_appLE_eq_id_of_comp_eq_id s hs e hsV.ge
  let := (f.appLE W V e).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension d Γ(S, W) Γ(X, V) := h
  obtain ⟨g, hg, hgX, r, hr, hle⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial_smul_ker_le d
      { (s.appLE V W hsV.ge).hom with commutes' a := congr($hσ a) }
  let V' : X.affineOpens := ⟨X.basicOpen r, V.property.basicOpen r⟩
  have hleV : V'.val ≤ V.val := X.basicOpen_le r
  have hsV' : s ⁻¹ᵁ V'.val = W.val :=
    ((s.preimage_mono hleV).trans_eq hsV).antisymm
      ((s.isUnit_appLE_iff_le_preimage_basicOpen hsV.ge r).mp (hr ▸ isUnit_one))
  have := V.property.isLocalization_basicOpen r
  let := (f.appLE W.val V'.val (hleV.trans e)).hom.toAlgebra
  have : IsScalarTower Γ(S, W) Γ(X, V) Γ(X, V') := .of_algebraMap_eq' <| by
    simp only [RingHom.algebraMap_toAlgebra]
    exact congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_map f e (homOfLE hleV).op).symm
  refine ⟨W, V', hyW, hsV'.ge hyW, hleV.trans e, hsV',
    (IsScalarTower.toAlgHom Γ(S, W) Γ(X, V) Γ(X, V')).comp g,
    RingHom.Etale.stableUnderComposition _ _ hg
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway r)), ?_,
    ker_ideal_eq_ker_appLE s V'.property hsV'⟩
  have hmap_open : s.ker.ideal V' = (s.ker.ideal V).map (algebraMap Γ(X, V) Γ(X, V')) :=
    (s.ker.map_ideal_basicOpen V r).symm
  have hker : (MvPolynomial.idealOfVars (Fin d) Γ(S, W)).map g.toRingHom ≤
      RingHom.ker (s.appLE V.val W.val hsV.ge).hom := by
    rw [Ideal.map_le_iff_le_comap, MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hgX i
  rw [hmap_open, ker_ideal_eq_ker_appLE s V.property hsV]
  exact (Ideal.map_eq_map_of_isUnit_of_smul_le (algebraMap Γ(X, V) Γ(X, V'))
    (IsLocalization.Away.algebraMap_isUnit r) hle (Ideal.map_mono hker)).trans (Ideal.map_map _ _)

end LocalCoordinates

section RegularSequence

variable {Y : Scheme.{u}}

/-- **The ideal of a section of a smooth morphism is generated by a regular sequence** in the local
ring of a point of the section. -/
theorem exists_isWeaklyRegular_and_ker_stalkMap_eq_ofList (p : Y ⟶ X) [Smooth p]
    (s : X ⟶ Y) (hs : s ≫ p = 𝟙 X) (x : X) :
    ∃ rs : List (Y.presheaf.stalk (s x)),
      RingTheory.Sequence.IsWeaklyRegular (Y.presheaf.stalk (s x)) rs ∧
        RingHom.ker (s.stalkMap x).hom = Ideal.ofList rs := by
  obtain ⟨d, hchart⟩ := p.exists_isStandardSmoothOfRelativeDimension_of_smooth (s x)
  obtain ⟨W, V, hxW, e, hsV, h⟩ := s.exists_isStandardSmoothOfRelativeDimension_of_section hs hchart
  have hxV : s x ∈ V.val := hsV.ge hxW
  -- `s` is surjective on sections over the chart, as pullback along `p` is a right inverse.
  have hσ := s.appLE_comp_appLE_eq_id_of_comp_eq_id hs e hsV.ge
  have hsurj : Function.Surjective (s.appLE V W hsV.ge).hom := fun a ↦
    ⟨(p.appLE W V e).hom a, congr($hσ a)⟩
  let := (p.appLE W V e).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension d Γ(X, W) Γ(Y, V) := h
  -- Étale coordinates `φ` vanishing on the section generate its ideal after inverting `r`.
  obtain ⟨φ, hφ, hφX, r, hr, hle⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial_smul_ker_le d
      { (s.appLE V W hsV.ge).hom with commutes' a := congr($hσ a) }
  let := φ.toRingHom.toAlgebra
  have : Module.Flat (MvPolynomial (Fin d) Γ(X, W)) Γ(Y, V) :=
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp hφ).1
  let := Y.presheaf.algebra_section_stalk ⟨s x, hxV⟩
  have hloc := V.property.isLocalization_stalk ⟨s x, hxV⟩
  have : Module.Flat Γ(Y, V) (Y.presheaf.stalk (s x)) :=
    IsLocalization.flat _ (V.property.primeIdealOf ⟨s x, hxV⟩).asIdeal.primeCompl
  refine ⟨_, ((MvPolynomial.isWeaklyRegular_map_X (R := Γ(X, W)) (List.finRange d)
    (List.nodup_finRange d)).of_flat (S := Γ(Y, V))).of_flat (S := Y.presheaf.stalk (s x)), ?_⟩
  have hvars : Ideal.ofList ((List.finRange d).map (MvPolynomial.X (R := Γ(X, W)))) =
      MvPolynomial.idealOfVars (Fin d) Γ(X, W) := by
    rw [MvPolynomial.idealOfVars, Ideal.ofList]
    congr 1
    ext
    simp
  have hker : (MvPolynomial.idealOfVars (Fin d) Γ(X, W)).map φ.toRingHom ≤
      RingHom.ker (s.appLE V W hsV.ge).hom :=
    Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr (Set.range_subset_iff.mpr hφX))
  -- `r` is invertible at `s x`, since its basic open contains the section over `W`.
  have hrx : IsUnit (Y.presheaf.germ V (s x) hxV r) := (Y.mem_basicOpen _ _ hxV).mp <|
    (s.isUnit_appLE_iff_le_preimage_basicOpen hsV.ge r).mp (hr ▸ isUnit_one) hxW
  rw [← Ideal.map_ofList, ← Ideal.map_ofList, hvars,
    s.ker_stalkMap_eq_map_ker_appLE_of_surjective V.property W.property hsV.ge hsurj hxW]
  -- The algebra maps are `φ` and the germ map, by definition of the algebra structures above.
  exact Ideal.map_eq_map_of_isUnit_of_smul_le _ hrx hle (Ideal.map_mono hker)

end RegularSequence

end AlgebraicGeometry.Scheme.Hom
