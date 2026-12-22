/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Regular.Flat
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
public import TauCeti.RingTheory.Smooth.Section
import TauCeti.AlgebraicGeometry.Scheme.Opens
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

## Main results

* `AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_of_isRegularLocalRing`: a section passes through
  the smooth locus at every point where the base and the source are regular.
* `AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_of_valuationRing`: a section passes through the
  smooth locus at every point where the base is a valuation ring and the source is regular.
* `AlgebraicGeometry.Scheme.Hom.range_subset_smoothLocus_of_isRegularLocalRing`: if the base and
  the source have regular local rings, the image of every section lies in the smooth locus.
* `AlgebraicGeometry.Scheme.Hom.exists_isWeaklyRegular_ofList_eq_ker_stalkMap_section`: the ideal
  of a quasi-compact section of a smooth morphism to an integral scheme is generated, in the local
  ring at a point of the section, by a regular sequence.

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
  have hsV' : s ⁻¹ᵁ V'.val = W.val := preimage_basicOpen_eq_of_appLE_eq_one s hsV hr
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

/-- Let `V` be an affine open whose preimage under a morphism `s` from an integral scheme is `W`.
The kernel of `s` on the stalk at a point of `V` is generated by the kernel of `s` on `V`. -/
theorem ker_stalkMap_eq_map_ker_appLE [IsIntegral X] (s : X ⟶ Y) {V : Y.Opens}
    (hV : IsAffineOpen V) {W : X.Opens} (hsV : W ≤ s ⁻¹ᵁ V) {x : X} (hxW : x ∈ W)
    (hxV : s x ∈ V) :
    RingHom.ker (s.stalkMap x).hom =
      (RingHom.ker (s.appLE V W hsV).hom).map (Y.presheaf.germ V _ hxV).hom := by
  let := Y.presheaf.algebra_section_stalk ⟨s x, hxV⟩
  have hloc := hV.isLocalization_stalk ⟨s x, hxV⟩
  -- On the chart, the germ at `x` of a section over `W` is zero only if the section is.
  have hcomm (b : Γ(Y, V)) : s.stalkMap x (Y.presheaf.germ V _ hxV b) =
      X.presheaf.germ W x hxW (s.appLE V W hsV b) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.germ_stalkMap,
      Scheme.Hom.appLE, Category.assoc, X.presheaf.germ_res]
  refine le_antisymm (fun r hr ↦ ?_) (Ideal.map_le_iff_le_comap.mpr fun b hb ↦ ?_)
  · obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj
      (hV.primeIdealOf ⟨s x, hxV⟩).asIdeal.primeCompl r
    have hb : b ∈ RingHom.ker (s.appLE V W hsV).hom := by
      rw [RingHom.mem_ker] at hr ⊢
      refine germ_injective_of_isIntegral X x hxW ?_
      rw [map_zero]
      refine (hcomm b).symm.trans ?_
      have := congrArg (s.stalkMap x).hom hbt
      rw [map_mul, hr, zero_mul] at this
      exact this.symm
    exact (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units _ t)).mp
      (hbt ▸ Ideal.mem_map_of_mem _ hb)
  · rw [RingHom.mem_ker] at hb
    exact (hcomm b).trans ((congrArg _ hb).trans (map_zero _))

/-- **The ideal of a section of a smooth morphism is generated by a regular sequence** in the local
ring of a point of the section. -/
theorem exists_isWeaklyRegular_ofList_eq_ker_stalkMap_section [IsIntegral X] (p : Y ⟶ X)
    [Smooth p] (s : X ⟶ Y) [QuasiCompact s] (hs : s ≫ p = 𝟙 X) (x : X) :
    ∃ rs : List (Y.presheaf.stalk (s x)),
      RingTheory.Sequence.IsWeaklyRegular (Y.presheaf.stalk (s x)) rs ∧
        RingHom.ker (s.stalkMap x).hom = Ideal.ofList rs := by
  obtain ⟨d, hchart⟩ := p.exists_isStandardSmoothOfRelativeDimension_of_smooth (s x)
  obtain ⟨W, V, hxW, hxV, e, hsV, φ, hφ, hI, hker⟩ :=
    s.exists_affineOpen_etale_mvPolynomial_ker_eq (f := p) hs hchart
  let := (p.appLE W V e).hom.toAlgebra
  let := φ.toRingHom.toAlgebra
  have : Module.Flat (MvPolynomial (Fin d) Γ(X, W)) Γ(Y, V) :=
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp hφ).1
  let := Y.presheaf.algebra_section_stalk ⟨s x, hxV⟩
  have hloc := V.property.isLocalization_stalk ⟨s x, hxV⟩
  have : Module.Flat Γ(Y, V) (Y.presheaf.stalk (s x)) :=
    IsLocalization.flat _ (V.property.primeIdealOf ⟨s x, hxV⟩).asIdeal.primeCompl
  refine ⟨_, ((MvPolynomial.isWeaklyRegular_map_X (R := Γ(X, W)) (List.finRange d)
    (List.nodup_finRange d)).of_flat (S := Γ(Y, V))).of_flat (S := Y.presheaf.stalk (s x)), ?_⟩
  -- The sequence generates the image of the ideal of `s` over the chart `V`.
  have hvars : Ideal.ofList ((List.finRange d).map (MvPolynomial.X (R := Γ(X, W)))) =
      MvPolynomial.idealOfVars (Fin d) Γ(X, W) := by
    rw [MvPolynomial.idealOfVars, Ideal.ofList]
    congr 1
    ext
    simp
  rw [← Ideal.map_ofList, ← Ideal.map_ofList, hvars,
    s.ker_stalkMap_eq_map_ker_appLE V.property hsV.ge hxW hxV, ← hker, hI]
  rfl

end RegularSequence

end AlgebraicGeometry.Scheme.Hom
