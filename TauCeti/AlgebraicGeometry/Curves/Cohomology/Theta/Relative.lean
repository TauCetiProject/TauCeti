/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Theta.Locus
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Basic
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback

/-!
# The theta ideal of a proper family

On a locally Noetherian parameter scheme, the coherent first higher direct image of
a line bundle has a zeroth Fitting ideal sheaf. On an affine base this agrees with
the Fitting ideal of first cohomology. It therefore provides a global ideal sheaf
for the affine theta loci. It commutes with flat base change, in particular with
restriction to open subschemes. Arbitrary base change between locally Noetherian
parameter schemes is allowed if every point of the original base has an affine
neighborhood over which the family admits a cover by two affine opens. This holds
for base changes of smooth proper connected curves.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

/-- The theta ideal of a line bundle on a proper family over a locally Noetherian scheme. -/
noncomputable def relativeThetaIdeal {X T : Scheme.{u}} (f : X ⟶ T) [IsProper f]
    [IsLocallyNoetherian T] (L : InvertibleSheaf X) : T.IdealSheafData :=
  have : ((f.higherDirectImage 1).obj L.obj).IsFinitePresentation :=
    f.isFinitePresentation_higherDirectImage_of_isProper L.obj 1
  ((f.higherDirectImage 1).obj L.obj).fittingIdeal
    (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) 0

/-- The relative theta ideal is the zeroth Fitting ideal sheaf of the first higher direct image. -/
theorem relativeThetaIdeal_eq_fittingIdeal {X T : Scheme.{u}} (f : X ⟶ T) [IsProper f]
    [IsLocallyNoetherian T] (L : InvertibleSheaf X) :
    letI : ((f.higherDirectImage 1).obj L.obj).IsFinitePresentation :=
      f.isFinitePresentation_higherDirectImage_of_isProper L.obj 1
    L.relativeThetaIdeal f = ((f.higherDirectImage 1).obj L.obj).fittingIdeal
      (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) 0 := by
  unfold relativeThetaIdeal
  exact Eq.refl _

/-- Isomorphic line bundles give the same relative theta ideal. -/
theorem relativeThetaIdeal_congr {X T : Scheme.{u}} (f : X ⟶ T) [IsProper f]
    [IsLocallyNoetherian T] {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) :
    L.relativeThetaIdeal f = M.relativeThetaIdeal f := by
  rw [relativeThetaIdeal_eq_fittingIdeal, relativeThetaIdeal_eq_fittingIdeal]
  exact Scheme.Modules.fittingIdeal_congr _ ((f.higherDirectImage 1).mapIso e) 0

/-- The theta ideal on a spectrum agrees with the zeroth Fitting ideal of first cohomology. -/
theorem relativeThetaIdeal_eq_thetaLocus {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) :
    L.relativeThetaIdeal (X ↘ Spec (.of R)) = L.thetaLocus (R := R) := by
  let N := ((X ↘ Spec (.of R)).higherDirectImage 1).obj L.obj
  have : N.IsFinitePresentation :=
    (X ↘ Spec (.of R)).isFinitePresentation_higherDirectImage_of_isProper L.obj 1
  have : Module.Finite R (Cohomology L.obj 1) := finite_cohomology_of_isProper R L.obj 1
  rw [relativeThetaIdeal, thetaLocus_eq_ofIdealSpec]
  exact N.fittingIdeal_Spec_of_linearEquiv _
    (L.obj.cohomologyHigherDirectImageSpecΓLinearEquiv R 1) 0

/-- The global theta ideal commutes with flat base change. -/
theorem relativeThetaIdeal_comap_of_flat {X Y T S : Scheme.{u}} {f : X ⟶ T} {g : Y ⟶ S}
    {i : Y ⟶ X} {j : S ⟶ T} [IsProper f] [IsProper g] [Flat j]
    [IsLocallyNoetherian T] [IsLocallyNoetherian S]
    (L : InvertibleSheaf X) (H : IsPullback i g f j) :
    (L.relativeThetaIdeal f).comap j = ((pullback i).obj L).relativeThetaIdeal g := by
  let M := (f.higherDirectImage 1).obj L.obj
  let N := (g.higherDirectImage 1).obj ((Scheme.Modules.pullback i).obj L.obj)
  have : M.IsFinitePresentation := f.isFinitePresentation_higherDirectImage_of_isProper L.obj 1
  have : N.IsFinitePresentation := g.isFinitePresentation_higherDirectImage_of_isProper _ 1
  have := H.isIso_higherDirectImageBaseChange_app 1 L.obj
  let e : (Scheme.Modules.pullback j).obj M ≅ N :=
    asIso ((higherDirectImageBaseChange H.w 1).app L.obj)
  rw [relativeThetaIdeal_eq_fittingIdeal, relativeThetaIdeal_eq_fittingIdeal,
    ← Scheme.Modules.fittingIdeal_pullback j M]
  exact Scheme.Modules.fittingIdeal_congr _ e 0

open Limits

private theorem relativeThetaIdeal_comap_spec {R A : CommRingCat.{u}}
    [IsNoetherianRing R] [IsNoetherianRing A] {X Y : Scheme.{u}} {f : X ⟶ Spec R}
    {g : Y ⟶ Spec A} {i : Y ⟶ X} [IsProper f] [IsProper g]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) (v : R ⟶ A)
    (H : IsPullback i g f (Spec.map v)) (L : InvertibleSheaf X) :
    (L.relativeThetaIdeal f).comap (Spec.map v) = ((pullback i).obj L).relativeThetaIdeal g := by
  let : X.Over (Spec R) := ⟨f⟩
  let : Y.Over (Spec A) := ⟨g⟩
  let : Algebra R A := v.hom.toAlgebra
  have : IsProper (X ↘ Spec R) := ‹IsProper f›
  have : IsProper (Y ↘ Spec A) := ‹IsProper g›
  -- Use the structure maps and the algebra map expected by the affine theta equation.
  change (L.relativeThetaIdeal (X ↘ Spec R)).comap (Spec.algebraMap R A) =
    ((pullback i).obj L).relativeThetaIdeal (Y ↘ Spec A)
  rw [relativeThetaIdeal_eq_thetaLocus, relativeThetaIdeal_eq_thetaLocus]
  exact L.thetaLocus_comap hU hV hUV H

private theorem relativeThetaIdeal_comap_fromSpec {X Y T S : Scheme.{u}} {f : X ⟶ T}
    {g : Y ⟶ S} {i : Y ⟶ X} {j : S ⟶ T}
    [IsProper f] [IsProper g] [IsLocallyNoetherian T] [IsLocallyNoetherian S]
    (H : IsPullback i g f j) (L : InvertibleSheaf X) (U : T.affineOpens)
    (hCover : ∃ A B : (Limits.pullback U.property.fromSpec f).Opens,
      IsAffineOpen A ∧ IsAffineOpen B ∧ A ⊔ B = ⊤) (V : S.affineOpens)
    (hVU : V.val ≤ j ⁻¹ᵁ U.val) :
    ((L.relativeThetaIdeal f).comap j).comap V.property.fromSpec =
      (((pullback i).obj L).relativeThetaIdeal g).comap V.property.fromSpec := by
  let u := U.property.fromSpec
  let s := V.property.fromSpec
  let v := j.appLE U.val V.val hVU
  have hv : Spec.map v ≫ u = s ≫ j :=
    IsAffineOpen.SpecMap_appLE_fromSpec j U.property V.property hVU
  let fU := pullback.fst u f
  let gV := pullback.fst s g
  let a := pullback.snd u f
  let b := pullback.snd s g
  have hU : IsPullback a fU f u := (IsPullback.of_hasPullback u f).flip
  have hV : IsPullback b gV g s := (IsPullback.of_hasPullback s g).flip
  have h := hV.paste_horiz H
  have w : (b ≫ i) ≫ f = (gV ≫ Spec.map v) ≫ u := by
    rw [Category.assoc gV, hv]
    exact h.w
  let c := hU.lift (b ≫ i) (gV ≫ Spec.map v) w
  have hc : c ≫ a = b ≫ i := hU.lift_fst _ _ _
  have hd : c ≫ fU = gV ≫ Spec.map v := hU.lift_snd _ _ _
  have hUV : IsPullback c gV fU (Spec.map v) :=
    IsPullback.of_right (by rw [hc, hv]; exact h) hd hU
  have : IsNoetherianRing Γ(T, U.val) := IsLocallyNoetherian.component_noetherian U
  have : IsNoetherianRing Γ(S, V.val) := IsLocallyNoetherian.component_noetherian V
  have : IsProper fU := MorphismProperty.of_isPullback hU inferInstance
  have : IsProper gV := MorphismProperty.of_isPullback hV inferInstance
  have : IsOpenImmersion u := U.property.isOpenImmersion_fromSpec
  have : IsOpenImmersion s := V.property.isOpenImmersion_fromSpec
  obtain ⟨A, B, hA, hB, hAB⟩ := hCover
  -- Use the chart map's local name to match the flat base change equation.
  change _ = (((pullback i).obj L).relativeThetaIdeal g).comap s
  rw [← comap_comp, ← hv, comap_comp, L.relativeThetaIdeal_comap_of_flat hU,
    relativeThetaIdeal_comap_spec hA hB hAB v hUV,
    relativeThetaIdeal_comap_of_flat _ hV]
  exact relativeThetaIdeal_congr gV
    ((CategoryTheory.Functor.mapIso (ObjectProperty.ι _) ((pullbackCompIsoOfEq hc).app L)) ≪≫
      (CategoryTheory.Functor.mapIso (ObjectProperty.ι _) ((pullbackComp b i).app L)).symm)

/-- The relative theta ideal commutes with arbitrary base change between locally Noetherian
bases if every point of the original base has an affine neighborhood over which the family
is covered by two affine opens. -/
theorem relativeThetaIdeal_comap {X Y T S : Scheme.{u}} {f : X ⟶ T} {g : Y ⟶ S}
    {i : Y ⟶ X} {j : S ⟶ T}
    [IsProper f] [IsProper g] [IsLocallyNoetherian T] [IsLocallyNoetherian S]
    (L : InvertibleSheaf X)
    (hCover : ∀ t : T, ∃ U : T.affineOpens, t ∈ U.val ∧
      ∃ A B : (Limits.pullback U.property.fromSpec f).Opens,
        IsAffineOpen A ∧ IsAffineOpen B ∧ A ⊔ B = ⊤)
    (H : IsPullback i g f j) :
    (L.relativeThetaIdeal f).comap j = ((pullback i).obj L).relativeThetaIdeal g := by
  have hCharts (s : S) : ∃ (V : S.affineOpens) (U : T.affineOpens),
      s ∈ V.val ∧ V.val ≤ j ⁻¹ᵁ U.val ∧
        ∃ A B : (Limits.pullback U.property.fromSpec f).Opens,
          IsAffineOpen A ∧ IsAffineOpen B ∧ A ⊔ B = ⊤ := by
    obtain ⟨U, hsU, hU⟩ := hCover (j s)
    obtain ⟨_, ⟨V, hV, rfl⟩, hsV, hVU⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open hsU (j ⁻¹ᵁ U.val).is_open'
    exact ⟨⟨V, hV⟩, U, hsV, hVU, hU⟩
  choose V U hsV hVU hU using hCharts
  have hOpen (s : S) : IsOpenImmersion (V s).property.fromSpec :=
    (V s).property.isOpenImmersion_fromSpec
  refine @ext_of_comap_iSup_opensRange_eq_top S _ _ S _
    (fun s ↦ (V s).property.fromSpec) hOpen ?_ fun s ↦
    relativeThetaIdeal_comap_fromSpec H L (U s) (hU s) (V s) (hVU s)
  refine eq_top_iff.2 fun s _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨s, ?_⟩
  rw [(V s).property.opensRange_fromSpec]
  exact hsV s

section Curve

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [ConnectedSpace C]

/-- The relative theta ideal on a base change of a smooth proper connected curve commutes
with arbitrary base change between locally Noetherian parameter schemes. -/
theorem relativeThetaIdeal_comap_of_isPullback {X Y T S : Scheme.{u}} {f : X ⟶ T} {g : Y ⟶ S}
    {p : X ⟶ C} {t : T ⟶ Spec (.of k)} {i : Y ⟶ X} {j : S ⟶ T}
    [IsProper f] [IsProper g] [IsLocallyNoetherian T] [IsLocallyNoetherian S]
    (L : InvertibleSheaf X) (hC : IsPullback p f (C ↘ Spec (.of k)) t)
    (H : IsPullback i g f j) :
    (L.relativeThetaIdeal f).comap j = ((pullback i).obj L).relativeThetaIdeal g := by
  refine L.relativeThetaIdeal_comap (fun x ↦ ?_) H
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hChart := (IsPullback.of_hasPullback hU.fromSpec f).flip.paste_horiz hC
  obtain ⟨A, B, hA, hB, -, hAB⟩ := hChart.exists_two_affine_opens_inf_of_smooth
  exact ⟨⟨U, hU⟩, hxU, A, B, hA, hB, hAB⟩

end Curve

end TauCeti.AlgebraicGeometry.InvertibleSheaf
