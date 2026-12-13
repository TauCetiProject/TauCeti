/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Trivializations of line bundles near a fibre

A section generating a line bundle along a fibre of a closed morphism trivializes it
over a neighborhood of that fibre. Surjectivity of zeroth cohomology base change gives
such a section when the line bundle is trivial on the fibre. Vanishing of first cohomology
on the fibre supplies a basic open where first cohomology vanishes and the section lifts.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Limits TensorProduct Opposite
open MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {X S : Scheme.{u}}

/-- If a section of a line bundle generates at every point of a fibre of a closed morphism,
it generates over a neighborhood of that fibre. -/
theorem exists_trivialization_open_of_fiber_subset_nonvanishingLocus (L : InvertibleSheaf X)
    {W : Scheme.{u}} (d : W ⟶ X) [IsOpenImmersion d]
    (s : Γ(((Scheme.Modules.pullback d).obj L.obj), ⊤)) (f : X ⟶ S)
    (hf : IsClosedMap f) (p : S)
    (hs : f ⁻¹' {p} ⊆ d '' ((Scheme.Modules.pullback d).obj L.obj).nonvanishingLocus s) :
    ∃ U : S.Opens, p ∈ U ∧
      LineBundleClass.pullback (f ⁻¹ᵁ U).ι (LineBundleClass.mk L) = 1 := by
  let M := (InvertibleSheaf.pullback d).obj L
  let sM : Γ(M.obj, ⊤) := s
  let V := d ''ᵁ M.obj.nonvanishingLocus sM
  let U : S.Opens := ⟨Set.kernImage f V, isClosedMap_iff_kernImage.mp hf V.isOpen⟩
  have hp : ({p} : Set S) ⊆ U := Set.subset_kernImage_iff.mpr hs
  refine ⟨U, Set.singleton_subset_iff.mp hp, ?_⟩
  have hV : f ⁻¹ᵁ U ≤ V := Set.preimage_kernImage.l_u_le _
  have hr : Set.range (f ⁻¹ᵁ U).ι ⊆ Set.range d :=
    ((f ⁻¹ᵁ U).range_ι).symm ▸ (hV.trans (d.image_le_opensRange _))
  let j := IsOpenImmersion.lift d (f ⁻¹ᵁ U).ι hr
  have hj := IsOpenImmersion.lift_fac d (f ⁻¹ᵁ U).ι hr
  let L' := (InvertibleSheaf.pullback j).obj M
  let s' : Γ(L'.obj, ⊤) := j.pullbackSectionsLE M.obj ⊤ ⊤ j.preimage_top.ge sM
  rw [← hj, ← LineBundleClass.pullback_comp, LineBundleClass.pullback_mk,
    LineBundleClass.pullback_mk]
  apply LineBundleClass.mk_eq_one_of_top_le_nonvanishingLocus s'
  -- The invertible-sheaf functor uses the same underlying module pullback.
  change ⊤ ≤ ((Scheme.Modules.pullback j).obj M.obj).nonvanishingLocus
    (j.pullbackSectionsLE M.obj ⊤ ⊤ j.preimage_top.ge sM)
  rw [j.nonvanishingLocus_pullbackSectionsLE j.preimage_top.ge sM, top_inf_eq]
  intro x _
  obtain ⟨y, hy, hdy⟩ := hV x.property
  have hx : d (j x) = (f ⁻¹ᵁ U).ι x := by
    rw [← Scheme.Hom.comp_apply, hj]
  -- Membership in the comap open is membership at the image in the original scheme.
  change j x ∈ M.obj.nonvanishingLocus sM
  exact (d.isOpenEmbedding.injective (hdy.trans hx.symm)) ▸ hy

private theorem exists_nonzero_pullbackSectionsLE {R K : Type u} [CommRing R] [CommRing K]
    [Algebra R K] [X.Over (Spec (.of R))] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (M : X.Modules)
    (h : Function.Surjective (cohomologyBaseChange H M 0))
    [Nontrivial (Cohomology ((Scheme.Modules.pullback g).obj M) 0)] :
    ∃ s : Γ(M, ⊤), g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s ≠ 0 := by
  by_contra! hn
  have hpb (x : Cohomology M 0) : g.cohomologyPullback M 0 x = 0 := by
    apply (cohomologyZeroEquiv _).injective
    rw [map_zero, g.cohomologyZeroEquiv_cohomologyPullback]
    simpa only [Scheme.Hom.pullbackSectionsLE_top] using hn (cohomologyZeroEquiv M x)
  have hz (t : K ⊗[R] Cohomology M 0) : cohomologyBaseChange H M 0 t = 0 := by
    induction t using TensorProduct.inductionOn with
    | tmul a x => simp only [cohomologyBaseChange_tmul, hpb x, smul_zero]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
  obtain ⟨z, hz₀⟩ := exists_ne (0 : Cohomology ((Scheme.Modules.pullback g).obj M) 0)
  obtain ⟨t, rfl⟩ := h z
  exact hz₀ (hz t)

/-- If zeroth cohomology base change is surjective and the pulled-back line bundle is trivial
on a scheme whose global sections form a field, a global section generates the original bundle
along the image of that scheme. -/
theorem exists_section_of_surjective_cohomologyBaseChange {R K : Type u} [CommRing R] [CommRing K]
    [Algebra R K] [X.Over (Spec (.of R))] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (L : InvertibleSheaf X)
    (h : Function.Surjective (cohomologyBaseChange H L.obj 0))
    (hΓ : IsField Γ(Y, ⊤)) (hL : LineBundleClass.pullback g (LineBundleClass.mk L) = 1) :
    ∃ s : Γ(L.obj, ⊤), Set.range g ⊆ L.obj.nonvanishingLocus s := by
  let L' := (InvertibleSheaf.pullback g).obj L
  have hL' : LineBundleClass.mk L' = 1 := by simpa only [LineBundleClass.pullback_mk] using hL
  obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp hL'
  have : Nontrivial Γ(𝟙_ Y.Modules, ⊤) := hΓ.nontrivial
  have : Nontrivial (Cohomology ((Scheme.Modules.pullback g).obj L.obj) 0) :=
    ((cohomologyZeroEquiv L'.obj).trans
      (AddEquiv.ofBijective (e.hom.app ⊤).hom
        (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)))).nontrivial
  obtain ⟨s, hs⟩ := exists_nonzero_pullbackSectionsLE H L.obj h
  refine ⟨s, ?_⟩
  let t : Γ(L'.obj, ⊤) := g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge s
  let r : Γ(Y, ⊤) := e.hom.app ⊤ t
  have hr : r ≠ 0 := fun h ↦ hs ((ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).injective
    (h.trans (map_zero _).symm))
  let := hΓ.toField
  have hunit : nonvanishingLocus (SheafOfModules.unit Y.ringCatSheaf) r = ⊤ :=
    (Scheme.Modules.nonvanishingLocus_unit r).trans
      (Y.basicOpen_of_isUnit (isUnit_iff_ne_zero.mpr hr))
  have htop : L'.obj.nonvanishingLocus t = ⊤ :=
    (Scheme.Modules.nonvanishingLocus_hom_app e t).symm.trans hunit
  -- Express the pulled-back section using the underlying module so the nonvanishing
  -- comparison applies.
  change ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus
    (g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge s) = ⊤ at htop
  rw [g.nonvanishingLocus_pullbackSectionsLE g.preimage_top.ge s, top_inf_eq] at htop
  rintro x ⟨y, rfl⟩
  exact htop.ge (Opens.mem_top y)

section BasicOpen

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
  (p : PrimeSpectrum R) {Y : Scheme.{u}} [Y.Over (Spec (.of p.asIdeal.ResidueField))]
  {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of p.asIdeal.ResidueField)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))

include H in
/-- If the line bundle on the fibre is trivial and has vanishing first cohomology, then
over some basic open around the base point a section generates along that fibre. This
uses a two-affine cover with flat sections on the overlap. -/
theorem exists_notMem_section_of_fiber_trivial (L : InvertibleSheaf X)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : IsAffineOpen (U ⊓ V)) (hcov : U ⊔ V = ⊤)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj L.obj).obj (op (U ⊓ V)))]
    [Module.Finite R (Cohomology L.obj 1)]
    (h₁ : Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj L.obj) 1))
    (hΓ : IsField Γ(Y, ⊤)) (hL : LineBundleClass.pullback g (LineBundleClass.mk L) = 1) :
    ∃ (a : R), a ∉ p.asIdeal ∧
      let b := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)))
      let d := pullback.fst (X ↘ Spec (.of R)) b
      let M := (Scheme.Modules.pullback d).obj L.obj
      ∃ (j : Y ⟶ Limits.pullback (X ↘ Spec (.of R)) b), j ≫ d = g ∧
        ∃ s : Γ(M, ⊤), Set.range j ⊆ M.nonvanishingLocus s := by
  obtain ⟨a, ha, haway⟩ :=
    exists_notMem_subsingleton_cohomology_one_away L.obj hU hV hUV hcov p H h₁
  let A := Localization.Away a
  let K := p.asIdeal.ResidueField
  let b := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let W := Limits.pullback (X ↘ Spec (.of R)) b
  let d : W ⟶ X := pullback.fst _ _
  let H' : IsPullback d (W ↘ Spec (.of A)) (X ↘ Spec (.of R)) b :=
    IsPullback.of_hasPullback _ _
  have hunit : IsUnit (algebraMap R K a) :=
    isUnit_iff_ne_zero.mpr (Ideal.algebraMap_residueField_eq_zero.not.mpr ha)
  let ρ : A →+* K := IsLocalization.Away.lift (S := A) a hunit
  let : Algebra A K := ρ.toAlgebra
  let c := Spec.map (CommRingCat.ofHom (algebraMap A K))
  have hb : c ≫ b = Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (IsLocalization.Away.lift_comp a hunit)
  have hcomm : g ≫ (X ↘ Spec (.of R)) = ((Y ↘ Spec (.of K)) ≫ c) ≫ b := by
    rw [Category.assoc, hb, H.w]
  let j := H'.lift g ((Y ↘ Spec (.of K)) ≫ c) hcomm
  have hj : j ≫ d = g := H'.lift_fst _ _ _
  have Hj : IsPullback j (Y ↘ Spec (.of K)) (W ↘ Spec (.of A)) c :=
    IsPullback.of_right (by rw [hj, hb]; exact H) (H'.lift_snd _ _ _) H'
  let M := (InvertibleSheaf.pullback d).obj L
  have hM : LineBundleClass.pullback j (LineBundleClass.mk M) = 1 := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, hj, hL]
  have hcover : d ⁻¹ᵁ U ⊔ d ⁻¹ᵁ V = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, hcov, Scheme.Hom.preimage_top]
  have : Subsingleton (Cohomology M.obj 1) := by
    rw [InvertibleSheaf.pullback_obj_obj]
    exact haway
  have hbAffine : IsAffineHom b := isAffineHom_of_isAffine b
  have : IsAffineHom d := isAffineHom_isStableUnderBaseChange.of_isPullback H'.flip hbAffine
  have hflat := d.flat_sectionsBase_pullback L.obj _ H' hUV
  have : Module.Flat A (((sectionsBasePresheafFunctor A).obj M.obj).obj
      (op (d ⁻¹ᵁ U ⊓ d ⁻¹ᵁ V))) := by
    rw [← Scheme.Hom.preimage_inf, InvertibleSheaf.pullback_obj_obj]
    exact hflat
  have hsurj := (bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one
    Hj M.obj (hU.preimage d) (hV.preimage d)
      (by rw [← Scheme.Hom.preimage_inf]; exact hUV.preimage d) hcover).surjective
  exact ⟨a, ha, j, hj, M.exists_section_of_surjective_cohomologyBaseChange Hj hsurj hΓ hM⟩

end BasicOpen

end TauCeti.AlgebraicGeometry.InvertibleSheaf
