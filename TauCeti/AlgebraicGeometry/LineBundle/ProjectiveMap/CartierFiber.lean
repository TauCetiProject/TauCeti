/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.LocalEquation
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Cartier divisors as fibres of projective maps

Suppose a reduced effective Cartier divisor is the set-theoretic fibre over a closed point of a
projective map defined by sections of a line bundle `L`. If some coordinates arise from sections of
`I ⊗ L` generating along the divisor, their ratios in a coordinate chart generate its ideal
there. The divisor is then the scheme-theoretic fibre. This is the fibre calculation needed when
a linear system collapses an exceptional curve.

The argument adapts [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/ProjectiveSpectrum/Sections/Fiber.lean`, using the projective
chart ratios over an arbitrary coefficient ring.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry.Scheme.Modules _root_.AlgebraicGeometry.Scheme.IdealSheafData

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {I : Type u}
  (s : I → Γ(L.obj, ⊤)) {E : X.IdealSheafData}

private theorem sectionRatio_eq_sheafι
    (i j : I) (t : Γ(E.sheaf ⊗ L.obj, ⊤))
    (ht : s j = ((E.sheafι ▷ L.obj) ≫ (λ_ L.obj).hom).app ⊤ t) :
    ∃ b : Γ(E.sheaf, L.obj.nonvanishingLocus (s i)),
      E.sheafι.app _ b = L.sectionRatio s i j ∧
      tmulRight E.sheaf (L.sectionOnNonvanishing s i i) b =
        (E.sheaf ⊗ L.obj).presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op t := by
  have := L.property
  let U := L.obj.nonvanishingLocus (s i)
  obtain ⟨b, hb⟩ := (bijective_tensorWithSection_app E.sheaf (s i) (V := U) le_rfl).surjective
    ((E.sheaf ⊗ L.obj).presheaf.map U.leTop.op t)
  refine ⟨b, (L.eq_sectionRatio_iff s i j _).mpr ?_, ?_⟩
  · let ι : E.sheaf ⟶ 𝟙_ X.Modules := E.sheafι
    let φ := ι ▷ L.obj ≫ (λ_ L.obj).hom
    have hc : tensorWithSection E.sheaf (s i) ≫ φ =
        ι ≫ tensorWithSection (𝟙_ X.Modules) (s i) ≫ (λ_ L.obj).hom :=
      tensorWithSection_comp_whiskerRight_assoc E.sheaf (s i) ι _
    let r : Γ(X, U) := ι.app U b
    have hu := leftUnitor_hom_app_tmulRight (L := L.obj) r (L.sectionOnNonvanishing s i i)
    calc
      _ = (λ_ L.obj).hom.app U (tmulRight (𝟙_ X.Modules) (L.sectionOnNonvanishing s i i) r) :=
        hu.symm
      _ = (ι ≫ tensorWithSection (𝟙_ X.Modules) (s i) ≫ (λ_ L.obj).hom).app U b := by
        simp only [Hom.comp_app, ConcreteCategory.comp_apply, tensorWithSection_app_apply,
          sectionOnNonvanishing_def, r]
        rfl
      _ = (tensorWithSection E.sheaf (s i) ≫ φ).app U b :=
        congrArg (fun ψ : E.sheaf ⟶ L.obj ↦ ψ.app U b) hc.symm
      _ = L.sectionOnNonvanishing s i j := by
        rw [Hom.comp_app, ConcreteCategory.comp_apply, hb, L.sectionOnNonvanishing_def]
        have hφ : φ.app ⊤ t = s j := ht.symm
        exact (φ.mapPresheaf.naturality_apply U.leTop.op t).trans
          (congrArg (L.obj.presheaf.map U.leTop.op) hφ)
  · simpa only [tensorWithSection_app_apply, sectionOnNonvanishing_def] using hb

/-- The selected projective coordinate ratios of sections in the Cartier twist belong to the
inverse image of the closed point ideal. -/
private theorem sectionRatio_mem_sections_comap
    {R : Type u} [CommRing R] (c : R →+* Γ(X, ⊤))
    (hcover : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤) (i j : I)
    (p : Proj (MvPolynomial.homogeneousSubmodule I R))
    {x : X} (hx : x ∈ L.obj.nonvanishingLocus (s i))
    (hxp : L.projectiveMap s c hcover x = p)
    (hxE : x ∈ E.support)
    (hvan : L.sectionRatio s i j ∈ E.sections (L.obj.nonvanishingLocus (s i))) :
    L.sectionRatio s i j ∈ ((Scheme.fromSpecResidueField _ p).ker.comap
      (L.projectiveMap s c hcover)).sections (L.obj.nonvanishingLocus (s i)) := by
  let g := L.projectiveMap s c hcover
  let V := Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i)
  let r : Γ(Proj (MvPolynomial.homogeneousSubmodule I R), V) :=
    Proj.awayToSection _ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)
  have he : L.obj.nonvanishingLocus (s i) = g ⁻¹ᵁ V :=
    (L.projectiveMap_preimage_basicOpen s c hcover i).symm
  have hv : p ∉ (Proj (MvPolynomial.homogeneousSubmodule I R)).basicOpen r := by
    intro hp
    have hxr : x ∈ X.basicOpen (L.sectionRatio s i j) := by
      rw [← L.projectiveMap_appLE_awayXRatio s c hcover i j, Scheme.basicOpen_appLE]
      exact ⟨hx, g.mem_preimage.mpr (hxp.symm ▸ hp)⟩
    obtain ⟨z, rfl⟩ := E.range_subschemeι.ge (show x ∈ (E.support : Set X) from hxE)
    have hz := E.subschemeι.mem_preimage.mpr hxr
    rw [Scheme.preimage_basicOpen, E.mem_sections_iff.mp hvan, Scheme.basicOpen_zero] at hz
    exact hz
  let q := Scheme.fromSpecResidueField _ p
  have hr : r ∈ q.ker.sections V := by
    have hV : IsAffineOpen V :=
      Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.X_mem_homogeneousSubmodule i) one_pos
    rw [q.ker.sections_eq_ideal ⟨V, hV⟩, q.ker_apply]
    apply RingHom.mem_ker.mpr
    apply eq_zero_of_basicOpen_eq_bot
    rw [← Scheme.preimage_basicOpen, eq_bot_iff]
    intro z hz
    have hzp : q z = p := by
      have hzr : q z ∈ Set.range q := ⟨z, rfl⟩
      simpa only [q, Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] using hzr
    exact (hv (hzp ▸ q.mem_preimage.mp hz)).elim
  rw [← L.projectiveMap_appLE_awayXRatio s c hcover i j]
  exact q.ker.appLE_mem_sections_comap g he.le hr

/-- A reduced effective Cartier divisor that supports the fibre over a closed point of a projective
map is the scheme-theoretic fibre if, in a coordinate chart containing the divisor, some of the
coordinates are images of sections of `I ⊗ L` that generate along it. -/
theorem comap_ker_fromSpecResidueField_projectiveMap_eq
    {R : Type u} [CommRing R] (c : R →+* Γ(X, ⊤))
    (hcover : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤) (hE : E.IsEffectiveCartier)
    [IsReduced E.subscheme] (p : Proj (MvPolynomial.homogeneousSubmodule I R))
    (hp : IsClosed ({p} : Set _))
    (hpre : (L.projectiveMap s c hcover) ⁻¹' {p} = (E.support : Set X))
    (i : I) (hi : (E.support : Set X) ⊆ L.obj.nonvanishingLocus (s i))
    {J : Type*} (a : J → I) (t : J → Γ(E.sheaf ⊗ L.obj, ⊤))
    (ht : ∀ j, s (a j) = ((E.sheafι ▷ L.obj) ≫ (λ_ L.obj).hom).app ⊤ (t j))
    (hgen : letI := L.property
      letI := hE.isInvertible_sheaf
      ∀ x ∈ E.support, ∃ j, x ∈ (E.sheaf ⊗ L.obj).nonvanishingLocus (t j)) :
    (Scheme.fromSpecResidueField _ p).ker.comap (L.projectiveMap s c hcover) = E := by
  have := L.property
  have := hE.isInvertible_sheaf
  let g := L.projectiveMap s c hcover
  let q := Scheme.fromSpecResidueField _ p
  let F := q.ker.comap g
  have hs : F.support = E.support := by
    apply SetLike.coe_injective
    simpa only [F, support_comap, Closeds.coe_preimage, q, Scheme.Hom.support_ker,
      Scheme.range_fromSpecResidueField, hp.closure_eq] using hpre
  -- Reducedness determines the inclusion from the fibre ideal into the Cartier ideal.
  refine le_antisymm ?_ (le_iff_forall_stalkIdeal_le.mpr fun x ↦ ?_)
  · rw [← E.isReduced_subscheme_iff_radical_eq.mp inferInstance, ← vanishingIdeal_support, ← hs]
    exact le_support_iff_le_vanishingIdeal.mp le_rfl
  by_cases hx : x ∈ E.support
  · obtain ⟨j, hj⟩ := hgen x hx
    obtain ⟨b, hb, hbt⟩ := L.sectionRatio_eq_sheafι s i (a j) (t j) (ht j)
    have hxb : x ∈ E.sheaf.nonvanishingLocus b := by
      have hgood : x ∈ (E.sheaf ⊗ L.obj).nonvanishingLocus
          (tmulRight E.sheaf (L.sectionOnNonvanishing s i i) b) := by
        rw [hbt, nonvanishingLocus_map]
        exact ⟨hi hx, hj⟩
      rw [nonvanishingLocus_tmulRight] at hgood
      exact hgood.1
    -- The ratio generates the Cartier ideal at this point and belongs to the fibre ideal.
    have hmem : L.sectionRatio s i (a j) ∈ F.sections (L.obj.nonvanishingLocus (s i)) :=
      L.sectionRatio_mem_sections_comap s c hcover i (a j) p (hi hx)
        (Set.ext_iff.mp hpre x |>.mpr hx) hx (hb ▸ E.sheafι_app_mem _ b)
    rw [E.stalkIdeal_eq_span_sheafι_of_mem_nonvanishingLocus hxb, Ideal.span_singleton_le_iff_mem,
      hb]
    obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset (hi hx)
    have hres := F.map_mem_sections (homOfLE hWU) hmem
    rw [F.sections_eq_ideal ⟨W, hW⟩] at hres
    rw [F.stalkIdeal_eq_map ⟨W, hW⟩ x hxW, ← X.presheaf.germ_res (homOfLE hWU) x hxW,
      CommRingCat.comp_apply]
    exact Ideal.mem_map_of_mem _ hres
  · rw [F.stalkIdeal_eq_top_of_notMem_support (hs.symm ▸ hx)]
    exact le_top

end TauCeti.AlgebraicGeometry.InvertibleSheaf
