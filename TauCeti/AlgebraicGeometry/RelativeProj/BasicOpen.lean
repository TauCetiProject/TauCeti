/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeProj.Map

/-!
# Standard opens of a relative `Proj`

Let `A` be a graded algebra on a scheme `X` with quasi-coherent homogeneous components, and let
`b ∈ ⨁ n, Γ(Aₙ, U)` be a section of `A` over an open `U` of `X`. Over every affine open `V ≤ U`
the restriction of `b` to `V` has a standard open `D₊(b|_V)` in the chart `Proj (⨁ n, Γ(Aₙ, V))`
of the relative `Proj`. The *standard open* `D₊(b)` of `Proj_X(A)` is the union of their images
(`CategoryTheory.CommMon.relativeProjBasicOpen`). It lies over `U`.

The standard opens of the charts are compatible with the transition maps of the charts, since
the morphism of projective spectra induced by a graded ring homomorphism `ψ` pulls `D₊(c)` back to
`D₊(ψ c)` (`AlgebraicGeometry.Proj.map_preimage_basicOpen`). Hence `D₊(b)` meets the chart over
an affine open `V ≤ U` exactly in `D₊(b|_V)`
(`CategoryTheory.CommMon.relativeProjCover_f_preimage_relativeProjBasicOpen`), so that `D₊(b)` can
be computed on any chart over `U`, and its formation commutes with restriction of `b` to smaller
opens (`CategoryTheory.CommMon.relativeProjBasicOpen_restrictGradedSections`).

Standard opens are functorial. The morphism of relative `Proj`s induced by a morphism `φ : B ⟶ A`
of graded algebras pulls `D₊(b)` back to `D₊(φ b)`
(`CategoryTheory.CommMon.relativeProjMap_preimage_relativeProjBasicOpen`), and so does the
projection from the relative `Proj` of a base change of `A`
(`TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.BasicOpen`).
These are the opens on which a morphism to a relative `Proj` is computed chart by chart, for
instance the morphism from a scheme with a relatively ample invertible sheaf to the relative `Proj`
of its section algebra.

## Main definitions

* `CategoryTheory.CommMon.relativeProjBasicOpen A b`: the standard open `D₊(b)` of `Proj_X(A)`.

## Main results

* `CategoryTheory.CommMon.mem_relativeProjBasicOpen_iff`: the points of `D₊(b)` are the images of
  the points of the standard opens `D₊(b|_V)` of the charts over affine opens `V ≤ U`.
* `CategoryTheory.CommMon.relativeProjCover_f_preimage_relativeProjBasicOpen`: the chart over an
  affine open `V ≤ U` meets `D₊(b)` in `D₊(b|_V)`.
* `CategoryTheory.CommMon.relativeProjBasicOpen_le`: `D₊(b)` lies over `U`.
* `CategoryTheory.CommMon.relativeProjBasicOpen_restrictGradedSections`: for `U' ≤ U`, the standard
  open of the restriction of `b` to `U'` is the part of `D₊(b)` over `U'`.
* `CategoryTheory.CommMon.relativeProjMap_preimage_relativeProjBasicOpen`: morphisms of relative
  `Proj`s pull standard opens back to standard opens.

## References

* [The Stacks Project, Section 27.15, Relative Proj](https://stacks.math.columbia.edu/tag/01NM)
* [Stacks, Section 27.8, Proj of a graded ring](https://stacks.math.columbia.edu/tag/01M3)
-/

public section

open CategoryTheory DirectSum

namespace CategoryTheory.CommMon

open _root_.AlgebraicGeometry Scheme.AffineZariskiSite

universe u

noncomputable section

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]

/-- The **standard open** `D₊(b)` of the relative `Proj` attached to a section `b` of `A` over an
open `U`: the union, over the affine opens `V ≤ U`, of the images of the standard opens
`D₊(b|_V)` of the charts `Proj (⨁ n, Γ(Aₙ, V))`. -/
def relativeProjBasicOpen {U : X.Opens} (b : ⨁ n, Γ(A.X n, U)) : A.relativeProj.Opens :=
  ⨆ (V : X.AffineZariskiSite) (h : V.toOpens ≤ U),
    A.relativeProjCover.f V ''ᵁ
      Proj.basicOpen (A.gradedSectionsGrading V.toOpens) (A.restrictGradedSections (homOfLE h) b)

variable {A}

/-- **Points of a standard open.** A point of `Proj_X(A)` lies in `D₊(b)` exactly when it is the
image of a point of the standard open `D₊(b|_V)` of the chart over some affine open `V ≤ U`. -/
theorem mem_relativeProjBasicOpen_iff {U : X.Opens} (b : ⨁ n, Γ(A.X n, U))
    (x : A.relativeProj) :
    x ∈ A.relativeProjBasicOpen b ↔
      ∃ (V : X.AffineZariskiSite) (h : V.toOpens ≤ U)
        (z : Proj (A.gradedSectionsGrading V.toOpens)),
        z ∈ Proj.basicOpen _ (A.restrictGradedSections (homOfLE h) b) ∧
          A.relativeProjCover.f V z = x := by
  simp only [relativeProjBasicOpen, TopologicalSpace.Opens.mem_iSup]
  -- the image `f ''ᵁ O` of an open is the set image `f '' O` (`Scheme.Hom.coe_image`)
  exact exists_congr fun V ↦ exists_congr fun h ↦ Set.mem_image _ _ _

omit [∀ n, (A.X n).IsQuasicoherent] in
/-- The morphism of projective spectra induced by restriction of sections along `K ≤ V` pulls the
standard open of `b|_V` back to the standard open of `b|_K`. -/
private theorem proj_map_restrictGradedSectionsGradedHom_preimage_basicOpen {U V K : X.Opens}
    (i : K ⟶ V) (hi) (h : V ≤ U) (b : ⨁ n, Γ(A.X n, U)) :
    Proj.map (A.restrictGradedSectionsGradedHom i) hi ⁻¹ᵁ
        Proj.basicOpen _ (A.restrictGradedSections (homOfLE h) b) =
      Proj.basicOpen _ (A.restrictGradedSections (homOfLE (i.le.trans h)) b) := by
  rw [Proj.map_preimage_basicOpen, restrictGradedSectionsGradedHom_apply,
    restrictGradedSections_restrictGradedSections, Subsingleton.elim (i ≫ homOfLE h) (homOfLE _)]

/-- The transition map of the charts along an arrow `K ⟶ V` of the small affine Zariski site pulls
the standard open of `b|_V` back to the standard open of `b|_K`. -/
private theorem relativeProjGluingData_functor_map_preimage_basicOpen {U : X.Opens}
    {K V : X.AffineZariskiSite} (i : K ⟶ V) (h : V.toOpens ≤ U) (b : ⨁ n, Γ(A.X n, U)) :
    A.relativeProjGluingData.functor.map i ⁻¹ᵁ
        Proj.basicOpen _ (A.restrictGradedSections (homOfLE h) b) =
      Proj.basicOpen _
        (A.restrictGradedSections (homOfLE ((toOpens_mono (leOfHom i)).trans h)) b) :=
  -- the transition map is `Proj.map` of restriction along `(toOpensFunctor X).map i`, whose
  -- source and target are `K.toOpens` and `V.toOpens` by definition
  proj_map_restrictGradedSectionsGradedHom_preimage_basicOpen ((toOpensFunctor X).map i) _ h b

/-- **Standard opens on the charts.** The chart of `Proj_X(A)` over an affine open `V ≤ U` meets
the standard open `D₊(b)` in the standard open `D₊(b|_V)` of `Proj (⨁ n, Γ(Aₙ, V))`. -/
theorem relativeProjCover_f_preimage_relativeProjBasicOpen {U : X.Opens} (b : ⨁ n, Γ(A.X n, U))
    (V : X.AffineZariskiSite) (h : V.toOpens ≤ U) :
    A.relativeProjCover.f V ⁻¹ᵁ A.relativeProjBasicOpen b =
      Proj.basicOpen _ (A.restrictGradedSections (homOfLE h) b) := by
  refine le_antisymm (fun z hz ↦ ?_) fun z hz ↦ (mem_relativeProjBasicOpen_iff b _).mpr
    ⟨V, h, z, hz, rfl⟩
  obtain ⟨W, hW, w, hw, hwz⟩ := (mem_relativeProjBasicOpen_iff b _).mp hz
  -- The point lies over a basic open `K` of both `V` and `W`, and comes from the chart over `K`.
  obtain ⟨f, g, e, hy⟩ := exists_basicOpen_le_affine_inter V.property W.property
    (A.relativeProjToBase (A.relativeProjCover.f V z))
    ⟨(Scheme.Hom.mem_preimage _).mp (A.relativeProjCover_f_mem_relativeProjToBase_preimage V z),
      hwz ▸ (Scheme.Hom.mem_preimage _).mp
        (A.relativeProjCover_f_mem_relativeProjToBase_preimage W w)⟩
  let K := V.basicOpen f
  let iV : K ⟶ V := homOfLE (V.basicOpen_le f)
  let iW : K ⟶ W := homOfLE ⟨g, e.symm⟩
  obtain ⟨k, hk⟩ := A.exists_relativeProjCover_f_eq K ((Scheme.Hom.mem_preimage _).mpr hy)
  have hkV : A.relativeProjGluingData.functor.map iV k = z :=
    (A.relativeProjCover.f V).isOpenEmbedding.injective (by
      rw [← hk, ← relativeProjGluingData_functor_map_comp_relativeProjCover_f A iV]
      exact (Scheme.Hom.comp_apply _ _ _).symm)
  have hkW : A.relativeProjGluingData.functor.map iW k = w :=
    (A.relativeProjCover.f W).isOpenEmbedding.injective (by
      rw [hwz, ← hk, ← relativeProjGluingData_functor_map_comp_relativeProjCover_f A iW]
      exact (Scheme.Hom.comp_apply _ _ _).symm)
  have hk' : k ∈ A.relativeProjGluingData.functor.map iW ⁻¹ᵁ
      Proj.basicOpen _ (A.restrictGradedSections (homOfLE hW) b) :=
    (Scheme.Hom.mem_preimage _).mpr (hkW ▸ hw)
  rw [relativeProjGluingData_functor_map_preimage_basicOpen,
    ← relativeProjGluingData_functor_map_preimage_basicOpen iV h] at hk'
  rw [← hkV]
  exact (Scheme.Hom.mem_preimage _).mp hk'

/-- Over an affine open `U`, the standard open `D₊(b)` is the image of the standard open of the
chart over `U`. -/
theorem relativeProjBasicOpen_eq_image (U : X.AffineZariskiSite) (b : ⨁ n, Γ(A.X n, U.toOpens)) :
    A.relativeProjBasicOpen b =
      A.relativeProjCover.f U ''ᵁ Proj.basicOpen (A.gradedSectionsGrading U.toOpens) b := by
  have hb : A.restrictGradedSections (homOfLE (le_refl U.toOpens)) b = b := by
    rw [Subsingleton.elim (homOfLE _) (𝟙 _), restrictGradedSections_id, RingHom.id_apply]
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨W, hW, w, -, rfl⟩ := (mem_relativeProjBasicOpen_iff b x).mp hx
    obtain ⟨z, hz⟩ := A.exists_relativeProjCover_f_eq U (A.relativeProjToBase.preimage_mono hW
      (A.relativeProjCover_f_mem_relativeProjToBase_preimage W w))
    have hz' : z ∈ A.relativeProjCover.f U ⁻¹ᵁ A.relativeProjBasicOpen b :=
      (Scheme.Hom.mem_preimage _).mpr (hz ▸ hx)
    rw [relativeProjCover_f_preimage_relativeProjBasicOpen b U le_rfl, hb] at hz'
    rw [← hz]
    exact (Scheme.Hom.apply_mem_image_iff _).mpr hz'
  · rintro _ ⟨z, hz, rfl⟩
    refine (mem_relativeProjBasicOpen_iff b _).mpr ⟨U, le_rfl, z, ?_, rfl⟩
    rwa [hb]

/-- The standard open `D₊(b)` of a section over `U` lies over `U`. -/
theorem relativeProjBasicOpen_le {U : X.Opens} (b : ⨁ n, Γ(A.X n, U)) :
    A.relativeProjBasicOpen b ≤ A.relativeProjToBase ⁻¹ᵁ U := by
  intro x hx
  obtain ⟨V, h, z, -, rfl⟩ := (mem_relativeProjBasicOpen_iff b x).mp hx
  exact A.relativeProjToBase.preimage_mono h
    (A.relativeProjCover_f_mem_relativeProjToBase_preimage V z)

/-- **Standard opens commute with restriction.** For an open `U' ≤ U`, the standard open of the
restriction of `b` to `U'` is the part of `D₊(b)` over `U'`. -/
theorem relativeProjBasicOpen_restrictGradedSections {U U' : X.Opens} (j : U' ⟶ U)
    (b : ⨁ n, Γ(A.X n, U)) :
    A.relativeProjBasicOpen (A.restrictGradedSections j b) =
      A.relativeProjBasicOpen b ⊓ A.relativeProjToBase ⁻¹ᵁ U' := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · refine ⟨?_, relativeProjBasicOpen_le _ hx⟩
    obtain ⟨V, h, z, hz, rfl⟩ := (mem_relativeProjBasicOpen_iff _ x).mp hx
    refine (mem_relativeProjBasicOpen_iff b _).mpr ⟨V, h.trans (leOfHom j), z, ?_, rfl⟩
    rwa [restrictGradedSections_restrictGradedSections] at hz
  · obtain ⟨V, hV, z, rfl⟩ := A.exists_relativeProjCover_f_eq_of_mem hx.2
    have hz : z ∈ A.relativeProjCover.f V ⁻¹ᵁ A.relativeProjBasicOpen b :=
      (Scheme.Hom.mem_preimage _).mpr hx.1
    rw [relativeProjCover_f_preimage_relativeProjBasicOpen b V (hV.trans (leOfHom j))] at hz
    refine (mem_relativeProjBasicOpen_iff _ _).mpr ⟨V, hV, z, ?_, rfl⟩
    rwa [restrictGradedSections_restrictGradedSections]

section Map

variable {B : CommMon (GradedObject ℕ X.Modules)} [∀ n, (B.X n).IsQuasicoherent] (φ : B ⟶ A)
  (hφ : ∀ U : X.Opens, IsAffineOpen U →
    HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom φ U))

/-- **Standard opens are functorial.** The morphism `Proj_X(A) ⟶ Proj_X(B)` induced by a morphism
`φ : B ⟶ A` of graded algebras pulls the standard open `D₊(b)` back to `D₊(φ b)`. -/
@[simp]
theorem relativeProjMap_preimage_relativeProjBasicOpen {U : X.Opens} (b : ⨁ n, Γ(B.X n, U)) :
    relativeProjMap φ hφ ⁻¹ᵁ B.relativeProjBasicOpen b =
      A.relativeProjBasicOpen (gradedSectionsMap φ U b) := by
  -- On the chart over an affine `V ≤ U`, both are `D₊(φ (b|_V))`.
  have hchart (V : X.AffineZariskiSite) (h : V.toOpens ≤ U)
      (z : Proj (A.gradedSectionsGrading V.toOpens)) :
      Proj.map (gradedSectionsGradedHom φ V.toOpens) (hφ V.toOpens V.property) z ∈
          Proj.basicOpen _ (B.restrictGradedSections (homOfLE h) b) ↔
        z ∈ Proj.basicOpen _ (A.restrictGradedSections (homOfLE h) (gradedSectionsMap φ U b)) := by
    rw [← Scheme.Hom.mem_preimage, Proj.map_preimage_basicOpen, gradedSectionsGradedHom_apply,
      gradedSectionsMap_restrictGradedSections]
  have hmap (V : X.AffineZariskiSite) (z : Proj (A.gradedSectionsGrading V.toOpens)) :
      relativeProjMap φ hφ (A.relativeProjCover.f V z) =
        B.relativeProjCover.f V
          (Proj.map (gradedSectionsGradedHom φ V.toOpens) (hφ V.toOpens V.property) z) := by
    -- `ι_relativeProjMap` is stated for `colimit.ι`, which is the chart `relativeProjCover.f`
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congr($(ι_relativeProjMap φ hφ V) z).trans (Scheme.Hom.comp_apply _ _ _))
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨V, h, z, hz, hzx⟩ := (mem_relativeProjBasicOpen_iff b _).mp hx
    have hxV : x ∈ A.relativeProjToBase ⁻¹ᵁ V.toOpens := by
      rw [Scheme.Hom.mem_preimage, ← relativeProjMap_relativeProjToBase φ hφ,
        Scheme.Hom.comp_apply, ← hzx]
      exact (Scheme.Hom.mem_preimage _).mp
        (B.relativeProjCover_f_mem_relativeProjToBase_preimage V z)
    obtain ⟨w, rfl⟩ := A.exists_relativeProjCover_f_eq V hxV
    rw [hmap] at hzx
    rw [(B.relativeProjCover.f V).isOpenEmbedding.injective hzx] at hz
    exact (mem_relativeProjBasicOpen_iff _ _).mpr ⟨V, h, w, (hchart V h w).mp hz, rfl⟩
  · obtain ⟨V, h, z, hz, rfl⟩ := (mem_relativeProjBasicOpen_iff _ x).mp hx
    exact (mem_relativeProjBasicOpen_iff b _).mpr ⟨V, h, _, (hchart V h z).mpr hz, (hmap V z).symm⟩

end Map

end

end CategoryTheory.CommMon
