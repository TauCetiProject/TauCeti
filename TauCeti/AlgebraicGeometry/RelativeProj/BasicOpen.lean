/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Basic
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
(`CategoryTheory.CommMon.relativeProjMap_preimage_relativeProjBasicOpen`), and the projection
`Proj_Y(g^* A) ⟶ Proj_X(A)` of the base change along `g : Y ⟶ X` pulls `D₊(b)` back to the
standard open of the pullback of `b` to `g⁻¹ U` (`GradedQuasicoherentAlgebra.`
`relativeProjPullbackHom_preimage_relativeProjBasicOpen`, in `TauCeti.AlgebraicGeometry`).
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
* `GradedQuasicoherentAlgebra.relativeProjPullbackHom_preimage_relativeProjBasicOpen`, in
  `TauCeti.AlgebraicGeometry`: so does the base change projection of relative `Proj`s.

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
  rfl

/-- A point of the chart over an affine open `V` lies over `V`. -/
private theorem relativeProjCover_f_mem_relativeProjToBase_preimage (V : X.AffineZariskiSite)
    (z : Proj (A.gradedSectionsGrading V.toOpens)) :
    A.relativeProjToBase (A.relativeProjCover.f V z) ∈ V.toOpens := by
  have h : A.relativeProjCover.f V z ∈ A.relativeProjToBase ⁻¹ᵁ V.toOpens := by
    rw [relativeProjToBase_preimage]
    exact ⟨z, rfl⟩
  exact h

/-- A point of `Proj_X(A)` over an affine open `V` lies in the chart over `V`. -/
private theorem exists_relativeProjCover_f_eq (V : X.AffineZariskiSite) {x : A.relativeProj}
    (hx : A.relativeProjToBase x ∈ V.toOpens) :
    ∃ z : Proj (A.gradedSectionsGrading V.toOpens), A.relativeProjCover.f V z = x := by
  have hx : x ∈ A.relativeProjToBase ⁻¹ᵁ V.toOpens := hx
  rw [relativeProjToBase_preimage] at hx
  exact hx

omit [∀ n, (A.X n).IsQuasicoherent] in
/-- The morphism of projective spectra induced by restriction of sections along `K ≤ V` pulls the
standard open of `b|_V` back to the standard open of `b|_K`. -/
private theorem proj_map_restrictGradedSectionsGradedHom_preimage_basicOpen {U V K : X.Opens}
    (i : K ⟶ V) (hi) (h : V ≤ U) (b : ⨁ n, Γ(A.X n, U)) :
    Proj.map (A.restrictGradedSectionsGradedHom i) hi ⁻¹ᵁ
        Proj.basicOpen _ (A.restrictGradedSections (homOfLE h) b) =
      Proj.basicOpen _ (A.restrictGradedSections (homOfLE (i.le.trans h)) b) := by
  rw [Proj.map_preimage_basicOpen, restrictGradedSectionsGradedHom_apply,
    restrictGradedSections_restrictGradedSections]
  rfl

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
    ⟨relativeProjCover_f_mem_relativeProjToBase_preimage V z,
      hwz ▸ relativeProjCover_f_mem_relativeProjToBase_preimage W w⟩
  let K := V.basicOpen f
  let iV : K ⟶ V := homOfLE (V.basicOpen_le f)
  let iW : K ⟶ W := homOfLE ⟨g, e.symm⟩
  obtain ⟨k, hk⟩ := exists_relativeProjCover_f_eq K hy
  have hkV : A.relativeProjGluingData.functor.map iV k = z :=
    (A.relativeProjCover.f V).isOpenEmbedding.injective (by
      rw [← hk, ← relativeProjGluingData_functor_map_comp_relativeProjCover_f A iV]
      rfl)
  have hkW : A.relativeProjGluingData.functor.map iW k = w :=
    (A.relativeProjCover.f W).isOpenEmbedding.injective (by
      rw [hwz, ← hk, ← relativeProjGluingData_functor_map_comp_relativeProjCover_f A iW]
      rfl)
  have hk' : k ∈ A.relativeProjGluingData.functor.map iW ⁻¹ᵁ
      Proj.basicOpen _ (A.restrictGradedSections (homOfLE hW) b) := by
    have hw' := hkW.symm ▸ hw
    exact hw'
  rw [relativeProjGluingData_functor_map_preimage_basicOpen,
    ← relativeProjGluingData_functor_map_preimage_basicOpen iV h] at hk'
  have hk'' : A.relativeProjGluingData.functor.map iV k ∈
      Proj.basicOpen _ (A.restrictGradedSections (homOfLE h) b) := hk'
  rwa [hkV] at hk''

/-- Over an affine open `U`, the standard open `D₊(b)` is the image of the standard open of the
chart over `U`. -/
theorem relativeProjBasicOpen_eq_image (U : X.AffineZariskiSite) (b : ⨁ n, Γ(A.X n, U.toOpens)) :
    A.relativeProjBasicOpen b =
      A.relativeProjCover.f U ''ᵁ Proj.basicOpen (A.gradedSectionsGrading U.toOpens) b := by
  have hb : A.restrictGradedSections (homOfLE (le_refl U.toOpens)) b = b := by
    rw [Subsingleton.elim (homOfLE _) (𝟙 _), restrictGradedSections_id, RingHom.id_apply]
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨W, hW, w, -, rfl⟩ := (mem_relativeProjBasicOpen_iff b x).mp hx
    obtain ⟨z, hz⟩ := exists_relativeProjCover_f_eq U
      (hW (relativeProjCover_f_mem_relativeProjToBase_preimage W w))
    refine ⟨z, ?_, hz⟩
    have hz' : z ∈ A.relativeProjCover.f U ⁻¹ᵁ A.relativeProjBasicOpen b := by
      have hx' := hz ▸ hx
      exact hx'
    rwa [relativeProjCover_f_preimage_relativeProjBasicOpen b U le_rfl, hb] at hz'
  · rintro _ ⟨z, hz, rfl⟩
    refine (mem_relativeProjBasicOpen_iff b _).mpr ⟨U, le_rfl, z, ?_, rfl⟩
    rwa [hb]

/-- The standard open `D₊(b)` of a section over `U` lies over `U`. -/
theorem relativeProjBasicOpen_le {U : X.Opens} (b : ⨁ n, Γ(A.X n, U)) :
    A.relativeProjBasicOpen b ≤ A.relativeProjToBase ⁻¹ᵁ U := by
  intro x hx
  obtain ⟨V, h, z, -, rfl⟩ := (mem_relativeProjBasicOpen_iff b x).mp hx
  exact h (relativeProjCover_f_mem_relativeProjToBase_preimage V z)

/-- A point of `Proj_X(A)` over an open `U` lies in the chart over some affine open `V ≤ U`. -/
private theorem exists_relativeProjCover_f_eq_of_mem {U : X.Opens} {x : A.relativeProj}
    (hx : A.relativeProjToBase x ∈ U) :
    ∃ (V : X.AffineZariskiSite) (_ : V.toOpens ≤ U) (z : Proj (A.gradedSectionsGrading V.toOpens)),
      A.relativeProjCover.f V z = x := by
  obtain ⟨_, hV, hxV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  obtain ⟨z, hz⟩ := exists_relativeProjCover_f_eq ⟨_, hV⟩ hxV
  exact ⟨⟨_, hV⟩, hVU, z, hz⟩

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
  · obtain ⟨V, hV, z, rfl⟩ := exists_relativeProjCover_f_eq_of_mem hx.2
    have hz : z ∈ A.relativeProjCover.f V ⁻¹ᵁ A.relativeProjBasicOpen b := hx.1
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
    have h := congr($(ι_relativeProjMap φ hφ V) z)
    exact h
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨V, h, z, hz, hzx⟩ := (mem_relativeProjBasicOpen_iff b _).mp hx
    have hxV : A.relativeProjToBase x ∈ V.toOpens := by
      rw [← relativeProjMap_relativeProjToBase φ hφ, Scheme.Hom.comp_apply, ← hzx]
      exact relativeProjCover_f_mem_relativeProjToBase_preimage V z
    obtain ⟨w, rfl⟩ := exists_relativeProjCover_f_eq V hxV
    rw [hmap] at hzx
    rw [(B.relativeProjCover.f V).isOpenEmbedding.injective hzx] at hz
    exact (mem_relativeProjBasicOpen_iff _ _).mpr ⟨V, h, w, (hchart V h w).mp hz, rfl⟩
  · obtain ⟨V, h, z, hz, rfl⟩ := (mem_relativeProjBasicOpen_iff _ x).mp hx
    exact (mem_relativeProjBasicOpen_iff b _).mpr ⟨V, h, _, (hchart V h z).mpr hz, (hmap V z).symm⟩

end Map

end

end CategoryTheory.CommMon

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

open _root_.AlgebraicGeometry CategoryTheory.CommMon Scheme.AffineZariskiSite

universe u

variable {X Y : Scheme.{u}} (A : GradedQuasicoherentAlgebra Y) (g : X ⟶ Y)

/-- A point of `Proj_X(g^* A)` lying over `g⁻¹ U` lies in the chart over an affine open `V` of `X`
with `V ≤ g⁻¹ U'` for an affine open `U' ≤ U` of `Y`. -/
private theorem exists_relativeProjCover_f_eq_of_mem_preimage {U : Y.Opens}
    {x : ((pullback g).obj A).obj.relativeProj}
    (hx : g (((pullback g).obj A).obj.relativeProjToBase x) ∈ U) :
    ∃ (U' : Y.AffineZariskiSite) (_ : U'.toOpens ≤ U) (V : X.AffineZariskiSite)
      (_ : V.toOpens ≤ g ⁻¹ᵁ U'.toOpens)
      (z : Proj (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens)),
        ((pullback g).obj A).obj.relativeProjCover.f V z = x := by
  obtain ⟨_, hU', hxU', hU'U⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hx
  obtain ⟨_, hV, hxV, hVU'⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show ((pullback g).obj A).obj.relativeProjToBase x ∈ g ⁻¹ᵁ _ from hxU')
  let V : X.AffineZariskiSite := ⟨_, hV⟩
  have hxV : x ∈ ((pullback g).obj A).obj.relativeProjToBase ⁻¹ᵁ V.toOpens := hxV
  rw [relativeProjToBase_preimage] at hxV
  obtain ⟨z, hz⟩ := hxV
  exact ⟨⟨_, hU'⟩, hU'U, V, hVU', z, hz⟩

/-- **Standard opens under base change.** For `g : X ⟶ Y`, the projection
`Proj_X(g^* A) ⟶ Proj_Y(A)` pulls the standard open `D₊(b)` of a section `b` of `A` over `U` back
to the standard open of the pullback of `b` to a section of `g^* A` over `g⁻¹ U`. -/
theorem relativeProjPullbackHom_preimage_relativeProjBasicOpen {U : Y.Opens}
    (b : ⨁ n, Γ(A.obj.X n, U)) :
    relativeProjPullbackHom A g ⁻¹ᵁ A.obj.relativeProjBasicOpen b =
      ((pullback g).obj A).obj.relativeProjBasicOpen (pullbackGradedSections g A le_rfl b) := by
  -- On the chart over an affine `V ≤ g⁻¹ U'`, with `U' ≤ U` affine, both are the standard open of
  -- the pullback of `b|_{U'}` to `V`.
  have hchart (U' : Y.AffineZariskiSite) (hU' : U'.toOpens ≤ U) (V : X.AffineZariskiSite)
      (hV : V.toOpens ≤ g ⁻¹ᵁ U'.toOpens)
      (z : Proj (((pullback g).obj A).obj.gradedSectionsGrading V.toOpens)) :
      relativeProjPullbackHom A g (((pullback g).obj A).obj.relativeProjCover.f V z) ∈
          A.obj.relativeProjBasicOpen b ↔
        z ∈ Proj.basicOpen _ (((pullback g).obj A).obj.restrictGradedSections
          (homOfLE (hV.trans (g.preimage_mono hU'))) (pullbackGradedSections g A le_rfl b)) := by
    have e : relativeProjPullbackHom A g (((pullback g).obj A).obj.relativeProjCover.f V z) =
        A.obj.relativeProjCover.f U' (Proj.map (pullbackGradedSectionsGradedHom g A hV)
          (A.irrelevant_le_map_pullbackGradedSectionsGradedHom g hV U'.property V.property) z) := by
      have h := congr($(relativeProjCover_f_relativeProjPullbackHom A g V U' hV) z)
      exact h
    have hU'b := relativeProjCover_f_preimage_relativeProjBasicOpen b U' hU'
    rw [e]
    -- membership in a preimage is membership of the image
    refine (SetLike.ext_iff.mp hU'b _).trans ?_
    refine (SetLike.ext_iff.mp (Proj.map_preimage_basicOpen _ _ _) z).trans ?_
    rw [pullbackGradedSectionsGradedHom_apply, pullbackGradedSections_restrictGradedSections,
      restrictGradedSections_pullbackGradedSections]
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have hxU : g (((pullback g).obj A).obj.relativeProjToBase x) ∈ U := by
      rw [← Scheme.Hom.comp_apply, ← relativeProjPullbackHom_relativeProjToBase,
        Scheme.Hom.comp_apply]
      exact relativeProjBasicOpen_le b hx
    obtain ⟨U', hU', V, hV, z, rfl⟩ := exists_relativeProjCover_f_eq_of_mem_preimage A g hxU
    exact (mem_relativeProjBasicOpen_iff _ _).mpr
      ⟨V, hV.trans (g.preimage_mono hU'), z, (hchart U' hU' V hV z).mp hx, rfl⟩
  · have hxU : g (((pullback g).obj A).obj.relativeProjToBase x) ∈ U :=
      relativeProjBasicOpen_le _ hx
    obtain ⟨U', hU', V, hV, z, rfl⟩ := exists_relativeProjCover_f_eq_of_mem_preimage A g hxU
    have hz : z ∈ ((pullback g).obj A).obj.relativeProjCover.f V ⁻¹ᵁ
        ((pullback g).obj A).obj.relativeProjBasicOpen (pullbackGradedSections g A le_rfl b) := hx
    rw [relativeProjCover_f_preimage_relativeProjBasicOpen _ V (hV.trans (g.preimage_mono hU'))]
      at hz
    exact (hchart U' hU' V hV z).mpr hz

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
