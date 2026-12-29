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
opens (`CategoryTheory.CommMon.relativeProjBasicOpen_restrictGradedSections`). Computing on the
charts, `D₊(0) = ∅`, `D₊(1)` is everything over `U`, `D₊(b b') = D₊(b) ∩ D₊(b')` and
`D₊(bⁿ) = D₊(b)` for `n > 0`, as for the standard opens of `Proj` of a graded ring.

Standard opens are functorial. The morphism of relative `Proj`s induced by a morphism `φ : B ⟶ A`
of graded algebras pulls `D₊(b)` back to `D₊(φ b)`
(`CategoryTheory.CommMon.relativeProjMap_preimage_relativeProjBasicOpen`), and so does the
projection from the relative `Proj` of a base change of `A`
(`TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.BasicOpen`).
These are the opens on which a morphism to a relative `Proj` is computed chart by chart, for
instance the morphism from a scheme with a relatively ample invertible sheaf to the relative `Proj`
of its section algebra.

Over an affine open `U`, the functions on `D₊(b)` are those on the standard open `D₊(b)` of the
chart `Proj B`, `B = ⨁ n, Γ(Aₙ, U)`, that is, the fractions `a / bᵏ` of the homogeneous
localization `B_(b)` (`AlgebraicGeometry.Proj.awayToSection`, an isomorphism when `b` is
homogeneous of positive degree), transported along the chart
(`CategoryTheory.CommMon.relativeProjAwayToSection`).

## Main definitions

* `CategoryTheory.CommMon.relativeProjBasicOpen A b`: the standard open `D₊(b)` of `Proj_X(A)`.
* `CategoryTheory.CommMon.relativeProjAwayToSection`: the ring homomorphism
  `B_(b) ⟶ Γ(Proj_X(A), D₊(b))` for a section `b` of `A` over an affine open.

## Main results

* `CategoryTheory.CommMon.mem_relativeProjBasicOpen_iff`: the points of `D₊(b)` are the images of
  the points of the standard opens `D₊(b|_V)` of the charts over affine opens `V ≤ U`.
* `CategoryTheory.CommMon.relativeProjCover_f_preimage_relativeProjBasicOpen`: the chart over an
  affine open `V ≤ U` meets `D₊(b)` in `D₊(b|_V)`;
  `CategoryTheory.CommMon.relativeProjCover_f_preimage_relativeProjBasicOpen_self` is the case
  `V = U`.
* `CategoryTheory.CommMon.relativeProjBasicOpen_le`: `D₊(b)` lies over `U`.
* `CategoryTheory.CommMon.isAffineOpen_relativeProjBasicOpen`: over an affine open, the standard
  open of a homogeneous section of positive degree is affine.
* `CategoryTheory.CommMon.relativeProjBasicOpen_zero`,
  `CategoryTheory.CommMon.relativeProjBasicOpen_one`,
  `CategoryTheory.CommMon.relativeProjBasicOpen_mul`,
  `CategoryTheory.CommMon.relativeProjBasicOpen_pow`: standard opens of `0`, `1`, products and
  positive powers.
* `CategoryTheory.CommMon.relativeProjBasicOpen_restrictGradedSections`: for `U' ≤ U`, the standard
  open of the restriction of `b` to `U'` is the part of `D₊(b)` over `U'`;
  `CategoryTheory.CommMon.relativeProjBasicOpen_of_presheaf_map` is its form for homogeneous `b`.
* `CategoryTheory.CommMon.relativeProjMap_preimage_relativeProjBasicOpen`: morphisms of relative
  `Proj`s pull standard opens back to standard opens.
* `CategoryTheory.CommMon.bijective_relativeProjAwayToSection`: for a homogeneous section of
  positive degree, the functions on its standard open are the homogeneous localization;
  `CategoryTheory.CommMon.relativeProjCover_f_app_relativeProjAwayToSection` computes them on the
  chart.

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

/-- The chart over an affine open `U` meets the standard open `D₊(b)` of a section `b` over `U` in
the standard open `D₊(b)` of the chart. -/
theorem relativeProjCover_f_preimage_relativeProjBasicOpen_self (U : X.AffineZariskiSite)
    (b : ⨁ n, Γ(A.X n, U.toOpens)) :
    -- the ascription states the equation in the opens of `Proj`, the chart's source up to
    -- unfolding, so that `eqToHom` of it is a morphism of opens of `Proj`
    (A.relativeProjCover.f U ⁻¹ᵁ A.relativeProjBasicOpen b :
      (Proj (A.gradedSectionsGrading U.toOpens)).Opens) =
        Proj.basicOpen (A.gradedSectionsGrading U.toOpens) b :=
  (relativeProjCover_f_preimage_relativeProjBasicOpen b U le_rfl).trans (by
    rw [Subsingleton.elim (homOfLE _) (𝟙 _), restrictGradedSections_id, RingHom.id_apply])

/-- **Standard opens over affine opens are affine.** Over an affine open `U`, the standard open
`D₊(a)` of a homogeneous section `a` of positive degree is affine: it is the image of the affine
standard open `D₊(a)` of the chart over `U`. -/
theorem isAffineOpen_relativeProjBasicOpen (U : X.AffineZariskiSite) {n : ℕ} (hn : 0 < n)
    (a : Γ(A.X n, U.toOpens)) :
    IsAffineOpen (A.relativeProjBasicOpen (DirectSum.of (fun n ↦ Γ(A.X n, U.toOpens)) n a)) := by
  rw [relativeProjBasicOpen_eq_image]
  exact (Proj.isAffineOpen_basicOpen _ _ (A.of_mem_gradedSectionsGrading n a)
    hn).image_of_isOpenImmersion (H := A.isOpenImmersion_relativeProjCover_f U) _

/-- The standard open `D₊(b)` of a section over `U` lies over `U`. -/
theorem relativeProjBasicOpen_le {U : X.Opens} (b : ⨁ n, Γ(A.X n, U)) :
    A.relativeProjBasicOpen b ≤ A.relativeProjToBase ⁻¹ᵁ U := by
  intro x hx
  obtain ⟨V, h, z, -, rfl⟩ := (mem_relativeProjBasicOpen_iff b x).mp hx
  exact A.relativeProjToBase.preimage_mono h
    (A.relativeProjCover_f_mem_relativeProjToBase_preimage V z)

/-- A point of the chart over an affine open `V ≤ U` lies in `D₊(b)` exactly when it lies in the
standard open `D₊(b|_V)` of the chart. -/
theorem relativeProjCover_f_mem_relativeProjBasicOpen_iff {U : X.Opens} (b : ⨁ n, Γ(A.X n, U))
    (V : X.AffineZariskiSite) (h : V.toOpens ≤ U) (z : Proj (A.gradedSectionsGrading V.toOpens)) :
    A.relativeProjCover.f V z ∈ A.relativeProjBasicOpen b ↔
      z ∈ Proj.basicOpen _ (A.restrictGradedSections (homOfLE h) b) :=
  (Scheme.Hom.mem_preimage _).symm.trans
    (SetLike.ext_iff.mp (relativeProjCover_f_preimage_relativeProjBasicOpen b V h) z)

/-- An open lying over `U` is the standard open `D₊(b)` as soon as it meets every chart over an
affine open `V ≤ U` in the standard open `D₊(b|_V)`. -/
private theorem relativeProjBasicOpen_eq_of_forall_mem_iff {U : X.Opens} (b : ⨁ n, Γ(A.X n, U))
    {O : A.relativeProj.Opens} (hO : O ≤ A.relativeProjToBase ⁻¹ᵁ U)
    (h : ∀ (V : X.AffineZariskiSite) (hV : V.toOpens ≤ U)
      (z : Proj (A.gradedSectionsGrading V.toOpens)),
      A.relativeProjCover.f V z ∈ O ↔
        z ∈ Proj.basicOpen _ (A.restrictGradedSections (homOfLE hV) b)) :
    A.relativeProjBasicOpen b = O := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨V, hV, z, rfl⟩ := A.exists_relativeProjCover_f_eq_of_mem (relativeProjBasicOpen_le _ hx)
    exact (h V hV z).mpr ((relativeProjCover_f_mem_relativeProjBasicOpen_iff b V hV z).mp hx)
  · obtain ⟨V, hV, z, rfl⟩ := A.exists_relativeProjCover_f_eq_of_mem (hO hx)
    exact (relativeProjCover_f_mem_relativeProjBasicOpen_iff b V hV z).mpr ((h V hV z).mp hx)

/-- The standard open of the zero section is empty. -/
@[simp]
theorem relativeProjBasicOpen_zero (U : X.Opens) :
    A.relativeProjBasicOpen (0 : ⨁ n, Γ(A.X n, U)) = ⊥ :=
  relativeProjBasicOpen_eq_of_forall_mem_iff _ bot_le fun V hV z ↦ by
    rw [map_zero, Proj.basicOpen_zero, TopologicalSpace.Opens.mem_bot,
      TopologicalSpace.Opens.mem_bot]

/-- The standard open of the unit section over `U` is the whole part of `Proj_X(A)` over `U`. -/
@[simp]
theorem relativeProjBasicOpen_one (U : X.Opens) :
    A.relativeProjBasicOpen (1 : ⨁ n, Γ(A.X n, U)) = A.relativeProjToBase ⁻¹ᵁ U :=
  relativeProjBasicOpen_eq_of_forall_mem_iff _ le_rfl fun V hV z ↦ by
    rw [map_one, Proj.basicOpen_one]
    exact iff_of_true (A.relativeProjToBase.preimage_mono hV
      (A.relativeProjCover_f_mem_relativeProjToBase_preimage V z))
      (TopologicalSpace.Opens.mem_top z)

/-- The standard open of a product is the intersection of the standard opens of the factors. -/
theorem relativeProjBasicOpen_mul {U : X.Opens} (b b' : ⨁ n, Γ(A.X n, U)) :
    A.relativeProjBasicOpen (b * b') = A.relativeProjBasicOpen b ⊓ A.relativeProjBasicOpen b' :=
  relativeProjBasicOpen_eq_of_forall_mem_iff _ (inf_le_left.trans (relativeProjBasicOpen_le b))
    fun V hV z ↦ by
      rw [map_mul, Proj.basicOpen_mul]
      exact and_congr (relativeProjCover_f_mem_relativeProjBasicOpen_iff b V hV z)
        (relativeProjCover_f_mem_relativeProjBasicOpen_iff b' V hV z)

/-- The standard open of a positive power of a section is the standard open of the section. -/
@[simp]
theorem relativeProjBasicOpen_pow {U : X.Opens} (b : ⨁ n, Γ(A.X n, U)) {n : ℕ} (hn : 0 < n) :
    A.relativeProjBasicOpen (b ^ n) = A.relativeProjBasicOpen b :=
  relativeProjBasicOpen_eq_of_forall_mem_iff _ (relativeProjBasicOpen_le b) fun V hV z ↦ by
    rw [map_pow, Proj.basicOpen_pow _ _ _ hn]
    exact relativeProjCover_f_mem_relativeProjBasicOpen_iff b V hV z

/-- **Standard opens commute with restriction.** For an open `U' ≤ U`, the standard open of the
restriction of `b` to `U'` is the part of `D₊(b)` over `U'`. -/
@[simp]
theorem relativeProjBasicOpen_restrictGradedSections {U U' : X.Opens} (j : U' ⟶ U)
    (b : ⨁ n, Γ(A.X n, U)) :
    A.relativeProjBasicOpen (A.restrictGradedSections j b) =
      A.relativeProjToBase ⁻¹ᵁ U' ⊓ A.relativeProjBasicOpen b :=
  relativeProjBasicOpen_eq_of_forall_mem_iff _ inf_le_left fun V hV z ↦ by
    rw [restrictGradedSections_restrictGradedSections,
      Subsingleton.elim (homOfLE hV ≫ j) (homOfLE (hV.trans (leOfHom j))),
      ← relativeProjCover_f_mem_relativeProjBasicOpen_iff b V]
    exact TopologicalSpace.Opens.mem_inf.trans (and_iff_right (A.relativeProjToBase.preimage_mono hV
      (A.relativeProjCover_f_mem_relativeProjToBase_preimage V z)))

/-- For an open `U' ≤ U`, the standard open of the restriction of a homogeneous section `a` to `U'`
is the part of `D₊(a)` over `U'`. This is the simp normal form of
`relativeProjBasicOpen_restrictGradedSections` for homogeneous sections, which `simp` first
rewrites with `restrictGradedSections_of`. -/
@[simp]
theorem relativeProjBasicOpen_of_presheaf_map {U U' : X.Opens} (j : U' ⟶ U) {n : ℕ}
    (a : Γ(A.X n, U)) :
    A.relativeProjBasicOpen (DirectSum.of (fun n ↦ Γ(A.X n, U')) n ((A.X n).presheaf.map j.op a)) =
      A.relativeProjToBase ⁻¹ᵁ U' ⊓ A.relativeProjBasicOpen (DirectSum.of _ n a) := by
  rw [← restrictGradedSections_of, relativeProjBasicOpen_restrictGradedSections]

section Away

variable (A)

/-- The ring homomorphism from the homogeneous localization `B_(b)` of `B = ⨁ n, Γ(Aₙ, U)`, for a
section `b` of `A` over an affine open `U`, to the functions on the standard open `D₊(b)` of the
relative `Proj`: the map `B_(b) ⟶ Γ(Proj B, D₊(b))` of the chart over `U`
(`AlgebraicGeometry.Proj.awayToSection`), transported along the chart. -/
def relativeProjAwayToSection (U : X.AffineZariskiSite) (b : ⨁ n, Γ(A.X n, U.toOpens)) :
    CommRingCat.of (HomogeneousLocalization.Away (A.gradedSectionsGrading U.toOpens) b) ⟶
      Γ(A.relativeProj, A.relativeProjBasicOpen b) :=
  Proj.awayToSection _ b ≫ ((A.relativeProjCover.f U).appIso _).inv ≫
    A.relativeProj.presheaf.map (eqToHom (A.relativeProjBasicOpen_eq_image U b)).op

/-- The defining equation of `relativeProjAwayToSection`. -/
theorem relativeProjAwayToSection_def (U : X.AffineZariskiSite) (b : ⨁ n, Γ(A.X n, U.toOpens)) :
    A.relativeProjAwayToSection U b =
      Proj.awayToSection _ b ≫ ((A.relativeProjCover.f U).appIso _).inv ≫
        A.relativeProj.presheaf.map (eqToHom (A.relativeProjBasicOpen_eq_image U b)).op :=
  (rfl)

/-- **Functions on a standard open of a relative `Proj`.** For a section `s` of `Aₙ` over an
affine open `U` with `n > 0`, the functions on the standard open `D₊(s)` of `Proj_X(A)` are the
homogeneous localization of `⨁ n, Γ(Aₙ, U)` away from `s`. -/
theorem bijective_relativeProjAwayToSection (U : X.AffineZariskiSite) {n : ℕ} (hn : 0 < n)
    (s : Γ(A.X n, U.toOpens)) :
    Function.Bijective
      (A.relativeProjAwayToSection U (DirectSum.of (fun k ↦ Γ(A.X k, U.toOpens)) n s)) := by
  -- the three factors are isomorphisms
  rw [relativeProjAwayToSection_def,
    ← Proj.basicOpenIsoAway_hom _ _ (A.of_mem_gradedSectionsGrading n s) hn]
  have h1 : IsIso ((A.relativeProjCover.f U).appIso
    (Proj.basicOpen _ (DirectSum.of (fun k ↦ Γ(A.X k, U.toOpens)) n s))).inv := inferInstance
  have h2 : IsIso (A.relativeProj.presheaf.map
    (eqToHom (A.relativeProjBasicOpen_eq_image U (DirectSum.of _ n s))).op) := inferInstance
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    (IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' h1 h2))

/-- The chart over `U` pulls the function `x` on the standard open `D₊(b)` of `Proj_X(A)` back to
the function `x` on the standard open `D₊(b)` of `Proj` of `⨁ n, Γ(Aₙ, U)`. -/
theorem relativeProjCover_f_app_relativeProjAwayToSection (U : X.AffineZariskiSite)
    (b : ⨁ n, Γ(A.X n, U.toOpens))
    (x : HomogeneousLocalization.Away (A.gradedSectionsGrading U.toOpens) b) :
    (A.relativeProjCover.f U).app (A.relativeProjBasicOpen b) (A.relativeProjAwayToSection U b x) =
      (Proj (A.gradedSectionsGrading U.toOpens)).presheaf.map
        (eqToHom (A.relativeProjCover_f_preimage_relativeProjBasicOpen_self U b)).op
        (Proj.awayToSection _ b x) := by
  let ι : Proj (A.gradedSectionsGrading U.toOpens) ⟶ A.relativeProj := A.relativeProjCover.f U
  have : IsOpenImmersion ι := A.isOpenImmersion_relativeProjCover_f U
  let V := Proj.basicOpen (A.gradedSectionsGrading U.toOpens) b
  have hD : A.relativeProjBasicOpen b = ι ''ᵁ V := A.relativeProjBasicOpen_eq_image U b
  have h : (ι.appIso V).inv ≫ A.relativeProj.presheaf.map (eqToHom hD).op ≫
      ι.app (A.relativeProjBasicOpen b) =
        (Proj (A.gradedSectionsGrading U.toOpens)).presheaf.map
          (eqToHom (A.relativeProjCover_f_preimage_relativeProjBasicOpen_self U b)).op := by
    rw [Scheme.Hom.naturality, Scheme.Hom.appIso_inv_app_assoc, ← Functor.map_comp]
    -- both sides restrict along an inclusion `ι⁻¹ D₊(b) ⟶ D₊(b)` of opens of the chart
    rfl
  -- apply both sides of `h` to `x / 1` on the chart
  exact congrArg (fun g ↦ CommRingCat.Hom.hom g (Proj.awayToSection _ b x)) h

end Away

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
  refine (relativeProjBasicOpen_eq_of_forall_mem_iff _ ?_ fun V hV z ↦ ?_).symm
  · rw [← relativeProjMap_preimage_relativeProjToBase_preimage φ hφ]
    exact (relativeProjMap φ hφ).preimage_mono (relativeProjBasicOpen_le b)
  · rw [Scheme.Hom.mem_preimage, hmap]
    exact (relativeProjCover_f_mem_relativeProjBasicOpen_iff b V hV _).trans (hchart V hV z)

end Map

end

end CategoryTheory.CommMon
