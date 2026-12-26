/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Connected
public import TauCeti.Algebra.Category.Ring.DirectedUnion
public import TauCeti.AlgebraicGeometry.Limits.OpenCover
public import TauCeti.AlgebraicGeometry.RelativeSpec.SubalgebraPresheaf

/-!
# Relative spectra of directed unions of subalgebras

Let `A` be a quasi-coherent commutative `𝒪ₓ`-algebra on a scheme `X`, and let `S` be a monotone
family, indexed by a directed preorder `ι`, of presheaves of subalgebras of the sections of `A`
which are coequifibered over the structure presheaf. Their relative spectra form a diagram
`ιᵒᵖ ⥤ Scheme` of schemes affine over `X`, whose transition maps are affine, and the morphisms
`A.relativeSpec ⟶ (S i).relativeSpec` form a cone over it.

If over every affine open `U` of `X` the subalgebras `(S i).sections U` exhaust `Γ(A.X, U)`, this
cone is a limit cone: `Spec_X(A)` is the cofiltered limit, with affine transition maps, of the
`Spec_X(S i)`. Over an affine open `U`, the cone is `Spec` of the colimit cocone of the directed
union `Γ(A.X, U) = ⋃ (S i).sections U`, and being a limit is local on `X`
(`AlgebraicGeometry.Scheme.OpenCover.isLimitOfIsPullback`).

With `S` the finite-type quasi-coherent subalgebras of `A`, this writes a scheme affine over a
quasi-compact quasi-separated scheme `X` as a cofiltered limit of schemes of finite type over
`X`, which is how absolute Noetherian approximation passes from a scheme admitting an affine
morphism to a scheme of finite type over `ℤ` to the scheme itself (Stacks, proof of
Proposition 32.5.4 (01ZA)).

## Main declarations

* `CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecDiagram`: the diagram of the relative
  spectra of a monotone family of presheaves of subalgebras, with the structure morphisms
  `relativeSpecDiagramToBase` to `X`.
* `CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecCone`: the cone of the morphisms
  `A.relativeSpec ⟶ (S i).relativeSpec`.
* `CategoryTheory.CommMon.SubalgebraPresheaf.isLimitRelativeSpecCone`: for a directed family
  exhausting the sections of `A` over every affine open, this cone is a limit cone.
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace CategoryTheory.CommMon.SubalgebraPresheaf

variable {X : Scheme.{u}} {A : CommMon X.Modules} {ι : Type u} [Preorder ι]
  (S : ι →o A.SubalgebraPresheaf)

/-- The subalgebras of a monotone family of presheaves of subalgebras over a fixed open `U`. -/
private def sectionsOrderHom (U : X.Opens) : ι →o Subalgebra Γ(X, U) Γ(A.X, U) where
  toFun i := (S i).sections U
  monotone' _ _ h := S.monotone h U

/-- (Implementation) The charts `Spec ((S i).sections U)` over an affine open `U`. -/
private noncomputable abbrev chartDiagram (U : X.AffineZariskiSite) : ιᵒᵖ ⥤ Scheme.{u} :=
  (TauCeti.CommRingCat.subalgebraDiagram (sectionsOrderHom S U.val)).op ⋙ Scheme.Spec

/-- (Implementation) `Spec Γ(A.X, U)` as a cone over the charts over `U`. -/
private noncomputable abbrev chartCone (U : X.AffineZariskiSite) : Cone (chartDiagram S U) :=
  Scheme.Spec.mapCone (TauCeti.CommRingCat.subalgebraCocone (sectionsOrderHom S U.val)).op

/-- (Implementation) If the subalgebras over `U` exhaust `Γ(A.X, U)`, then `Spec Γ(A.X, U)` is the
limit of the charts over `U`. -/
private noncomputable def isLimitChartCone [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (U : X.AffineZariskiSite) (hU : ⨆ i, (S i).sections U.val = ⊤) :
    IsLimit (chartCone S U) :=
  isLimitOfPreserves Scheme.Spec
    (TauCeti.CommRingCat.isColimitSubalgebraCocone (sectionsOrderHom S U.val) hU).op

variable [∀ i, (S i).IsCoequifibered]

/-- The relative spectra of a monotone family of presheaves of subalgebras, as a diagram indexed
by `ιᵒᵖ`: for `i ≤ j`, the transition map `(S j).relativeSpec ⟶ (S i).relativeSpec` is
`relativeSpecMapOfLE` of the inclusion `S i ≤ S j`. -/
@[expose]
noncomputable def relativeSpecDiagram : ιᵒᵖ ⥤ Scheme.{u} where
  obj i := (S i.unop).relativeSpec
  map f := relativeSpecMapOfLE (S.monotone f.unop.le)
  map_id _ := relativeSpecMapOfLE_refl
  map_comp _ _ := (relativeSpecMapOfLE_comp _ _).symm

/-- The member of `relativeSpecDiagram S` at `i` is the relative spectrum of `S i`. -/
@[simp]
lemma relativeSpecDiagram_obj (i : ιᵒᵖ) :
    (relativeSpecDiagram S).obj i = (S i.unop).relativeSpec :=
  (rfl)

/-- The transition maps of `relativeSpecDiagram S` are induced by the inclusions. -/
@[simp]
lemma relativeSpecDiagram_map {i j : ιᵒᵖ} (f : i ⟶ j) :
    (relativeSpecDiagram S).map f = relativeSpecMapOfLE (S.monotone f.unop.le) :=
  (rfl)

/-- The transition maps of `relativeSpecDiagram S` are affine. -/
instance isAffineHom_relativeSpecDiagram_map {i j : ιᵒᵖ} (f : i ⟶ j) :
    IsAffineHom ((relativeSpecDiagram S).map f) :=
  isAffineHom_relativeSpecMapOfLE _

/-- The structure morphisms of the relative spectra in `relativeSpecDiagram S` to `X`. -/
noncomputable def relativeSpecDiagramToBase :
    relativeSpecDiagram S ⟶ (Functor.const ιᵒᵖ).obj X where
  app i := (S i.unop).relativeSpecToBase
  naturality _ _ _ :=
    (relativeSpecMapOfLE_relativeSpecToBase _).trans (Category.comp_id _).symm

/-- The components of `relativeSpecDiagramToBase S` are the structure morphisms. -/
@[simp]
lemma relativeSpecDiagramToBase_app (i : ιᵒᵖ) :
    (relativeSpecDiagramToBase S).app i = (S i.unop).relativeSpecToBase :=
  (rfl)

/-- (Implementation) The inclusions of the charts over `U` into the relative spectra. -/
private noncomputable def chartι (U : X.AffineZariskiSite) :
    chartDiagram S U ⟶ relativeSpecDiagram S where
  app i := (S i.unop).relativeSpecCover.f U
  naturality i j f := by
    -- Rebind the charts at their explicit sources, the spectra of the sections, which are the
    -- objects of the covers only after unfolding `relativeSpecCover` (`relativeSpecCover_X`).
    let ιi : Spec (CommRingCat.of ((S i.unop).sections U.val)) ⟶ (S i.unop).relativeSpec :=
      (S i.unop).relativeSpecCover.f U
    let ιj : Spec (CommRingCat.of ((S j.unop).sections U.val)) ⟶ (S j.unop).relativeSpec :=
      (S j.unop).relativeSpecCover.f U
    have h : ιi ≫ relativeSpecMapOfLE (S.monotone f.unop.le) =
        Spec.map ((sectionsPresheafInclusion (S.monotone f.unop.le)).app (op U.val)) ≫ ιj :=
      relativeSpecCover_f_relativeSpecMapOfLE _ U
    rw [sectionsPresheafInclusion_app] at h
    exact h.symm

/-- (Implementation) The structure maps of the charts over `U` to `U`. -/
private noncomputable def chartToBase (U : X.AffineZariskiSite) :
    chartDiagram S U ⟶ (Functor.const ιᵒᵖ).obj U.val.toScheme where
  app i := Spec.map ((S i.unop).toSectionsPresheaf.app (op U.val)) ≫ U.property.isoSpec.inv
  naturality i j f := by
    have h := NatTrans.congr_app
      (toSectionsPresheaf_comp_sectionsPresheafInclusion (S.monotone f.unop.le)) (op U.val)
    rw [NatTrans.comp_app, sectionsPresheafInclusion_app] at h
    -- `(chartDiagram S U).map f` is `Spec.map` of the inclusion of the subalgebras, so the
    -- naturality square is `Spec.map` of `h`; it is combined by `Spec.map_comp_assoc` in term
    -- mode, as the middle object `(chartDiagram S U).obj j` is `Spec ((S j.unop).sections U.val)`
    -- only after unfolding, which `rw` does not do.
    exact (Spec.map_comp_assoc _ _ _).symm.trans <|
      (congrArg (Spec.map · ≫ _) h).trans (Category.comp_id _).symm

variable [A.X.IsQuasicoherent]

/-- The cone over `relativeSpecDiagram S` with point `A.relativeSpec`, whose legs are the
morphisms `(S i).relativeSpecπ` induced by the inclusions of the subalgebras. -/
@[expose]
noncomputable def relativeSpecCone : Cone (relativeSpecDiagram S) where
  pt := A.relativeSpec
  π.app i := (S i.unop).relativeSpecπ
  π.naturality _ _ _ :=
    (Category.id_comp _).trans (relativeSpecπ_relativeSpecMapOfLE _).symm

/-- The point of `relativeSpecCone S` is the relative spectrum of `A`. -/
@[simp]
lemma relativeSpecCone_pt : (relativeSpecCone S).pt = A.relativeSpec :=
  (rfl)

/-- The legs of `relativeSpecCone S` are the morphisms `(S i).relativeSpecπ`. -/
@[simp]
lemma relativeSpecCone_π_app (i : ιᵒᵖ) :
    (relativeSpecCone S).π.app i = (S i.unop).relativeSpecπ :=
  (rfl)

/-- (Implementation) Over an affine open `U`, the chart of `A.relativeSpec` is the base change
of that of each `(S i).relativeSpec`. -/
private lemma isPullback_chart (U : X.AffineZariskiSite) (i : ιᵒᵖ) :
    IsPullback ((chartCone S U).π.app i) (A.relativeSpecCover.f U) ((chartι S U).app i)
      ((relativeSpecCone S).π.app i) := by
  have h := (S i.unop).isPullback_relativeSpecπ U
  rw [sectionsPresheafι_app] at h
  exact h

/-- **The relative spectrum of a directed union is a cofiltered limit.** Let `S` be a monotone
family, over a directed nonempty preorder `ι`, of coequifibered presheaves of subalgebras of the
sections of a quasi-coherent algebra `A` on `X`, exhausting `Γ(A.X, U)` over every affine open
`U` of `X`. Then `A.relativeSpec` is the limit of the relative spectra `(S i).relativeSpec`, whose
transition maps are affine (`isAffineHom_relativeSpecDiagram_map`). -/
noncomputable def isLimitRelativeSpecCone [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (hS : ∀ U : X.Opens, IsAffineOpen U → ⨆ i, (S i).sections U = ⊤) :
    IsLimit (relativeSpecCone S) :=
  haveI := IsCofiltered.isConnected ιᵒᵖ
  (Scheme.AffineZariskiSite.directedCover X).isLimitOfIsPullback (relativeSpecDiagramToBase S)
    (chartι S) (chartToBase S) (fun U i ↦ (S i.unop).isPullback_relativeSpecCover U)
    (e := chartCone S)
    (fun U ↦ { hom := A.relativeSpecCover.f U, w i := (isPullback_chart S U i).w.symm })
    (fun U ↦ ⟨op (Classical.arbitrary ι), isPullback_chart S U _⟩)
    (fun U ↦ isLimitChartCone S U (hS U.val U.property))

end CategoryTheory.CommMon.SubalgebraPresheaf
