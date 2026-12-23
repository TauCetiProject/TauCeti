/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.AlgebraicGeometry.Descent.Contraction.Section
import TauCeti.AlgebraicGeometry.EqualizerCarrier
import TauCeti.AlgebraicGeometry.Fibers.Specialization
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Fibrewise rigidity along a section

For a pointed morphism from a universally closed and open family with
geometrically reduced and geometrically connected fibres to a separated family, the locus of
agreement with the constant map on the residue fibre is open and closed. Over a reduced source,
agreement on one fibre in each connected component then implies equality of morphisms. The same
holds for a source that need not be reduced when `𝒪_S ≅ π_*𝒪_X`: the map of points is then
constant on the fibres, so the morphism is pulled back from the base.

The argument uses an affine neighbourhood of the value of the section and the fact that
global functions on each fibre come from its residue field.

## References

* A. Mihatsch, [Elliptic Curves and Their Moduli Spaces](https://amihatsch.github.io/ref/EC.pdf),
  Corollary 7.26.
* B. Bhatt, [Abelian varieties](https://websites.umich.edu/~bhattb/teaching/mat731f17/lectures.pdf),
  Corollary 1.3.7 for the affine neighbourhood argument.
* J. S. Milne, [Abelian Varieties](https://www.jmilne.org/math/xnotes/AVs.pdf), Proposition 20.1.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.Over

universe u

variable {S : Scheme.{u}} {X Y : Over S}

/-- A point of a residue fibre on which a morphism agrees with the target section is sent to the
value of the section. -/
private theorem apply_eq_of_fiber_eq_section (f : X ⟶ Y) (e : 𝟙_ (Over S) ⟶ Y) {s : S}
    (hs : X.hom.fiberι s ≫ f.left = X.hom.fiberι s ≫ X.hom ≫ e.left) {x : X.left}
    (hx : X.hom x = s) : f.left x = e.left s := by
  obtain ⟨y, rfl⟩ : x ∈ Set.range (X.hom.fiberι s) := by
    rw [X.hom.range_fiberι]
    exact hx
  simpa only [Scheme.Hom.comp_apply, hx] using congrArg (fun g : X.hom.fiber s ⟶ Y.left ↦ g y) hs

variable [UniversallyClosed X.hom] [GeometricallyReduced X.hom] [GeometricallyConnected X.hom]

private theorem fiber_comp_eq_comp_section_of_range_subset
    (f : X ⟶ Y) (a : 𝟙_ (Over S) ⟶ X) (e : 𝟙_ (Over S) ⟶ Y) (ha : a ≫ f = e)
    (s : S) {V : Y.left.Opens} (hV : IsAffineOpen V)
    (h : Set.range (X.hom.fiberι s ≫ f.left) ⊆ V) :
    X.hom.fiberι s ≫ f.left = X.hom.fiberι s ≫ X.hom ≫ e.left := by
  let p := X.hom.fiberToSpecResidueField s
  have ha' : a.left ≫ X.hom = 𝟙 S := by simp
  let j := X.hom.fiberPointOfSection ha' s
  have hje : j ≫ X.hom.fiberι s ≫ f.left = S.fromSpecResidueField s ≫ e.left := by
    rw [Scheme.Hom.fiberPointOfSection_fiberι_assoc, ← Over.comp_left, ha]
  let g := IsOpenImmersion.lift V.ι (X.hom.fiberι s ≫ f.left) (by rwa [Scheme.Opens.range_ι])
  have hg : g ≫ V.ι = X.hom.fiberι s ≫ f.left := IsOpenImmersion.lift_fac _ _ _
  let ov : (X.hom.fiber s).Over (Spec (.of (S.residueField s))) := ⟨p⟩
  have hp : UniversallyClosed p :=
    inferInstanceAs (UniversallyClosed (pullback.snd X.hom (S.fromSpecResidueField s)))
  have hred : GeometricallyReduced p := inferInstanceAs
    (GeometricallyReduced (X.hom.fiberToSpecResidueField s))
  have hconn : GeometricallyConnected p := inferInstanceAs
    (GeometricallyConnected (X.hom.fiberToSpecResidueField s))
  have : IsIso p.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr
    (@Scheme.appTop_bijective_of_geometricallyReduced_of_geometricallyConnected
      (X.hom.fiber s) (S.residueField s) _ ov hp hred hconn)
  have hΓ : p.appTop ≫ j.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, X.hom.fiberPointOfSection_fiberToSpecResidueField,
      Scheme.Hom.id_appTop]
  have hΓ' : j.appTop ≫ p.appTop = 𝟙 _ := by
    rw [← cancel_epi p.appTop, ← Category.assoc, hΓ, Category.id_comp, Category.comp_id]
  have : IsAffine V.toScheme := hV
  have hg' : g = p ≫ j ≫ g := by
    apply ext_of_isAffine
    simp only [Scheme.Hom.comp_appTop, Category.assoc, hΓ', Category.comp_id]
  calc
    X.hom.fiberι s ≫ f.left = g ≫ V.ι := hg.symm
    _ = (p ≫ j ≫ g) ≫ V.ι := congrArg (· ≫ V.ι) hg'
    _ = p ≫ S.fromSpecResidueField s ≫ e.left := by simp only [Category.assoc, hg, hje]
    _ = X.hom.fiberι s ≫ X.hom ≫ e.left := by
      rw [← Category.assoc, ← X.hom.fiber_fac s, Category.assoc]

/-- For a pointed map from a universally closed and open family with geometrically reduced and
geometrically connected fibres to a separated family, the locus where the map on the residue fibre
factors through the target section is clopen. -/
theorem isClopen_setOf_fiber_eq_section
    [IsSeparated Y.hom]
    (hopen : IsOpenMap X.hom) (f : X ⟶ Y) (a : 𝟙_ (Over S) ⟶ X) (e : 𝟙_ (Over S) ⟶ Y)
    (ha : a ≫ f = e) :
    IsClopen {s : S | X.hom.fiberι s ≫ f.left = X.hom.fiberι s ≫ X.hom ≫ e.left} := by
  let Z : Set S := {s | X.hom.fiberι s ≫ f.left = X.hom.fiberι s ≫ X.hom ≫ e.left}
  have hpoint (s : S) (hs : s ∈ Z) (x : X.left) (hx : X.hom x = s) :
      f.left x = e.left s :=
    apply_eq_of_fiber_eq_section f e hs hx
  have hchart (s : S) {V : Y.left.Opens} (hV : IsAffineOpen V)
      (h : ∀ x : X.left, X.hom x = s → f.left x ∈ V) : s ∈ Z := by
    apply fiber_comp_eq_comp_section_of_range_subset f a e ha s hV
    rintro _ ⟨y, rfl⟩
    apply h
    rw [← Set.mem_singleton_iff, ← Set.mem_preimage, ← X.hom.range_fiberι]
    exact ⟨y, rfl⟩
  have hZ : Z = Set.kernImage X.hom {x : X.left | f.left x = e.left (X.hom x)} := by
    ext s
    refine ⟨fun hs x hx ↦ (hpoint s hs x hx).trans (congrArg e.left hx.symm), fun h ↦ ?_⟩
    obtain ⟨_, ⟨V, hV, rfl⟩, heV, -⟩ := Y.left.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (e.left s)) isOpen_univ
    apply hchart s hV
    intro x hx
    have he : f.left x = e.left (X.hom x) := h hx
    exact (he.trans (congrArg e.left hx)).symm ▸ heV
  constructor
  · -- The scheme-theoretic equalizer detects equality of point values with a section.
    let c := toUnit X ≫ e
    have hrange := TauCeti.AlgebraicGeometry.range_equalizer_ι_left_of_left_eq_hom_comp
      f c e (by simp [c])
    have hclosed : IsClosed {x : X.left | f.left x = e.left (X.hom x)} := by
      rw [← hrange]
      exact (equalizer.ι f c).left.isClosedEmbedding.isClosed_range
    have hclosedZ : IsClosed Z := hZ.symm ▸ (isOpenMap_iff_kernImage.mp hopen hclosed)
    exact hclosedZ
  · -- Closedness of the structure map keeps nearby fibres in the same affine chart.
    refine isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_
    obtain ⟨_, ⟨V, hV, rfl⟩, heV, -⟩ := Y.left.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (e.left s)) isOpen_univ
    refine ⟨Set.kernImage X.hom (f.left ⁻¹' (V : Set Y.left)),
      fun t ht ↦ hchart t hV fun x hx ↦ ht hx,
      isClosedMap_iff_kernImage.mp X.hom.isClosedMap (V.isOpen.preimage f.left.continuous), ?_⟩
    intro x hx
    rw [Set.mem_preimage, hpoint s hs x hx]
    exact heV

/-- A pointed morphism that is constant on one residue fibre in each connected component of the
base is constant on every residue fibre. -/
private theorem fiber_eq_section_of_fiber_eq_on_connectedComponents [IsSeparated Y.hom]
    (hopen : IsOpenMap X.hom) (f : X ⟶ Y) (a : 𝟙_ (Over S) ⟶ X) (e : 𝟙_ (Over S) ⟶ Y)
    (ha : a ≫ f = e)
    (h : ∀ s : S, ∃ t ∈ connectedComponent s,
      X.hom.fiberι t ≫ f.left = X.hom.fiberι t ≫ X.hom ≫ e.left) (s : S) :
    X.hom.fiberι s ≫ f.left = X.hom.fiberι s ≫ X.hom ≫ e.left := by
  obtain ⟨t, ht, hteq⟩ := h s
  exact (isClopen_setOf_fiber_eq_section hopen f a e ha).connectedComponent_subset hteq
    (connectedComponent_eq ht ▸ mem_connectedComponent)

/-- If the source is reduced and a pointed morphism is constant on one residue fibre in each
connected component of the base, it is the composite through the target section. -/
theorem eq_comp_section_of_fiber_eq_on_connectedComponents
    [IsReduced X.left] [IsSeparated Y.hom]
    (hopen : IsOpenMap X.hom) (f : X ⟶ Y) (a : 𝟙_ (Over S) ⟶ X) (e : 𝟙_ (Over S) ⟶ Y)
    (ha : a ≫ f = e)
    (h : ∀ s : S, ∃ t ∈ connectedComponent s,
      X.hom.fiberι t ≫ f.left = X.hom.fiberι t ≫ X.hom ≫ e.left) :
    f = toUnit X ≫ e := by
  have hall := fiber_eq_section_of_fiber_eq_on_connectedComponents hopen f a e ha h
  ext1
  apply _root_.AlgebraicGeometry.ext_of_dense_iUnion_range_of_isSeparated Y.hom
    ((Over.w f).trans (Over.w (toUnit X ≫ e)).symm) X.hom.fiberι
  · refine dense_univ.mono fun x _ ↦ Set.mem_iUnion.mpr ?_
    exact ⟨X.hom x, X.hom.asFiber x, X.hom.fiberι_asFiber x⟩
  · simpa using hall

/-- If the structure map induces isomorphisms `Γ(S, V) ≅ Γ(X, π⁻¹ V)` over affine opens and a
pointed morphism is constant on one residue fibre in each connected component of the base, it is
the composite through the target section. Unlike
`eq_comp_section_of_fiber_eq_on_connectedComponents`, the source need not be reduced. -/
theorem eq_comp_section_of_fiber_eq_on_connectedComponents_of_isIso_app
    [IsSeparated Y.hom] (hX : ∀ V : S.affineOpens, IsIso (X.hom.app V))
    (hopen : IsOpenMap X.hom) (f : X ⟶ Y) (a : 𝟙_ (Over S) ⟶ X) (e : 𝟙_ (Over S) ⟶ Y)
    (ha : a ≫ f = e)
    (h : ∀ s : S, ∃ t ∈ connectedComponent s,
      X.hom.fiberι t ≫ f.left = X.hom.fiberι t ≫ X.hom ≫ e.left) :
    f = toUnit X ≫ e := by
  have hall := fiber_eq_section_of_fiber_eq_on_connectedComponents hopen f a e ha h
  have hpoint (x : X.left) : f.left x = e.left (X.hom x) :=
    apply_eq_of_fiber_eq_section f e (hall (X.hom x)) rfl
  rw [TauCeti.AlgebraicGeometry.Over.eq_toUnit_comp_of_factorsThrough hX a f fun x y hxy ↦ by
    rw [hpoint, hpoint, hxy], ha]

end CategoryTheory.Over
