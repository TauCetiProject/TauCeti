/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.RingTheory.Smooth.KrullDimension
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Limits.EpiMono
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.PureDimensional

/-!
# The relative dimension of smooth morphisms

A morphism `f : X ⟶ Spec k` to the spectrum of a field is smooth of relative dimension `n` exactly
when it is smooth and the local ring of `X` at every closed point has Krull dimension `n`. In
particular a smooth irreducible `k`-scheme of dimension `n` is smooth of relative dimension `n`,
and a smooth curve, an integral smooth `k`-scheme whose function field is an algebraic function
field of one variable over `k`, is smooth of relative dimension one. This turns the dimension
hypothesis on a smooth curve into the relative-dimension hypothesis under which its sheaf of
relative differentials `Ω_{X/k}` is invertible
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.relativeDifferentials`). Over an arbitrary base,
a morphism smooth of relative dimension `n` has fibres of dimension at most `n`; the bound
also includes empty fibres.

Around every point a smooth morphism has affine charts whose rings are standard smooth over `k`
of some relative dimension. By `TauCeti.height_eq_of_isStandardSmoothOfRelativeDimension` that
relative dimension is the height of every maximal ideal of the chart, which is the dimension of
the local ring of `X` at every closed point of `X` lying in the chart. Charts are nonempty open
subsets of a Jacobson scheme, so they contain closed points.

## Main declarations

* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq`:
  `f : X ⟶ Spec k` is smooth of relative dimension `n` if and only if it is smooth and the local
  rings at closed points have dimension `n`;
* `TauCeti.AlgebraicGeometry.coheight_eq_of_isClosed_of_smoothOfRelativeDimension`: a closed
  point of a `k`-scheme smooth of relative dimension `n` has codimension `n`;
* `isDiscreteValuationRing_stalk_of_isClosed_of_smoothOfRelativeDimension`: so the local ring at
  a closed point of a `k`-scheme smooth of relative dimension one is a discrete valuation ring;
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq`: a smooth
  irreducible `k`-scheme of dimension `n` is smooth of relative dimension `n`;
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension`: conversely,
  a nonempty scheme smooth of relative dimension `n` over `k` has dimension `n`;
* `AlgebraicGeometry.Scheme.Hom.exists_affine_isStandardSmoothOfRelativeDimension_lt_of_smooth`:
  a smooth scheme of dimension below `m` has standard smooth affine charts of relative dimension
  below `m` around every point;
* `AlgebraicGeometry.Scheme.Hom.smoothOfRelativeDimension_sub_of_comp_toField`: a smooth map
  between schemes smooth of relative dimensions `m` and `n` over a field is smooth of relative
  dimension `m - n`, and `n ≤ m` if the source is nonempty
  (`AlgebraicGeometry.Scheme.Hom.relativeDimension_le_of_smooth_comp_toField`);
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_toNat_trdeg_functionField`:
  a smooth integral scheme has relative dimension given by its function field;
* `AlgebraicGeometry.Scheme.Hom.existsUnique_smoothOfRelativeDimension`: a smooth morphism
  with connected source has a unique relative dimension;
* `AlgebraicGeometry.Scheme.Hom.smoothOfRelativeDimension_of_smooth_comp_toField`:
  the relative dimension of a smooth map between smooth irreducible schemes over a field
  is the difference of their dimensions;
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_one_of_isFunctionField`: a smooth curve is
  smooth of relative dimension one;
* `TauCeti.AlgebraicGeometry.relativeDimensionLE_of_smoothOfRelativeDimension`: over any base,
  a morphism smooth of relative dimension `n` has fibres of dimension at most `n`;
* `Scheme.Hom.relativeDimension_eq_of_comp_locallyQuasiFinite_flat_surjective`: comparison of
  prescribed smooth relative dimensions along a flat surjective locally quasi-finite map.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter III, Section 10.
* [HodgeConjecture, SingularLocusDimension.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Smooth/SingularLocusDimension.lean),
  for the bounded affine-chart argument
* [HodgeConjecture, `Equidimensional.lean`](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Smooth/Equidimensional.lean)
  proves the complex-field existence and dimension identification. Its chart comparison argument
  is adapted in `existsUnique_smoothOfRelativeDimension`. The function-field formula uses
  `topologicalKrullDim_eq_toNat_trdeg_functionField`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Order RingHom

namespace TauCeti.AlgebraicGeometry

universe u

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- If the ring of an affine open `W` is standard smooth of relative dimension `m` over the ring
of global sections of `Spec k`, then the local ring of `X` at every closed point of `X` in `W` has
dimension `m`. -/
private lemma ringKrullDim_stalk_eq_of_isStandardSmoothOfRelativeDimension {W : X.Opens}
    (hW : IsAffineOpen W) {m : ℕ}
    (h : (f.appLE ⊤ W le_top).hom.IsStandardSmoothOfRelativeDimension m)
    {x : X} (hxW : x ∈ W) (hx : IsClosed {x}) :
    ringKrullDim (X.presheaf.stalk x) = m := by
  -- View `Γ(X, W)` as a standard smooth `k`-algebra through `k ≅ Γ(Spec k, ⊤)`.
  let φ := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ W le_top
  have hφ : φ.hom.IsStandardSmoothOfRelativeDimension m := by
    rw [CommRingCat.hom_comp]
    exact (isStandardSmoothOfRelativeDimension_respectsIso (n := m)).right _
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv h
  let := φ.hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension m k Γ(X, W) := hφ.toAlgebra
  have : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
  -- `x` is the image of a closed point `y` of the chart `Spec Γ(X, W)`, a maximal ideal.
  obtain ⟨y, rfl⟩ : x ∈ Set.range hW.fromSpec := by rwa [hW.range_fromSpec]
  have hy : IsClosed ({y} : Set (Spec Γ(X, W))) :=
    preimage_closedPoints_subset hW.fromSpec.isOpenEmbedding.injective
      hW.fromSpec.continuous (Set.mem_preimage.mpr hx)
  have : y.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mp hy
  rw [ringKrullDim_stalk_eq_coheight, coheight_eq_of_isOpenImmersion, ← idealHeight_eq_coheight]
  exact_mod_cast height_eq_of_isStandardSmoothOfRelativeDimension k m y.asIdeal

/-- A morphism `f : X ⟶ Spec k` is smooth of relative dimension `n` if and only if it is smooth
and the local ring of `X` at every closed point has Krull dimension `n`. -/
theorem smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq (n : ℕ) :
    SmoothOfRelativeDimension n f ↔
      Smooth f ∧ ∀ x : X, IsClosed {x} → ringKrullDim (X.presheaf.stalk x) = n := by
  refine ⟨fun _ ↦ ⟨SmoothOfRelativeDimension.smooth n f, fun x hx ↦ ?_⟩, fun ⟨_, hdim⟩ ↦ ⟨?_⟩⟩
  · obtain ⟨W, hxW, h⟩ :=
      SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension_appLE_top f n x
    exact ringKrullDim_stalk_eq_of_isStandardSmoothOfRelativeDimension f W.property h hxW hx
  · intro x
    obtain ⟨U, hU, V, hV, hxV, e, hst⟩ := (Smooth.iff_forall_exists_isStandardSmooth f).mp ‹_› x
    -- The only nonempty open of `Spec k` is `⊤`.
    obtain rfl : U = ⊤ := eq_top_iff.mpr fun z _ ↦ Subsingleton.elim (f x) z ▸ e hxV
    -- The chart is standard smooth of some relative dimension `m`.
    let := (f.appLE ⊤ V e).hom.toAlgebra
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hst
    have hm : (f.appLE ⊤ V e).hom.IsStandardSmoothOfRelativeDimension P.dimension :=
      ⟨_, _, _, ‹_›, P, rfl⟩
    -- Comparing with a closed point of `X` in the chart shows `m = n`.
    have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
    obtain ⟨y, hyV, hy⟩ := nonempty_inter_closedPoints ⟨x, hxV⟩ V.isOpen.isLocallyClosed
    have hmn : P.dimension = n := by
      exact_mod_cast (ringKrullDim_stalk_eq_of_isStandardSmoothOfRelativeDimension f hV hm hyV
        hy).symm.trans (hdim y hy)
    exact ⟨⊤, hU, V, hV, hxV, e, hmn ▸ hm⟩

/-- A closed point of a scheme smooth of relative dimension `n` over a field has codimension `n`.
For instance, a rational point of a smooth curve is a point of codimension one. -/
theorem coheight_eq_of_isClosed_of_smoothOfRelativeDimension {n : ℕ}
    [SmoothOfRelativeDimension n f] {x : X} (hx : IsClosed {x}) : coheight x = n := by
  exact_mod_cast (ringKrullDim_stalk_eq_coheight x).symm.trans
    (((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f n).mp inferInstance).2 x hx)

/-- **The local ring at a closed point of a smooth curve is a discrete valuation ring.** On a
scheme smooth of relative dimension one over a field, a closed point has codimension one, and the
local ring of a smooth scheme at a point of codimension one is a discrete valuation ring
(`TauCeti.AlgebraicGeometry.isDiscreteValuationRing_stalk_of_smooth`). This applies to the image
of a point of `X` with values in a finite extension of `k`, such as a section of `f`
(`AlgebraicGeometry.Scheme.Hom.isClosed_singleton_apply_closedPoint`). -/
theorem isDiscreteValuationRing_stalk_of_isClosed_of_smoothOfRelativeDimension
    [SmoothOfRelativeDimension 1 f] {x : X} (hx : IsClosed {x}) :
    haveI := SmoothOfRelativeDimension.smooth 1 f
    haveI := isRegularLocalRing_stalk_of_smooth f x
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have hf : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : Smooth (X ↘ Spec (.of k)) := hf
  have hx₁ : coheight x = 1 := by
    exact_mod_cast coheight_eq_of_isClosed_of_smoothOfRelativeDimension f hx
  exact isDiscreteValuationRing_stalk_of_smooth k ⟨x, hx₁⟩

/-- A smooth irreducible scheme of dimension `n` over a field is smooth of relative
dimension `n`. -/
theorem smoothOfRelativeDimension_of_topologicalKrullDim_eq [Smooth f] [IrreducibleSpace X]
    {n : ℕ} (h : topologicalKrullDim X = n) : SmoothOfRelativeDimension n f :=
  (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f n).mpr
    ⟨‹_›, fun _ hx ↦ (ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed f hx).trans h⟩

/-- A nonempty scheme smooth of relative dimension `n` over a field has dimension `n`. -/
theorem topologicalKrullDim_eq_of_smoothOfRelativeDimension [Nonempty X]
    {n : ℕ} [SmoothOfRelativeDimension n f] : topologicalKrullDim X = n := by
  have := SmoothOfRelativeDimension.smooth n f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hdim := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f n).mp inferInstance).2
  refine le_antisymm ?_ ?_
  · rw [topologicalKrullDim_eq_iSup_coheight]
    refine iSup_le fun x ↦ ?_
    -- Every point specializes to a closed point, whose local ring has dimension `n`.
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
      (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
    have hxy : y ≤ x := specializes_iff_mem_closure.mpr hy
    calc
      (coheight x : WithBot ℕ∞) ≤ coheight y := by exact_mod_cast coheight_anti hxy
      _ = n := (ringKrullDim_stalk_eq_coheight y).symm.trans (hdim y hyc)
  · obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints
      (Set.univ_nonempty : (Set.univ : Set X).Nonempty) isOpen_univ.isLocallyClosed
    rw [← hdim x hx, ringKrullDim_stalk_eq_coheight]
    exact coheight_le_topologicalKrullDim x

/-- On a smooth scheme over a field of dimension less than `m`, every point has an affine
neighborhood whose structure map is standard smooth of some relative dimension `n < m`. -/
theorem
  _root_.AlgebraicGeometry.Scheme.Hom.exists_affine_isStandardSmoothOfRelativeDimension_lt_of_smooth
    [Smooth f] {m : ℕ}
    (hdim : topologicalKrullDim X < m) (x : X) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V), x ∈ V ∧ ∃ n : ℕ, n < m ∧
      (f.appLE ⊤ V le_top).hom.IsStandardSmoothOfRelativeDimension n := by
  obtain ⟨n, U, hU, V, hV, hxV, e, hn⟩ :=
    f.exists_isStandardSmoothOfRelativeDimension_of_smooth x
  have hU' : U = ⊤ := le_antisymm le_top fun y _ ↦ by
    rw [show y = f x from Subsingleton.elim _ _]
    exact e hxV
  subst U
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨y, hyV, hy⟩ := nonempty_inter_closedPoints ⟨x, hxV⟩ V.isOpen.isLocallyClosed
  have hlt := (coheight_le_topologicalKrullDim y).trans_lt hdim
  rw [← ringKrullDim_stalk_eq_coheight,
    ringKrullDim_stalk_eq_of_isStandardSmoothOfRelativeDimension f hV hn hyV hy] at hlt
  exact ⟨V, hV, hxV, n, by exact_mod_cast hlt, hn⟩

/-- A smooth integral scheme over a field is smooth of relative dimension the
transcendence degree of its function field. -/
theorem smoothOfRelativeDimension_toNat_trdeg_functionField [X.Over (Spec (.of k))]
    [IsIntegral X] [Smooth (X ↘ Spec (.of k))] :
    SmoothOfRelativeDimension (Algebra.trdeg k X.functionField).toNat
      (X ↘ Spec (.of k)) :=
  smoothOfRelativeDimension_of_topologicalKrullDim_eq _ <|
    topologicalKrullDim_eq_toNat_trdeg_functionField k

/-- A smooth curve over a field, an integral smooth scheme whose function field is an algebraic
function field of one variable, is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_one_of_isFunctionField [X.Over (Spec (.of k))] [IsIntegral X]
    [Smooth (X ↘ Spec (.of k))] (hF : IsFunctionField k X.functionField) :
    SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) :=
  smoothOfRelativeDimension_of_topologicalKrullDim_eq _ <| by
    exact_mod_cast (isFunctionField_functionField_iff k).mp hF

end Field

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

/-- A smooth morphism with connected source has a unique relative dimension. -/
theorem existsUnique_smoothOfRelativeDimension {X S : Scheme.{u}} (f : X ⟶ S)
    [Smooth f] [ConnectedSpace X] :
    ∃! n : ℕ, SmoothOfRelativeDimension n f := by
  classical
  choose U n hx hn using f.exists_smoothOfRelativeDimension_ι_comp_of_smooth
  have hloc : IsLocallyConstant n := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    refine ⟨U x, (U x).isOpen, hx x, ?_⟩
    intro y hy
    have := hn y
    have := hn x
    exact f.relativeDimension_eq_of_mem (U := U y) (V := U x) (hx y) hy
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hglobal : SmoothOfRelativeDimension (n x) f := by
    apply IsZariskiLocalAtSource.of_forall_exists_ι_comp
    intro y
    exact ⟨U y, hx y, (hloc.apply_eq_of_preconnectedSpace y x) ▸ hn y⟩
  refine ⟨n x, hglobal, ?_⟩
  intro m hm
  have : SmoothOfRelativeDimension (n x) f := hglobal
  have : SmoothOfRelativeDimension m f := hm
  exact PureRelativeDimension.unique (d := m) (e := n x) f

/-- A nonempty fibre of a morphism smooth of relative dimension `n` has dimension `n`. -/
theorem topologicalKrullDim_fiber_eq_of_smoothOfRelativeDimension {X S : Scheme.{u}}
    {n : ℕ} (f : X ⟶ S) (s : S) [SmoothOfRelativeDimension n f]
    [Nonempty (f.fiber s)] : topologicalKrullDim (f.fiber s) = n := by
  have : SmoothOfRelativeDimension n (f.fiberToSpecResidueField s) :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) inferInstance
  apply topologicalKrullDim_eq_of_smoothOfRelativeDimension (k := S.residueField s)
    (f := f.fiberToSpecResidueField s)

/-- The self-product projections of a nonempty smooth scheme of nonzero relative dimension
are distinct. -/
theorem pullback_fst_ne_snd_of_smoothOfRelativeDimension
    {X S : Scheme.{u}} (f : X ⟶ S) [Nonempty X] {n : ℕ} (hn : n ≠ 0)
    [SmoothOfRelativeDimension n f] : pullback.fst f f ≠ pullback.snd f f := by
  intro h
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  have : Mono f := (mono_iff_fst_eq_snd (pullback.isLimit f f)).mpr h
  have : IsOpenImmersion f := .of_flat_of_mono f
  let x : X := Classical.choice ‹Nonempty X›
  have : Nonempty (f.fiber (f x)) := ⟨f.asFiber x⟩
  have hd := f.topologicalKrullDim_fiber_eq_of_smoothOfRelativeDimension (f x) (n := n)
  have hzero := f.topologicalKrullDim_fiber_eq_of_smoothOfRelativeDimension (f x) (n := 0)
  exact hn (by exact_mod_cast hd.symm.trans hzero)

/-- If the target of a flat surjective locally quasi-finite cover has a point, the smooth
composite and the original morphism have equal prescribed relative dimensions. -/
theorem relativeDimension_eq_of_comp_locallyQuasiFinite_flat_surjective {m n : ℕ}
    {Y X S : Scheme.{u}} (p : Y ⟶ X) (f : X ⟶ S)
    [LocallyQuasiFinite p] [Flat p] [Surjective p] [SmoothOfRelativeDimension m (p ≫ f)]
    [SmoothOfRelativeDimension n f] (x : X) : m = n := by
  let q := p.fiberCompMap f (f x)
  have hq := (p.isPullback_fiberCompMap f (f x)).flip
  have : Flat q := MorphismProperty.of_isPullback hq inferInstance
  have : LocallyQuasiFinite q := MorphismProperty.of_isPullback hq inferInstance
  have : Surjective q := MorphismProperty.of_isPullback hq inferInstance
  have : Nonempty (f.fiber (f x)) := ⟨f.asFiber x⟩
  have : Nonempty ((p ≫ f).fiber (f x)) := q.surjective.nonempty
  have hdim := q.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite
  have hdimY := (p ≫ f).topologicalKrullDim_fiber_eq_of_smoothOfRelativeDimension (f x) (n := m)
  have hdimX := f.topologicalKrullDim_fiber_eq_of_smoothOfRelativeDimension (f x) (n := n)
  exact_mod_cast hdimY.symm.trans (hdim.trans hdimX)

section CompToField

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
  (q : Y ⟶ Spec (.of k)) {m n : ℕ} [SmoothOfRelativeDimension n q]
  [SmoothOfRelativeDimension m (f ≫ q)]

include q in
/-- Near every point, a smooth morphism between schemes smooth of relative dimensions `m` and `n`
over a field is smooth of some relative dimension `d` with `d + n = m`. -/
private theorem exists_smoothOfRelativeDimension_add_eq (x : X) :
    ∃ (V : X.Opens) (d : ℕ), x ∈ V ∧ d + n = m ∧ SmoothOfRelativeDimension d (V.ι ≫ f) := by
  obtain ⟨V, d, hx, hV⟩ := f.exists_smoothOfRelativeDimension_ι_comp_of_smooth x
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have h₁ : SmoothOfRelativeDimension (d + n) (V.ι ≫ f ≫ q) := by
    rw [← Category.assoc]
    infer_instance
  have h₂ : SmoothOfRelativeDimension (0 + m) (V.ι ≫ f ≫ q) := inferInstance
  have h := (topologicalKrullDim_eq_of_smoothOfRelativeDimension (V.ι ≫ f ≫ q)
    (n := d + n)).symm.trans
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension (V.ι ≫ f ≫ q) (n := 0 + m))
  exact ⟨V, d, hx, by rw [zero_add] at h; exact_mod_cast h, hV⟩

include f q in
/-- If there is a smooth morphism from a nonempty scheme smooth of relative dimension `m` over a
field to one smooth of relative dimension `n`, then `n ≤ m`. -/
theorem relativeDimension_le_of_smooth_comp_toField [Nonempty X] : n ≤ m := by
  obtain ⟨-, d, -, h, -⟩ :=
    exists_smoothOfRelativeDimension_add_eq f q (m := m) (n := n) (Classical.arbitrary X)
  omega

include q in
/-- **The relative dimension of a smooth map between smooth schemes over a field.** A smooth
morphism from a scheme smooth of relative dimension `m` over a field to one smooth of relative
dimension `n` is smooth of relative dimension `m - n`. The schemes may have many components. -/
theorem smoothOfRelativeDimension_sub_of_comp_toField : SmoothOfRelativeDimension (m - n) f :=
  IsZariskiLocalAtSource.of_forall_exists_ι_comp fun x ↦ by
    obtain ⟨V, d, hx, h, hV⟩ := exists_smoothOfRelativeDimension_add_eq f q (m := m) (n := n) x
    obtain rfl : d = m - n := by omega
    exact ⟨V, hx, hV⟩

end CompToField

/-- **The relative dimension of a smooth map between irreducible varieties.** The relative
dimension is the difference of the absolute dimensions. The source and target need not be
separated or quasi-compact. -/
theorem smoothOfRelativeDimension_of_smooth_comp_toField {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y] (f : X ⟶ Y) [Smooth f]
    (q : Y ⟶ Spec (.of k)) [Smooth q] {m n : ℕ}
    (hX : topologicalKrullDim X = m) (hY : topologicalKrullDim Y = n) :
    n ≤ m ∧ SmoothOfRelativeDimension (m - n) f := by
  have : SmoothOfRelativeDimension n q := smoothOfRelativeDimension_of_topologicalKrullDim_eq q hY
  have : SmoothOfRelativeDimension m (f ≫ q) :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq (f ≫ q) hX
  exact ⟨f.relativeDimension_le_of_smooth_comp_toField q,
    f.smoothOfRelativeDimension_sub_of_comp_toField q⟩

/-- For a closed immersion between schemes smooth over the same base in relative dimensions
`m` and `n = m + k`, coheight in the ambient scheme exceeds coheight in the closed subscheme
by `k`. -/
theorem coheight_eq_add_of_smoothOfRelativeDimension {Z X S : Scheme.{u}}
    (ι : Z ⟶ X) (f : X ⟶ S) [IsClosedImmersion ι] [IsLocallyNoetherian S] {n m k : ℕ}
    [SmoothOfRelativeDimension n f] [SmoothOfRelativeDimension m (ι ≫ f)] (hnm : n = m + k)
    (y : Z) : coheight (ι y) = coheight y + k := by
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  have : Smooth (ι ≫ f) := SmoothOfRelativeDimension.smooth m (ι ≫ f)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (ι ≫ f)
  have hfX := f.coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap f) (ι y)
  have hfZ := (ι ≫ f).coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap _) y
  rw [f.coheight_fiber_asFiber (ι y)] at hfX
  rw [(ι ≫ f).coheight_fiber_asFiber y] at hfZ
  let K := S.residueField (f (ι y))
  let F := f.fiber (f (ι y))
  let F' := (ι ≫ f).fiber ((ι ≫ f) y)
  let : F.Over (Spec (.of K)) := ⟨f.fiberToSpecResidueField (f (ι y))⟩
  let : F'.Over (Spec (.of K)) := ⟨(ι ≫ f).fiberToSpecResidueField ((ι ≫ f) y)⟩
  have : SmoothOfRelativeDimension n (F ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (S.fromSpecResidueField _)) ‹_›
  have : SmoothOfRelativeDimension m (F' ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (ι ≫ f) _) ‹_›
  have : Smooth (F ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth n _
  have : Smooth (F' ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth m _
  have hF := (pureRelativeDimension_iff_of_field (d := n) (F ↘ Spec (.of K))).mp inferInstance
  have hF' := (pureRelativeDimension_iff_of_field (d := m) (F' ↘ Spec (.of K))).mp inferInstance
  have hdX := coheight_add_trdeg_eq_of_isPureDimensional K hF.2 (f.asFiber (ι y))
  have hdZ := coheight_add_trdeg_eq_of_isPureDimensional K hF'.2 ((ι ≫ f).asFiber y)
  let j : F' ⟶ F := pullback.lift ((ι ≫ f).fiberι _ ≫ ι) (F' ↘ Spec (.of K))
    (by rw [Category.assoc]; exact (ι ≫ f).fiber_fac _)
  have hj_fst : j ≫ f.fiberι _ = (ι ≫ f).fiberι _ ≫ ι := pullback.lift_fst _ _ _
  have : j.IsOver (Spec (.of K)) := ⟨pullback.lift_snd _ _ _⟩
  have : SurjectiveOnStalks j :=
    have : SurjectiveOnStalks (j ≫ f.fiberι _) := hj_fst ▸ inferInstance
    SurjectiveOnStalks.of_comp j (f.fiberι _)
  have hj_apply : j ((ι ≫ f).asFiber y) = f.asFiber (ι y) := (f.fiberι _).isEmbedding.injective <|
    by rw [← Scheme.Hom.comp_apply, hj_fst, Scheme.Hom.comp_apply,
      Scheme.Hom.fiberι_asFiber, Scheme.Hom.fiberι_asFiber]
  have htr : Algebra.trdeg K (F'.residueField ((ι ≫ f).asFiber y)) =
      Algebra.trdeg K (F.residueField (f.asFiber (ι y))) :=
    hj_apply ▸ j.trdeg_residueField_eq_of_isIso_residueFieldMap ((ι ≫ f).asFiber y)
  have hfib : coheight (f.asFiber (ι y)) = coheight ((ι ≫ f).asFiber y) + k := by
    refine ENat.add_left_injective_of_ne_top
      (ENat.natCast_ne_top (Algebra.trdeg K (F.residueField (f.asFiber (ι y)))).toNat) ?_
    dsimp only
    rw [htr] at hdZ
    rw [hdX, add_right_comm, hdZ, hnm]
    norm_cast
  -- The two points map to the same point of the base by evaluation of the composite.
  rw [hfX, hfZ, hfib, add_assoc]
  exact congrArg (fun x : S ↦ coheight x + (coheight ((ι ≫ f).asFiber y) + k))
    (Scheme.Hom.comp_apply ι f y).symm

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

/-- A morphism smooth of relative dimension `n` has fibres of dimension at most `n`.
Empty fibres are allowed. -/
instance relativeDimensionLE_of_smoothOfRelativeDimension {X Y : Scheme.{u}}
    (n : ℕ) (f : X ⟶ Y) [SmoothOfRelativeDimension n f] : RelativeDimensionLE n f where
  topologicalKrullDim_fiber_le y := by
    rcases isEmpty_or_nonempty (f.fiber y) with hEmpty | hNonempty
    · let := hEmpty
      exact (topologicalKrullDim_zero_of_discreteTopology (f.fiber y)).trans
        (by exact_mod_cast Nat.zero_le n)
    · let := hNonempty
      exact (f.topologicalKrullDim_fiber_eq_of_smoothOfRelativeDimension y (n := n)).le

end TauCeti.AlgebraicGeometry
