/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Fibers.SubsetOpen
public import TauCeti.AlgebraicGeometry.RationalPoint.Dense
public import TauCeti.AlgebraicGeometry.RationalPoint.Over
public import TauCeti.Topology.Constructible.Jacobson

/-!
# Rational points in images of scheme morphisms

Over an algebraically closed field `k`, a `k`-point of an arbitrary scheme lies in the topological
image of a morphism locally of finite type exactly when it lifts to a `k`-point of the source.
This compares the full scheme image, which can contain nonclosed points, with the image on
rational points. No reducedness, smoothness or separability hypothesis is needed.

Constructible subsets of a locally finite-type scheme are determined by their rational
points; in particular a nonempty locally closed subset contains a rational point, so the
rational points are dense (`Over.denseRange_pointValue`). Every point of a locally quasi-finite
closed subscheme is a rational point of it
(`IdealSheafData.exists_rationalPoint_le_ker_of_mem_support`). Chevalley's
theorem, applied over the affine opens of a locally finite-type target, therefore detects on
rational points the inclusion of the image of a morphism from a locally finite-type scheme in the
image of a quasi-compact morphism from a locally finite-type scheme, and the surjectivity of a
quasi-compact morphism from a locally finite-type scheme.
These comparisons allow rational orbit calculations to control the full constructible image of an
algebraic orbit morphism.

Over an algebraically closed field, a rational point in the image of a locally closed subset
lifts into that subset when the rational fibre is locally of finite type. This is
`exists_comp_eq_and_mem_of_mem_image` for schemes and `exists_point_comp_eq_of_mem_image` in
the slice over the field; for a surjective morphism every rational point lifts
(`exists_point_comp_eq_of_surjective`). For a universally closed morphism,
`mem_fiberSubsetOpen_iff_forall_rationalPoint` tests membership in the fibre-containment open
by checking all rational lifts of the point.

The proofs use Mathlib's `pointOfClosedPoint` and Chevalley theorem. Lifting a rational point
along a morphism locally of finite type rests on the fact that a nonempty fibre locally of finite
type over an algebraically closed field has a rational point.

## References

* J. S. Milne, *Algebraic Groups* (2017), §7.c, the comparison of geometric orbits with
  rational-point orbits.
-/

public section

open CategoryTheory Limits Topology

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z : Scheme.{u}}

/-- A nonempty locally closed subset of a locally finite-type scheme over an algebraically
closed field contains a rational point. -/
theorem _root_.IsLocallyClosed.exists_rationalPoint_mem {s : Set Y} (hs : IsLocallyClosed s)
    (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType π] (hne : s.Nonempty) :
    ∃ p : Spec (.of k) ⟶ Y, p ≫ π = 𝟙 _ ∧ p (IsLocalRing.closedPoint k) ∈ s := by
  let : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace π
  obtain ⟨y, hys, hyc⟩ := nonempty_inter_closedPoints hne hs
  have hyclosed : IsClosed {y} := mem_closedPoints_iff.mp hyc
  exact ⟨pointOfClosedPoint π y hyclosed, pointOfClosedPoint_comp π y hyclosed,
    (pointOfClosedPoint_apply π y hyclosed _).symm ▸ hys⟩

/-- **A locally quasi-finite closed subscheme over an algebraically closed field has a rational
point at each of its points.** The rational point factors through the closed subscheme, which is
expressed by the inclusion of ideal sheaves `I ≤ x.ker`. -/
theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.exists_rationalPoint_le_ker_of_mem_support
    {I : Y.IdealSheafData} (π : Y ⟶ Spec (.of k)) [LocallyQuasiFinite (I.subschemeι ≫ π)] {y : Y}
    (hy : y ∈ I.support) :
    ∃ x : Spec (.of k) ⟶ Y, x ≫ π = 𝟙 _ ∧ I ≤ x.ker ∧ x (IsLocalRing.closedPoint k) = y := by
  obtain ⟨z, rfl⟩ : y ∈ Set.range I.subschemeι := by rwa [I.range_subschemeι]
  -- the residue field at `z` is finite over `k`, so its spectrum has a rational point
  have : IsFinite (I.subscheme.fromSpecResidueField z ≫ I.subschemeι ≫ π) :=
    .of_locallyQuasiFinite _
  obtain ⟨x, hx, -⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem
    (I.subscheme.fromSpecResidueField z ≫ I.subschemeι ≫ π) Set.univ_nonempty
  refine ⟨(x ≫ I.subscheme.fromSpecResidueField z) ≫ I.subschemeι, by simpa using hx,
    by simpa using (x ≫ I.subscheme.fromSpecResidueField z).le_ker_comp I.subschemeι, ?_⟩
  exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg I.subschemeι
    ((Scheme.Hom.comp_apply _ _ _).trans (I.subscheme.fromSpecResidueField_apply z _)))

/-- A point over an algebraically closed field lifts into a locally closed set if it belongs to the
image of that set and its fibre is locally of finite type. -/
theorem exists_comp_eq_and_mem_of_mem_image (f : X ⟶ Y) {s : Set X} (hs : IsLocallyClosed s)
    (p : Spec (.of k) ⟶ Y) [LocallyOfFiniteType (pullback.snd f p)]
    (hp : p (IsLocalRing.closedPoint k) ∈ f '' s) :
    ∃ q : Spec (.of k) ⟶ X, q ≫ f = p ∧ q (IsLocalRing.closedPoint k) ∈ s := by
  obtain ⟨x, hx, hxp⟩ := hp
  obtain ⟨z, hzx, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := p) x
    (IsLocalRing.closedPoint k) hxp
  let a := pullback.fst f p
  let b := pullback.snd f p
  have hne : (a ⁻¹' s).Nonempty := ⟨z, Set.mem_preimage.mpr (hzx.symm ▸ hx)⟩
  obtain ⟨q, hq, hqs⟩ := (hs.preimage a.continuous).exists_rationalPoint_mem b hne
  refine ⟨q ≫ a, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hq, Category.id_comp]
  · let t : Spec (.of k) := IsLocalRing.closedPoint k
    exact (q.comp_apply a t).symm ▸ Set.mem_preimage.mp hqs

/-- For an algebraically closed field `k` and a morphism `f : X ⟶ Y` locally of finite type between
arbitrary schemes, a `k`-point `p : Spec k ⟶ Y` lifts along `f` to a `k`-point of `X` if and only
if its image point lies in the image of `f`. -/
theorem exists_comp_eq_iff_mem_range (f : X ⟶ Y) [LocallyOfFiniteType f]
    (p : Spec (.of k) ⟶ Y) :
    (∃ q : Spec (.of k) ⟶ X, q ≫ f = p) ↔ p (IsLocalRing.closedPoint k) ∈ Set.range f := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q (IsLocalRing.closedPoint k), (q.comp_apply f _).symm⟩
  · intro hp
    obtain ⟨q, hq, -⟩ := f.exists_comp_eq_and_mem_of_mem_image isClosed_univ.isLocallyClosed p
      (by simpa only [Set.image_univ] using hp)
    exact ⟨q, hq⟩

/-- Inclusion between constructible subsets of a locally finite-type scheme over an
algebraically closed field can be tested on rational points. -/
theorem _root_.Topology.IsConstructible.subset_iff_forall_rationalPoint
    {s t : Set Y} (hs : IsConstructible s) (π : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType π] (ht : IsConstructible t) :
    s ⊆ t ↔ ∀ (p : Spec (.of k) ⟶ Y), p ≫ π = 𝟙 _ →
      p (IsLocalRing.closedPoint k) ∈ s → p (IsLocalRing.closedPoint k) ∈ t := by
  let : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace π
  refine ⟨fun h _ _ hy ↦ h hy, fun h ↦ (hs.subset_iff_inter_closedPoints_subset ht).mpr ?_⟩
  rintro y ⟨hys, hyc⟩
  have hyclosed : IsClosed {y} := mem_closedPoints_iff.mp hyc
  refine ⟨?_, hyc⟩
  have heval := pointOfClosedPoint_apply π y hyclosed (IsLocalRing.closedPoint k)
  exact heval ▸ h (pointOfClosedPoint π y hyclosed)
    (pointOfClosedPoint_comp π y hyclosed) (heval.symm ▸ hys)

/-- Constructible subsets of a locally finite-type scheme over an algebraically closed
field are equal exactly when they have the same rational points. -/
theorem _root_.Topology.IsConstructible.eq_iff_forall_rationalPoint
    {s t : Set Y} (hs : IsConstructible s) (π : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType π] (ht : IsConstructible t) :
    s = t ↔ ∀ (p : Spec (.of k) ⟶ Y), p ≫ π = 𝟙 _ →
      (p (IsLocalRing.closedPoint k) ∈ s ↔ p (IsLocalRing.closedPoint k) ∈ t) := by
  rw [Set.Subset.antisymm_iff, hs.subset_iff_forall_rationalPoint π ht,
    ht.subset_iff_forall_rationalPoint π hs]
  exact ⟨fun h p hp ↦ ⟨h.1 p hp, h.2 p hp⟩,
    fun h ↦ ⟨fun p hp ↦ (h p hp).mp, fun p hp ↦ (h p hp).mpr⟩⟩

section FiniteType

variable (f : X ⟶ Y) (π : Y ⟶ Spec (.of k))
  [LocallyOfFiniteType π] [LocallyOfFiniteType (f ≫ π)]

/-- Over an algebraically closed field `k`, the image of a morphism `f` from a locally finite-type
scheme is contained in the image of a quasi-compact morphism `g` from a locally finite-type scheme,
both into a locally finite-type scheme, exactly when every rational point that lifts along `f`
lifts along `g`. -/
theorem range_subset_range_iff_forall_rationalPoint (g : Z ⟶ Y)
    [LocallyOfFiniteType (g ≫ π)] [QuasiCompact g] :
    Set.range f ⊆ Set.range g ↔
      ∀ (p : Spec (.of k) ⟶ Y), p ≫ π = 𝟙 _ →
        (∃ q : Spec (.of k) ⟶ X, q ≫ f = p) →
          ∃ r : Spec (.of k) ⟶ Z, r ≫ g = p := by
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  let : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g π
  refine ⟨fun h p _ ⟨q, hq⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hq
    exact (g.exists_comp_eq_iff_mem_range (q ≫ f)).mpr (h ⟨_, (q.comp_apply f _).symm⟩)
  rintro _ ⟨x, rfl⟩
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f x))
  -- By Chevalley's theorem the image of `g` meets the affine open `V` in a constructible set, and
  -- the inclusion of its preimage under `f` is tested on the rational points of `X`.
  have hVc : IsConstructible (V : Set Y) := hV.isCompact.isConstructible V.isOpen
  have hgV : IsConstructible (Set.range g ∩ V) := by
    simpa using (g.isLocallyConstructible_image (s := Set.univ)
      IsLocallyConstructible.univ).inter_of_isOpen_isCompact V.isOpen hV.isCompact
  refine (((f.isConstructible_preimage hVc).subset_iff_forall_rationalPoint (f ≫ π)
    (f.isConstructible_preimage hgV)).mpr (fun q hq hqV ↦ ⟨?_, hqV⟩) hxV).1
  obtain ⟨r, hr⟩ := h (q ≫ f) (by rwa [Category.assoc]) ⟨q, rfl⟩
  obtain ⟨z, hz⟩ := (g.exists_comp_eq_iff_mem_range (q ≫ f)).mp ⟨r, hr⟩
  exact ⟨z, hz.trans (q.comp_apply f _)⟩

/-- A quasi-compact morphism from a locally finite-type scheme to a locally finite-type scheme over
an algebraically closed field is surjective on all scheme points exactly when every rational point
has a rational lift. -/
theorem surjective_iff_forall_rationalPoint [QuasiCompact f] :
    Function.Surjective f ↔ ∀ (p : Spec (.of k) ⟶ Y), p ≫ π = 𝟙 _ →
      ∃ q : Spec (.of k) ⟶ X, q ≫ f = p := by
  constructor
  · intro hf p _
    let : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f π
    exact (f.exists_comp_eq_iff_mem_range p).mpr (hf _)
  · intro h y
    exact ((𝟙 Y : Y ⟶ Y).range_subset_range_iff_forall_rationalPoint π f).mpr
      (fun p hp _ ↦ h p hp) ⟨y, rfl⟩

end FiniteType

end AlgebraicGeometry.Scheme.Hom

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Over.Hom

open AlgebraicGeometry

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

local notation "pt" => IsLocalRing.closedPoint k

/-- A rational point over an algebraically closed field lifts into a locally closed set when the
point belongs to its image and the rational fibre is locally of finite type. -/
theorem exists_point_comp_eq_of_mem_image
    {A B : Over (Spec (.of k))} (f : A ⟶ B) {Z : Set A.left} (hZ : IsLocallyClosed Z)
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ B) [LocallyOfFiniteType (pullback.snd f.left y.left)]
    (hy : y.left pt ∈ f.left '' Z) :
    ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ A, x ≫ f = y ∧ x.left pt ∈ Z := by
  obtain ⟨x, hy', hx⟩ := f.left.exists_comp_eq_and_mem_of_mem_image hZ y.left hy
  have hw : x ≫ A.hom = 𝟙 _ := by
    rw [← Over.w f, ← Category.assoc, hy', Over.w y, Over.tensorUnit_hom]
  exact ⟨Over.homMk x hw, Over.OverMorphism.ext hy', hx⟩

/-- Over an algebraically closed field, a rational point lifts along a surjective morphism whose
rational fibre is locally of finite type. -/
theorem exists_point_comp_eq_of_surjective
    {A B : Over (Spec (.of k))} (f : A ⟶ B) [Surjective f.left]
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ B) [LocallyOfFiniteType (pullback.snd f.left y.left)] :
    ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ A, x ≫ f = y := by
  obtain ⟨x, hx, -⟩ := f.exists_point_comp_eq_of_mem_image isClosed_univ.isLocallyClosed y
    (by rw [Set.image_univ]; exact f.left.surjective _)
  exact ⟨x, hx⟩

/-- Membership in the fibre-containment open at a rational point over an algebraically
closed field can be tested on rational lifts when the rational fibre is locally of finite type. -/
theorem mem_fiberSubsetOpen_iff_forall_rationalPoint
    {A B : Over (Spec (.of k))} (f : A ⟶ B) [UniversallyClosed f.left] (V : A.left.Opens)
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ B) [LocallyOfFiniteType (pullback.snd f.left y.left)] :
    y.left pt ∈ f.left.fiberSubsetOpen V ↔
      ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ A, x ≫ f = y → x.left pt ∈ V := by
  constructor
  · intro h x hx
    exact (f.left.mem_fiberSubsetOpen V _).mp h _ (by rw [← Over.pointValue_comp, hx])
  · intro h
    by_contra hn
    rw [← SetLike.mem_coe, Scheme.Hom.coe_fiberSubsetOpen, Set.mem_compl_iff] at hn
    obtain ⟨x, hx, hxV⟩ :=
      f.exists_point_comp_eq_of_mem_image V.isOpen.isClosed_compl.isLocallyClosed y
      (Classical.not_not.mp hn)
    exact hxV (h x hx)

end CategoryTheory.Over.Hom

namespace CategoryTheory.Over

open AlgebraicGeometry

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field, the underlying points of the rational points of a
locally finite-type scheme are dense. -/
theorem denseRange_pointValue (A : Over (Spec (.of k))) [LocallyOfFiniteType A.hom] :
    DenseRange (pointValue : (𝟙_ (Over (Spec (.of k))) ⟶ A) → A.left) := by
  refine dense_iff_inter_open.mpr fun U hU hne ↦ ?_
  obtain ⟨p, hp, hx⟩ := hU.isLocallyClosed.exists_rationalPoint_mem A.hom hne
  exact ⟨_, hx, Over.homMk p hp, rfl⟩

end CategoryTheory.Over
