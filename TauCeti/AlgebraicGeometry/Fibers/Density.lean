/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.GDelta.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Fibers.Basic
import TauCeti.AlgebraicGeometry.Fibers.GenericPoint
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension

/-!
# Subsets dense in the fibres of a morphism

An open `U` of `X` is dense in every fibre of `f : X ⟶ S` when `f.fiberι s ⁻¹' U` is dense for every
point `s` of `S`. This is a hypothesis on the domain of definition in Weil's theorem on the
extension of rational maps into group schemes
(`AlgebraicGeometry.Scheme.PartialMap.existsUnique_hom_of_grpObj`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.dense_fiberι_preimage_iff`: a subset is dense in each fibre
  exactly when its inverse image is dense after every base change.
* `AlgebraicGeometry.Scheme.Hom.isNowhereDense_fiberι_preimage_iff`: the corresponding criterion
  for a closed subset, testing only the fibres it meets.
* `AlgebraicGeometry.Scheme.Hom.exists_mem_of_diagonal_mem`: if `U` is dense in the fibre
  through a point `x` of `X`, then every neighbourhood of the diagonal of `X ×_S X` has a point over
  `x` whose second projection lies in `U`.
* `AlgebraicGeometry.Scheme.Hom.dense_fiberι_preimage_of_coheight_le`: an open containing the points
  of codimension at most `n` of a locally Noetherian flat `S`-scheme is dense in the fibres over the
  points of `S` of codimension at most `n`.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

/-- A subset dense on each fibre is dense in the total space. -/
theorem Hom.dense_of_dense_fiberι_preimage (f : X ⟶ S) {U : Set X}
    (h : ∀ s, Dense (f.fiberι s ⁻¹' U)) : Dense U := by
  intro x
  have hx := mem_closure_image (f.fiberι (f x)).continuous.continuousAt
    (h (f x) (f.asFiber x))
  rw [f.fiberι_asFiber] at hx
  exact closure_mono (Set.image_preimage_subset _ _) hx

/-- Fibrewise density is preserved by arbitrary base change. On each fibre the comparison
is a base change of a morphism between spectra of fields, so it is open. -/
theorem _root_.CategoryTheory.IsPullback.dense_fiberι_preimage
    {X' S' : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (H : IsPullback p q f g) {U : Set X} (s : S')
    (h : Dense (f.fiberι (g s) ⁻¹' U)) : Dense (q.fiberι s ⁻¹' (p ⁻¹' U)) := by
  have : UniversallyOpen (H.toCommSq.fiberBaseChangeMap s) :=
    MorphismProperty.of_isPullback (H.isPullback_fiberBaseChangeMap s).flip inferInstance
  refine (h.preimage (H.toCommSq.fiberBaseChangeMap s).isOpenMap).mono ?_
  intro z hz
  simpa only [Set.mem_preimage, CommSq.fiberι_fiberBaseChangeMap_apply] using hz

/-- Density on the residue-field fibres is equivalent to density after every change of base. -/
theorem Hom.dense_fiberι_preimage_iff (f : X ⟶ S) (U : Set X) :
    (∀ s, Dense (f.fiberι s ⁻¹' U)) ↔
      ∀ ⦃P T : Scheme.{u}⦄ ⦃p : P ⟶ X⦄ ⦃q : P ⟶ T⦄ ⦃g : T ⟶ S⦄,
        IsPullback p q f g → Dense (p ⁻¹' U) := by
  constructor
  · intro h P T p q g H
    exact q.dense_of_dense_fiberι_preimage fun t ↦ H.dense_fiberι_preimage t (h _)
  -- The fibre inclusion is the first projection of this defining pullback.
  · exact fun h s ↦ h (IsPullback.of_hasPullback f (S.fromSpecResidueField s))

/-- A closed set is nowhere dense in each fibre it meets exactly when its complement
is dense after every base change. -/
theorem Hom.isNowhereDense_fiberι_preimage_iff (f : X ⟶ S) {Y : Set X} (hY : IsClosed Y) :
    (∀ s ∈ f '' Y, IsNowhereDense (f.fiberι s ⁻¹' Y)) ↔
      ∀ ⦃P T : Scheme.{u}⦄ ⦃p : P ⟶ X⦄ ⦃q : P ⟶ T⦄ ⦃g : T ⟶ S⦄,
        IsPullback p q f g → Dense (p ⁻¹' Yᶜ) := by
  rw [← f.dense_fiberι_preimage_iff]
  have h (s : S) : IsNowhereDense (f.fiberι s ⁻¹' Y) ↔ Dense (f.fiberι s ⁻¹' Yᶜ) := by
    rw [(hY.preimage (f.fiberι s).continuous).isNowhereDense_iff,
      interior_eq_empty_iff_dense_compl, Set.preimage_compl]
  refine ⟨fun H s ↦ (h s).mp ?_, fun H s _ ↦ (h s).mpr (H s)⟩
  by_cases hs : s ∈ f '' Y
  · exact H s hs
  have hempty : f.fiberι s ⁻¹' Y = ∅ :=
    Set.eq_empty_of_forall_notMem fun z hz ↦ hs ⟨_, hz, f.apply_fiberι s z⟩
  simp [hempty]

/-- Let `D` be an open neighbourhood of the diagonal in `X ×_S X`, and `U` an open of `X` which is
dense in the fibre through a point `x`. Then `x` is the first projection of a point of `D` whose
second projection lies in `U`. -/
theorem Hom.exists_mem_of_diagonal_mem (f : X ⟶ S) {U : X.Opens} {x : X}
    (hU : Dense (f.fiberι (f x) ⁻¹' (U : Set X))) {D : (pullback f f).Opens}
    (hD : pullback.diagonal f x ∈ D) :
    ∃ z ∈ D, pullback.fst f f z = x ∧ pullback.snd f f z ∈ U := by
  have hd := (IsPullback.of_hasPullback f f).flip.dense_fiberι_preimage x hU
  have hx : pullback.diagonal f x ∈ Set.range ((pullback.fst f f).fiberι x) := by
    rw [Scheme.Hom.range_fiberι, Set.mem_preimage, Set.mem_singleton_iff,
      ← Scheme.Hom.comp_apply, pullback.diagonal_fst]
    simp
  obtain ⟨w, hw⟩ := hx
  obtain ⟨z, hz, hzU⟩ := hd.inter_open_nonempty _
    (D.isOpen.preimage ((pullback.fst f f).fiberι x).continuous)
      ⟨w, Set.mem_preimage.mpr (hw.symm ▸ hD)⟩
  exact ⟨_, hz, (pullback.fst f f).apply_fiberι x z, hzU⟩

/-- Let `X` be locally Noetherian and let `f : X ⟶ S` lift generizations (for instance be flat).
Then an open of `X` containing all points of codimension at most `n` is dense in the fibre over
every point `s` of codimension at most `n`. -/
theorem Hom.dense_fiberι_preimage_of_coheight_le [IsLocallyNoetherian X] (f : X ⟶ S)
    (hf : GeneralizingMap f) {n : ℕ∞} {s : S} (hs : Order.coheight s ≤ n) {U : X.Opens}
    (hU : ∀ x : X, Order.coheight x ≤ n → x ∈ U) :
    Dense (f.fiberι s ⁻¹' (U : Set X)) := by
  refine (dense_iff_closure_eq.mpr (genericPoints.closure (X := f.fiber s))).mono fun ξ hξ ↦ ?_
  obtain ⟨x, hx⟩ : ∃ x, f.fiberι s ξ = x := ⟨_, rfl⟩
  have hxs : f x = s := by
    have : f.fiberι s ξ ∈ f ⁻¹' {s} := f.range_fiberι s ▸ ⟨ξ, rfl⟩
    exact hx ▸ this
  subst hxs
  obtain rfl : ξ = f.asFiber x := (f.fiberι _).isEmbedding.injective (by simp [hx])
  have hgen := (f.isFiberGenericPoint_iff_asFiber_mem_genericPoints x).mpr hξ
  have hmax : IsMax (⟨x, rfl⟩ : f ⁻¹' {f x}) := fun z hz ↦
    (Subtype.ext (f.isFiberGenericPoint_iff_forall_specializes x |>.mp hgen z z.property hz)).le
  refine Set.mem_preimage.mpr (hx.symm ▸ hU x ?_)
  rw [f.coheight_eq_coheight_add_coheight_preimage hf x, Order.coheight_eq_zero.mpr hmax, add_zero]
  exact hs

end AlgebraicGeometry.Scheme
