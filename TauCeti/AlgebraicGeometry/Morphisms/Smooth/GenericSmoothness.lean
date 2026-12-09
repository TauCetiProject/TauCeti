/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
import TauCeti.Topology.Sober

/-!
# Generic smoothness over a field of characteristic zero

The nonsmooth locus of a morphism from a smooth finite-type scheme to an integral variety
misses the fibre at the generic point, where the base local ring is its function field.
The image of that locus therefore has proper closure. Removing this closure gives a dense
base open over which the original morphism is smooth. For dominant maps between integral
schemes, the smooth relative dimension is the difference of the absolute dimensions.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_dense_smooth_restrict_of_smooth_comp` gives a smooth
  restriction over a dense base open for a smooth Noetherian source.
* `AlgebraicGeometry.Scheme.Hom.exists_dense_smoothOfRelativeDimension_restrict_of_smooth_comp`
  computes the relative dimension of the restriction and of every original fibre there.
* `AlgebraicGeometry.Scheme.Hom.exists_dense_smoothOfRelativeDimension_ι_comp` gives a dense
  smooth source open of the expected relative dimension for an integral source.

## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, §3.3.
* The generic-fibre and dense-open argument adapts
  [AxiomMath/MMP][mmp-generic-smoothness] (Apache-2.0). The dimension argument below uses
  composition of smooth relative dimensions.

[mmp-generic-smoothness]: https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/AlgebraicGeometry/Morphisms/GenericSmoothness.lean#L105-L157
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti TauCeti.AlgebraicGeometry

/-- **Generic smoothness over a dense base open.** For a morphism `f : X ⟶ Y` over a field of
characteristic zero, with `X` smooth and Noetherian, and `Y` integral and locally of finite type,
there is a dense open in the smooth locus of `Y` over which `f` is smooth. -/
theorem exists_dense_smooth_restrict_of_smooth_comp {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} [IsIntegral Y] [NoetherianSpace X] (f : X ⟶ Y)
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [Smooth (f ≫ q)] :
    ∃ U : Y.Opens, Dense (U : Set Y) ∧ U ≤ q.smoothLocus ∧ Smooth (f ∣_ U) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f q
  have hgen : ∀ x : X, f x = genericPoint Y → x ∈ f.smoothLocus := by
    intro x hx
    have := isRegularLocalRing_stalk_of_smooth (f ≫ q) x
    exact f.mem_smoothLocus_of_map_eq_genericPoint q x hx
  let Z : Set X := (f.smoothLocus : Set X)ᶜ
  have hη : genericPoint Y ∉ closure (f '' Z) :=
    f.continuous.notMem_closure_image_of_notMem_image_genericPoint
      f.smoothLocus.isOpen.isClosed_compl genericPoint_specializes
      (by rintro ⟨x, hx, hfx⟩; exact hx (hgen x hfx))
  let U₀ : Y.Opens := ⟨(closure (f '' Z))ᶜ, isClosed_closure.isOpen_compl⟩
  refine ⟨U₀ ⊓ q.smoothLocus, ?_, inf_le_right, ?_⟩
  · exact (U₀ ⊓ q.smoothLocus).isOpen.dense
      ⟨genericPoint Y, hη, q.genericPoint_mem_smoothLocus_of_perfectField⟩
  · refine Scheme.Hom.smoothLocus_eq_top_iff.mp (top_unique fun x _ ↦ ?_)
    rw [Scheme.Hom.mem_smoothLocus]
    refine (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
      (morphismRestrictStalkMap f _ x)).mpr ?_
    rw [← Scheme.Hom.mem_smoothLocus]
    by_contra hx
    exact x.property.1 (subset_closure ⟨x.val, hx, rfl⟩)

/-- **Generic smoothness with expected-dimensional fibres.** A dominant map over a field of
characteristic zero from an irreducible smooth Noetherian scheme to an integral scheme locally
of finite type is smooth over a dense base open. The restricted map and each original fibre over
that open are smooth of relative dimension `d`, where `d + dim Y = dim X`. The original fibres
are nonempty and every irreducible component has dimension `d`. -/
theorem exists_dense_smoothOfRelativeDimension_restrict_of_smooth_comp {k : Type u}
    [Field k] [CharZero k] {X Y : Scheme.{u}} [IrreducibleSpace X] [NoetherianSpace X]
    [IsIntegral Y] (f : X ⟶ Y) (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    [IsDominant f] [Smooth (f ≫ q)] :
    ∃ (d : ℕ) (U : Y.Opens), Dense (U : Set Y) ∧ U ≤ q.smoothLocus ∧
      (d : WithBot ℕ∞) + topologicalKrullDim Y = topologicalKrullDim X ∧
      SmoothOfRelativeDimension d (f ∣_ U) ∧
      ∀ y ∈ U, Nonempty (f.fiber y) ∧ SmoothOfRelativeDimension d (f.fiberToSpecResidueField y) ∧
        IsPureDimensional d (f.fiber y) := by
  obtain ⟨U, hU, hUq, hf⟩ := f.exists_dense_smooth_restrict_of_smooth_comp q
  obtain ⟨y, hy⟩ := hU.nonempty
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  have : Nonempty (f ⁻¹ᵁ U).toScheme := inferInstanceAs (Nonempty (f ⁻¹ᵁ U))
  have : Smooth (U.ι ≫ q) := (q.smooth_ι_comp_iff_le_smoothLocus U).mpr hUq
  have : IsIntegral X := (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr
    ⟨inferInstance, (f ≫ q).isReduced_of_smooth⟩
  obtain ⟨m, hm⟩ := (f ≫ q).exists_topologicalKrullDim_eq_natCast
  obtain ⟨n, hn⟩ := q.exists_topologicalKrullDim_eq_natCast
  have hX' : topologicalKrullDim (f ⁻¹ᵁ U).toScheme = m :=
    (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (f ≫ q)
      (f ⁻¹ᵁ U).ι.isOpenEmbedding).trans hm
  have hY' : topologicalKrullDim U.toScheme = n :=
    (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType q
      U.ι.isOpenEmbedding).trans hn
  obtain ⟨hle, hrel⟩ := (f ∣_ U).smoothOfRelativeDimension_of_smooth_comp_toField
    (U.ι ≫ q) hX' hY'
  -- The image of the smooth restriction is open and nonempty. Use it as the base open
  -- so that the original fibres considered below are nonempty.
  let g := (f ∣_ U) ≫ U.ι
  have : Smooth g := inferInstanceAs (Smooth ((f ∣_ U) ≫ U.ι))
  have hgOpen : IsOpen (Set.range g) := by
    simpa only [Set.image_univ] using g.isOpenMap _ isOpen_univ
  let V : Y.Opens := ⟨Set.range g, hgOpen⟩
  have hVU : V ≤ U := by
    rintro y ⟨z, rfl⟩
    exact ((f ∣_ U) z).property
  have hV : Dense (V : Set Y) := V.isOpen.dense (Set.range_nonempty g)
  have : SmoothOfRelativeDimension (m - n) (f ∣_ V) :=
    IsZariskiLocalAtTarget.restrict_of_le (@SmoothOfRelativeDimension (m - n)) hrel hVU
  refine ⟨m - n, V, hV, hVU.trans hUq, ?_, inferInstance, ?_⟩
  · rw [hm, hn, ← Nat.cast_add, Nat.sub_add_cancel hle]
  · intro y hy
    have hF := f.smoothOfRelativeDimension_fiberToSpecResidueField_of_restrict V
      (d := m - n) hy
    obtain ⟨x, rfl⟩ := hy
    have hx : f ((f ⁻¹ᵁ U).ι x) = g x := by rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι]
    exact ⟨⟨hx ▸ f.asFiber ((f ⁻¹ᵁ U).ι x)⟩, hF,
      ((pureRelativeDimension_iff_of_field (f.fiberToSpecResidueField (g x))).mp
        ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hF).2).2⟩

/-- **Generic smoothness on the source.** A dominant map between integral schemes locally of
finite type over a characteristic-zero field is smooth of the expected relative dimension on a
dense source open. The open maps into the smooth locus of the target over the field, so it is
also smooth over the field. -/
theorem exists_dense_smoothOfRelativeDimension_ι_comp {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [LocallyOfFiniteType (f ≫ q)] [IsDominant f] :
    ∃ (d : ℕ) (U : X.Opens), Dense (U : Set X) ∧ U ≤ f ⁻¹ᵁ q.smoothLocus ∧
      (d : WithBot ℕ∞) + topologicalKrullDim Y = topologicalKrullDim X ∧
      SmoothOfRelativeDimension d (U.ι ≫ f) ∧ Smooth (U.ι ≫ f ≫ q) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f q
  let V := q.smoothLocus
  let U := f.smoothLocus ⊓ f ⁻¹ᵁ V
  have hxY := f.genericPoint_eq_of_isDominant
  have hy : genericPoint Y ∈ V := q.genericPoint_mem_smoothLocus_of_perfectField
  have hx : genericPoint X ∈ U := by
    have : IsRegularLocalRing (X.presheaf.stalk (genericPoint X)) :=
      inferInstanceAs (IsRegularLocalRing X.functionField)
    exact ⟨f.mem_smoothLocus_of_map_eq_genericPoint q (genericPoint X) hxY,
      f.mem_preimage.mpr (hxY.symm ▸ hy)⟩
  have : Nonempty U := ⟨⟨genericPoint X, hx⟩⟩
  have : Nonempty V := ⟨⟨genericPoint Y, hy⟩⟩
  let g := f.resLE V U inf_le_right
  have hg : g ≫ V.ι = U.ι ≫ f := f.resLE_comp_ι inf_le_right
  have hg₀ : Smooth (U.ι ≫ f) := (f.smooth_ι_comp_iff_le_smoothLocus U).mpr inf_le_left
  have hcart : IsPullback (𝟙 U.toScheme) g (U.ι ≫ f) V.ι :=
    IsPullback.of_horiz_isIso_mono ⟨by simpa only [Category.id_comp] using hg.symm⟩
  have : Smooth g := MorphismProperty.of_isPullback hcart hg₀
  have : Smooth (V.ι ≫ q) := inferInstanceAs (Smooth (q.smoothLocus.ι ≫ q))
  obtain ⟨m, hm⟩ := (f ≫ q).exists_topologicalKrullDim_eq_natCast
  obtain ⟨n, hn⟩ := q.exists_topologicalKrullDim_eq_natCast
  have hX' : topologicalKrullDim U.toScheme = m :=
    (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (f ≫ q)
      U.ι.isOpenEmbedding).trans hm
  have hY' : topologicalKrullDim V.toScheme = n :=
    (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType q
      V.ι.isOpenEmbedding).trans hn
  obtain ⟨hle, hrel⟩ := g.smoothOfRelativeDimension_of_smooth_comp_toField (V.ι ≫ q) hX' hY'
  have hrel' : SmoothOfRelativeDimension (m - n) (U.ι ≫ f) := by
    rw [← hg]
    simpa only [Nat.add_zero] using
      (inferInstance : SmoothOfRelativeDimension ((m - n) + 0) (g ≫ V.ι))
  refine ⟨m - n, U, U.isOpen.dense ⟨genericPoint X, hx⟩, inf_le_right, ?_, hrel', ?_⟩
  · rw [hm, hn, ← Nat.cast_add, Nat.sub_add_cancel hle]
  · rw [← Category.assoc, ← hg, Category.assoc]
    infer_instance

end AlgebraicGeometry.Scheme.Hom
