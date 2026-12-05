/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.RegularLocalRing.Smooth

/-!
# Generic smoothness over a field of characteristic zero

The nonsmooth locus of a morphism from a smooth finite-type scheme to an integral variety
misses the fibre at the generic point, where the base local ring is its function field.
The image of that locus therefore has proper closure. Removing this closure gives a dense
base open over which the original morphism is smooth. For dominant maps between integral
schemes, the smooth relative dimension is the difference of the absolute dimensions.

## Main results

* `TauCeti.AlgebraicGeometry.exists_dense_smooth_restrict_of_smooth_comp` gives a smooth
  restriction over a dense base open for a smooth Noetherian source.
* `TauCeti.AlgebraicGeometry.exists_dense_smoothOfRelativeDimension_restrict_of_smooth_comp`
  computes the relative dimension of the restriction and of every original fibre there.
* `TauCeti.AlgebraicGeometry.exists_dense_smoothOfRelativeDimension_ι_comp` gives a dense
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

namespace TauCeti.AlgebraicGeometry

/-- A morphism locally of finite presentation is smooth at a point with regular local ring over
    a point whose local ring is a field of characteristic zero. -/
private theorem mem_smoothLocus_of_isField_stalk {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (x : X) (hF : IsField (Y.presheaf.stalk (f x)))
    [CharZero (Y.presheaf.stalk (f x))] [IsRegularLocalRing (X.presheaf.stalk x)] :
    x ∈ f.smoothLocus := by
  let : Field (Y.presheaf.stalk (f x)) := hF.toField
  have := LocallyOfFiniteType.stalkMap f x
  rw [Scheme.Hom.mem_smoothLocus]
  algebraize [(f.stalkMap x).hom]
  have : Algebra.EssFiniteType (Y.presheaf.stalk (f x))
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) := .comp _ (X.presheaf.stalk x) _
  exact formallySmooth_of_isRegularLocalRing

/-- For an integral target over a characteristic-zero field, a point with regular local ring
lying over the generic point is a smooth point of a morphism locally of finite presentation. -/
private theorem mem_smoothLocus_of_map_eq_genericPoint {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of k)) (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (x : X) (hx : f x = genericPoint Y)
    [IsRegularLocalRing (X.presheaf.stalk x)] : x ∈ f.smoothLocus := by
  let φ : k →+* Y.presheaf.stalk (f x) := ((Scheme.ΓSpecIso (.of k)).inv ≫
    q.appTop ≫ Y.presheaf.germ ⊤ (f x) trivial).hom
  have : CharZero (Y.presheaf.stalk (f x)) := charZero_of_injective_ringHom φ.injective
  exact mem_smoothLocus_of_isField_stalk f x (hx ▸ Field.toIsField Y.functionField)

/-- For a closed subset of a Noetherian quasi-sober source, if its image misses the generic
point of the target then so does the closure of that image. -/
private theorem notMem_closure_image_of_notMem_image_genericPoint {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [NoetherianSpace X] [QuasiSober X] [T0Space Y]
    {f : X → Y} (hf : Continuous f) {Z : Set X} (hZ : IsClosed Z) {η : Y}
    (hη : ∀ y, η ⤳ y) (hZη : η ∉ f '' Z) : η ∉ closure (f '' Z) := by
  obtain ⟨S, hS, hSZ⟩ := NoetherianSpace.exists_finset_irreducible (⟨Z, hZ⟩ : Closeds X)
  have hZeq : Z = ⋃ C ∈ S, (C : Set X) := by
    simpa [Closeds.coe_finset_sup] using congrArg (fun C : Closeds X ↦ (C : Set X)) hSZ
  have hcl : closure (f '' Z) ⊆ ⋃ C ∈ S, closure (f '' (C : Set X)) := by
    rw [hZeq, Set.image_iUnion₂]
    exact closure_minimal (Set.iUnion₂_mono fun _ _ ↦ subset_closure)
      (S.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)
  intro hmem
  obtain ⟨C, hCS, hηC⟩ := Set.mem_iUnion₂.mp (hcl hmem)
  obtain ⟨g, hg⟩ : ∃ g, IsGenericPoint g (C : Set X) :=
    ⟨_, (hS ⟨C, hCS⟩).isGenericPoint_genericPoint C.isClosed⟩
  have h₁ : f '' (C : Set X) ⊆ closure {f g} := by
    rw [← isGenericPoint_def.mp hg, ← Set.image_singleton]
    exact image_closure_subset_closure_image hf
  have hsp : f g ⤳ η :=
    specializes_iff_mem_closure.mpr (closure_minimal h₁ isClosed_closure hηC)
  exact hZη ⟨g, hZeq ▸ Set.mem_iUnion₂.mpr ⟨C, hCS, hg.mem⟩, (hsp.antisymm (hη _)).eq⟩

/-- **Generic smoothness over a dense base open.** For a morphism `f : X ⟶ Y` over a field of
characteristic zero, with `X` smooth and Noetherian, and `Y` integral and locally of finite type,
there is a dense open in the smooth locus of `Y` over which `f` is smooth. -/
theorem exists_dense_smooth_restrict_of_smooth_comp {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} [IsIntegral Y] [NoetherianSpace X] (q : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType q] (f : X ⟶ Y) [Smooth (f ≫ q)] :
    ∃ U : Y.Opens, Dense (U : Set Y) ∧ U ≤ q.smoothLocus ∧ Smooth (f ∣_ U) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f q
  have hgen : ∀ x : X, f x = genericPoint Y → x ∈ f.smoothLocus := by
    intro x hx
    have := isRegularLocalRing_stalk_of_smooth (f ≫ q) x
    exact mem_smoothLocus_of_map_eq_genericPoint q f x hx
  let Z : Set X := (f.smoothLocus : Set X)ᶜ
  have hη : genericPoint Y ∉ closure (f '' Z) :=
    notMem_closure_image_of_notMem_image_genericPoint f.continuous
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

/-- **The relative dimension of a smooth map between irreducible varieties.** The relative
dimension is the difference of the absolute dimensions. The source and target need not be
 separated or quasi-compact. -/
theorem smoothOfRelativeDimension_of_smooth_comp_toField {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y] (q : Y ⟶ Spec (.of k))
    [Smooth q] (f : X ⟶ Y) [Smooth f] {m n : ℕ}
    (hX : topologicalKrullDim X = m) (hY : topologicalKrullDim Y = n) :
    n ≤ m ∧ SmoothOfRelativeDimension (m - n) f := by
  have : SmoothOfRelativeDimension n q := smoothOfRelativeDimension_of_topologicalKrullDim_eq q hY
  have localDim (x : X) :
      ∃ (V : X.Opens) (d : ℕ), x ∈ V ∧ d + n = m ∧
        SmoothOfRelativeDimension d (V.ι ≫ f) := by
    obtain ⟨V, d, hx, hV⟩ := f.exists_smoothOfRelativeDimension_ι_comp_of_smooth x
    have : Nonempty V := ⟨⟨x, hx⟩⟩
    have hcomp : SmoothOfRelativeDimension (d + n) ((V.ι ≫ f) ≫ q) := inferInstance
    have hdim : topologicalKrullDim V = topologicalKrullDim X :=
      topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (f ≫ q)
        V.ι.isOpenEmbedding
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension ((V.ι ≫ f) ≫ q) (n := d + n),
      hX] at hdim
    exact ⟨V, d, hx, by exact_mod_cast hdim, hV⟩
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨_, d, -, hdim, -⟩ := localDim x
  refine ⟨by omega, IsZariskiLocalAtSource.of_forall_exists_ι_comp fun y ↦ ?_⟩
  obtain ⟨V, e, hy, he, hV⟩ := localDim y
  obtain rfl : e = m - n := by omega
  exact ⟨V, hy, hV⟩

/-- The original residue-field fibre of a morphism over a point of an open where the morphism
is smooth of relative dimension `d` is smooth of relative dimension `d`. -/
theorem smoothOfRelativeDimension_fiberToSpecResidueField_of_restrict {X Y : Scheme.{u}}
    (f : X ⟶ Y) (U : Y.Opens) {d : ℕ} [SmoothOfRelativeDimension d (f ∣_ U)]
    {y : Y} (hy : y ∈ U) : SmoothOfRelativeDimension d (f.fiberToSpecResidueField y) := by
  let y' : U.toScheme := ⟨y, hy⟩
  let hU := (isPullback_morphismRestrict f U).flip
  let g := hU.toCommSq.fiberBaseChangeMap y'
  have : IsIso (U.ι.residueFieldMap y') := inferInstance
  have hbase : IsIso (Spec.map (U.ι.residueFieldMap y')) :=
    inferInstanceAs (IsIso (Scheme.Spec.map (U.ι.residueFieldMap y').op))
  have : IsIso g := by
    dsimp only [g]
    rw [CommSq.fiberBaseChangeMap_def]
    delta Scheme.Hom.fiber
    exact (isPullback_fiberToSpecResidueField_of_isPullback hU y').isIso_fst_of_isIso hbase
  change SmoothOfRelativeDimension d (f.fiberToSpecResidueField (U.ι y'))
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension d)
    g _).mp ?_
  dsimp only [g]
  rw [hU.toCommSq.fiberBaseChangeMap_comp_fiberToSpecResidueField]
  have : SmoothOfRelativeDimension d ((f ∣_ U).fiberToSpecResidueField y') :=
    inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd (f ∣_ U)
      (U.toScheme.fromSpecResidueField y')))
  have : SmoothOfRelativeDimension 0 (Spec.map (U.ι.residueFieldMap y')) := inferInstance
  simpa only [Nat.add_zero] using
    (inferInstance : SmoothOfRelativeDimension (d + 0)
      ((f ∣_ U).fiberToSpecResidueField y' ≫ Spec.map (U.ι.residueFieldMap y')))

/-- The absolute dimension of an integral scheme locally of finite type over a field is finite. -/
private theorem exists_topologicalKrullDim_eq_natCast {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] (q : X ⟶ Spec (.of k)) [LocallyOfFiniteType q] :
    ∃ n : ℕ, topologicalKrullDim X = n := by
  let : X.Over (Spec (.of k)) := ⟨q⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := ‹LocallyOfFiniteType q›
  exact ⟨_, topologicalKrullDim_eq_toNat_trdeg_functionField k⟩

/-- **Generic smoothness with expected-dimensional fibres.** A dominant map over a field of
characteristic zero from an irreducible smooth Noetherian scheme to an integral scheme locally
of finite type is smooth over a dense base open. The restricted map and each original fibre over
that open are smooth of relative dimension `d`, where `d + dim Y = dim X`. The original fibres
are nonempty and every irreducible component has dimension `d`. -/
theorem exists_dense_smoothOfRelativeDimension_restrict_of_smooth_comp {k : Type u}
    [Field k] [CharZero k] {X Y : Scheme.{u}} [IrreducibleSpace X] [NoetherianSpace X]
    [IsIntegral Y] (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] (f : X ⟶ Y)
    [IsDominant f] [Smooth (f ≫ q)] :
    ∃ (d : ℕ) (U : Y.Opens), Dense (U : Set Y) ∧ U ≤ q.smoothLocus ∧
      (d : WithBot ℕ∞) + topologicalKrullDim Y = topologicalKrullDim X ∧
      SmoothOfRelativeDimension d (f ∣_ U) ∧
      ∀ y ∈ U, Nonempty (f.fiber y) ∧ SmoothOfRelativeDimension d (f.fiberToSpecResidueField y) ∧
        IsPureDimensional d (f.fiber y) := by
  obtain ⟨U, hU, hUq, hf⟩ := exists_dense_smooth_restrict_of_smooth_comp q f
  obtain ⟨y, hy⟩ := hU.nonempty
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  have : Nonempty (f ⁻¹ᵁ U).toScheme := inferInstanceAs (Nonempty (f ⁻¹ᵁ U))
  have : Smooth (U.ι ≫ q) := (q.smooth_ι_comp_iff_le_smoothLocus U).mpr hUq
  have : IsIntegral X := (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr
    ⟨inferInstance, (f ≫ q).isReduced_of_smooth⟩
  obtain ⟨m, hm⟩ := exists_topologicalKrullDim_eq_natCast (f ≫ q)
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_natCast q
  have hX' : topologicalKrullDim (f ⁻¹ᵁ U).toScheme = m :=
    (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (f ≫ q)
      (f ⁻¹ᵁ U).ι.isOpenEmbedding).trans hm
  have hY' : topologicalKrullDim U.toScheme = n :=
    (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType q
      U.ι.isOpenEmbedding).trans hn
  obtain ⟨hle, hrel⟩ := smoothOfRelativeDimension_of_smooth_comp_toField (U.ι ≫ q)
    (f ∣_ U) hX' hY'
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
    have hF := smoothOfRelativeDimension_fiberToSpecResidueField_of_restrict f V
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
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (q : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType q] (f : X ⟶ Y) [LocallyOfFiniteType (f ≫ q)] [IsDominant f] :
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
    exact ⟨mem_smoothLocus_of_map_eq_genericPoint q f (genericPoint X) hxY,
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
  obtain ⟨m, hm⟩ := exists_topologicalKrullDim_eq_natCast (f ≫ q)
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_natCast q
  have hX' : topologicalKrullDim U.toScheme = m :=
    (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (f ≫ q)
      U.ι.isOpenEmbedding).trans hm
  have hY' : topologicalKrullDim V.toScheme = n :=
    (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType q
      V.ι.isOpenEmbedding).trans hn
  obtain ⟨hle, hrel⟩ := smoothOfRelativeDimension_of_smooth_comp_toField (V.ι ≫ q) g hX' hY'
  have hrel' : SmoothOfRelativeDimension (m - n) (U.ι ≫ f) := by
    rw [← hg]
    simpa only [Nat.add_zero] using
      (inferInstance : SmoothOfRelativeDimension ((m - n) + 0) (g ≫ V.ι))
  refine ⟨m - n, U, U.isOpen.dense ⟨genericPoint X, hx⟩, inf_le_right, ?_, hrel', ?_⟩
  · rw [hm, hn, ← Nat.cast_add, Nat.sub_add_cancel hle]
  · rw [← Category.assoc, ← hg, Category.assoc]
    infer_instance

end TauCeti.AlgebraicGeometry
