/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

/-!
# Local dimension of a fibre

For a morphism of schemes `f : X ⟶ Y`, `f.fiberDimAt x` measures the dimension of the
scheme-theoretic fibre at the point `f.asFiber x`. At any point of a fibre, the local dimension
is the value of `f.fiberDimAt` at its image in `X`. Thus `RelativeDimensionLE d f` holds
exactly when every value of `f.fiberDimAt` is at most `d`. The comparison with the subspace
`f ⁻¹' {f x}` allows the dimension to be computed on compatible open charts of both schemes.
A locally quasi-finite morphism has discrete fibres, so its local fibre dimension is zero
and postcomposing with it preserves local fibre dimension. For `f ≫ g` at `x` it is enough that
`f x` is isolated in its fibre of `g`, as when `g` is locally of finite type and quasi-finite there.

For morphisms locally of finite type, `CategoryTheory.IsPullback.fiberDimAt_eq` identifies
local fibre dimensions before and after arbitrary base change.

When `f` is locally of finite type, `f.fiberDimAt x` is a natural number
(`AlgebraicGeometry.Scheme.Hom.exists_fiberDimAt_eq_natCast`), equal to `d` if `f` has pure relative
dimension `d` near `x`. The fibres of `f` are then locally Noetherian. Thus `f.fiberDimAt x = 0`
exactly when `f.asFiber x` is isolated in its fibre. By Mathlib's
`Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber`, this zero locus is the open
quasi-finite locus of `f`. This gives the zero case of upper semicontinuity of fibre dimension
([Stacks Project, Tag 02FZ](https://stacks.math.columbia.edu/tag/02FZ)).
-/

public section

open CategoryTheory TauCeti

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}}

/-- The local Krull dimension of the scheme-theoretic fibre of `f` at `x`. -/
noncomputable def fiberDimAt (f : X ⟶ Y) (x : X) : WithBot ℕ∞ :=
  topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x)

/-- Compute local fibre dimension at the canonical point of the scheme-theoretic fibre. -/
theorem fiberDimAt_def (f : X ⟶ Y) (x : X) :
    f.fiberDimAt x = topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) :=
  (rfl)

/-- The local dimension at any point of a fibre is the local fibre dimension at its image
in the source. -/
theorem topologicalKrullDimAt_fiber (f : X ⟶ Y) (y : Y) (p : f.fiber y) :
    topologicalKrullDimAt (f.fiber y) p = f.fiberDimAt (f.fiberι y p) := by
  obtain ⟨⟨x, hxy⟩, rfl⟩ := (f.fiberHomeo y).symm.surjective p
  obtain rfl : f x = y := hxy
  rw [fiberι_fiberHomeo_symm, fiberDimAt_def, asFiber]

/-- The fibre through a point has nonnegative local dimension there. -/
@[simp]
theorem fiberDimAt_nonneg (f : X ⟶ Y) (x : X) : 0 ≤ f.fiberDimAt x := by
  simp only [fiberDimAt_def, topologicalKrullDimAt_nonneg]

/-- A locally quasi-finite morphism has local fibre dimension zero at every point. -/
@[simp]
theorem fiberDimAt_eq_zero_of_locallyQuasiFinite (f : X ⟶ Y) [LocallyQuasiFinite f] (x : X) :
    f.fiberDimAt x = 0 := by
  rw [fiberDimAt_def]
  exact topologicalKrullDimAt_eq_zero_of_isOpen_singleton (isOpen_discrete _)

/-- Local fibre dimension can equally be computed in the set-theoretic fibre. -/
theorem fiberDimAt_eq_topologicalKrullDimAt_preimage (f : X ⟶ Y) (x : X) :
    f.fiberDimAt x = topologicalKrullDimAt (f ⁻¹' {f x}) ⟨x, rfl⟩ := by
  rw [topologicalKrullDimAt_of_isHomeomorph _ (f.fiberHomeo (f x)).symm.isHomeomorph,
    topologicalKrullDimAt_fiber, fiberι_fiberHomeo_symm]

/-- If the target of `f` has only one point, for instance if it is the spectrum of a field, the
local fibre dimension of `f` at `x` is the local dimension of the source at `x`. -/
theorem fiberDimAt_eq_topologicalKrullDimAt_of_subsingleton [Subsingleton Y] (f : X ⟶ Y) (x : X) :
    f.fiberDimAt x = topologicalKrullDimAt X x := by
  have huniv : f ⁻¹' {f x} = Set.univ := Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
  have h : IsOpen (f ⁻¹' {f x}) := huniv ▸ isOpen_univ
  rw [fiberDimAt_eq_topologicalKrullDimAt_preimage]
  exact h.isOpenEmbedding_subtypeVal.topologicalKrullDimAt_eq ⟨x, rfl⟩

/-- Precomposition by a morphism inducing an open embedding on points preserves local fibre
dimension. -/
theorem fiberDimAt_comp_of_isOpenEmbedding (i : Z ⟶ X) (hi : Topology.IsOpenEmbedding i)
    (f : X ⟶ Y) (z : Z) :
    (i ≫ f).fiberDimAt z = f.fiberDimAt (i z) := by
  simp only [fiberDimAt_eq_topologicalKrullDimAt_preimage, comp_base, TopCat.coe_comp,
    Function.comp_apply, Set.preimage_comp]
  exact ((hi.restrictPreimage (f ⁻¹' {f (i z)})).topologicalKrullDimAt_eq
    ⟨z, rfl⟩).trans (congrArg _ (Set.restrictPreimage_mk _ _))

/-- Precomposition by an open immersion preserves local fibre dimension. -/
@[simp]
theorem fiberDimAt_comp_of_isOpenImmersion (i : Z ⟶ X) [IsOpenImmersion i] (f : X ⟶ Y) (z : Z) :
    (i ≫ f).fiberDimAt z = f.fiberDimAt (i z) :=
  fiberDimAt_comp_of_isOpenEmbedding i i.isOpenEmbedding f z

/-- Postcomposition preserves local fibre dimension at `x` if `f x` is isolated in the
intersection of the fibre of `g` through it with the image of `f`. -/
theorem fiberDimAt_comp_of_isOpen_inter_eq_singleton (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (h : ∃ U : Set Y, IsOpen U ∧ U ∩ (g ⁻¹' {g (f x)} ∩ Set.range f) = {f x}) :
    (f ≫ g).fiberDimAt x = f.fiberDimAt x := by
  simp only [fiberDimAt_eq_topologicalKrullDimAt_preimage, comp_base, TopCat.coe_comp,
    Function.comp_apply, Set.preimage_comp]
  have hsub : f ⁻¹' {f x} ⊆ f ⁻¹' (g ⁻¹' {g (f x)}) :=
    Set.preimage_mono (Set.singleton_subset_iff.mpr rfl)
  -- An open set isolating f x cuts out the fibre of f inside the composite fibre.
  refine ((Topology.IsOpenEmbedding.inclusion hsub ?_).topologicalKrullDimAt_eq ⟨x, rfl⟩).symm
  obtain ⟨U, hU, he⟩ := h
  rw [← he, Set.preimage_inter, Set.preimage_inter_range, Subtype.preimage_coe_inter_self]
  exact (hU.preimage f.continuous).preimage continuous_subtypeVal

/-- Postcomposing with a morphism locally of finite type that is quasi-finite at `f x` preserves
local fibre dimension at `x`. -/
theorem fiberDimAt_comp_of_quasiFiniteAt (f : X ⟶ Y) (g : Y ⟶ Z) [LocallyOfFiniteType g]
    (x : X) (hg : g.QuasiFiniteAt (f x)) : (f ≫ g).fiberDimAt x = f.fiberDimAt x := by
  apply f.fiberDimAt_comp_of_isOpen_inter_eq_singleton g x
  obtain ⟨U, hU, he⟩ := (g.fiberι (g (f x))).isEmbedding.isInducing.image_eq_isOpen_inter_range
    (g.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp hg)
  rw [Set.image_singleton, fiberι_asFiber, range_fiberι] at he
  refine ⟨U, hU, ?_⟩
  rw [← Set.inter_assoc, ← he, Set.singleton_inter_of_mem (Set.mem_range_self x)]

/-- Postcomposing with a locally quasi-finite morphism preserves local fibre dimension. -/
@[simp]
theorem fiberDimAt_comp_of_locallyQuasiFinite (f : X ⟶ Y) (g : Y ⟶ Z) [LocallyQuasiFinite g]
    (x : X) : (f ≫ g).fiberDimAt x = f.fiberDimAt x :=
  f.fiberDimAt_comp_of_isOpen_inter_eq_singleton g x <|
    isOpen_inter_eq_singleton_of_mem_discrete
      ((g.isDiscrete_preimage_singleton _).mono Set.inter_subset_left) ⟨rfl, Set.mem_range_self x⟩

/-- Postcomposing `f` with a morphism injective on the image of `f` preserves local fibre
dimension. -/
theorem fiberDimAt_comp_of_injOn (f : X ⟶ Y) (g : Y ⟶ Z) (hg : Set.InjOn g (Set.range f))
    (x : X) : (f ≫ g).fiberDimAt x = f.fiberDimAt x := by
  refine f.fiberDimAt_comp_of_isOpen_inter_eq_singleton g x ⟨Set.univ, isOpen_univ, ?_⟩
  rw [Set.univ_inter]
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨⟨rfl, Set.mem_range_self x⟩,
    fun _ hy ↦ hg hy.2 (Set.mem_range_self x) hy.1⟩

/-- Local fibre dimension is unchanged on a pair of compatible open charts. -/
@[simp]
theorem fiberDimAt_resLE (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) :
    (f.resLE U V e).fiberDimAt = fun x ↦ f.fiberDimAt x.val := by
  funext x
  rw [← fiberDimAt_comp_of_locallyQuasiFinite _ U.ι, resLE_comp_ι, ← V.ι_apply x]
  exact fiberDimAt_comp_of_isOpenImmersion V.ι f x

/-- Restricting a morphism over an open subset of the target preserves local fibre dimension. -/
@[simp↓] -- Apply before comp_base rewrites the preimage defining the source of a restriction.
theorem fiberDimAt_morphismRestrict (f : X ⟶ Y) (U : Y.Opens) :
    (f ∣_ U).fiberDimAt = fun x ↦ f.fiberDimAt x.val := by
  rw [← resLE_eq_morphismRestrict, fiberDimAt_resLE]

/-- For a morphism locally of finite type, the fibre has local dimension zero at a point
exactly when the morphism is quasi-finite there. -/
theorem fiberDimAt_eq_zero_iff_quasiFiniteAt (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) :
    f.fiberDimAt x = 0 ↔ f.QuasiFiniteAt x := by
  have : IsLocallyNoetherian (f.fiber (f x)) :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField (f x))
  rw [fiberDimAt_def, TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_zero_iff_isOpen_singleton,
    quasiFiniteAt_iff_isOpen_singleton_asFiber]

/-- For a morphism locally of finite type the locus of local fibre dimension at most zero
is open. -/
theorem isOpen_setOf_fiberDimAt_le_zero (f : X ⟶ Y) [LocallyOfFiniteType f] :
    IsOpen {x | f.fiberDimAt x ≤ 0} := by
  simpa [← f.fiberDimAt_eq_zero_iff_quasiFiniteAt, le_antisymm_iff] using f.isOpen_quasiFiniteAt

/-- The local fibre dimension of a morphism locally of finite type and of pure relative dimension
`d` is `d` at every point. -/
theorem fiberDimAt_eq_of_pureRelativeDimension (d : ℕ) (f : X ⟶ Y) [LocallyOfFiniteType f]
    [TauCeti.AlgebraicGeometry.PureRelativeDimension d f] (x : X) : f.fiberDimAt x = d := by
  let _ : (f.fiber (f x)).Over (Spec (.of (Y.residueField (f x)))) :=
    ⟨f.fiberToSpecResidueField (f x)⟩
  have : LocallyOfFiniteType (f.fiber (f x) ↘ Spec (.of (Y.residueField (f x)))) :=
    f.locallyOfFiniteType_fiberToSpecResidueField (f x)
  rw [fiberDimAt_def]
  exact TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional
    (Y.residueField (f x))
    (TauCeti.AlgebraicGeometry.PureRelativeDimension.isPureDimensional_fiber f (f x)) _

/-- If `f` is locally of finite type and of pure relative dimension `d` on an open neighbourhood of
`x`, then its local fibre dimension at `x` is `d`. -/
theorem fiberDimAt_eq_of_pureRelativeDimension_ι_comp {d : ℕ} (f : X ⟶ Y) {V : X.Opens}
    [LocallyOfFiniteType (V.ι ≫ f)] [TauCeti.AlgebraicGeometry.PureRelativeDimension d (V.ι ≫ f)]
    {x : X} (hx : x ∈ V) : f.fiberDimAt x = d :=
  (fiberDimAt_comp_of_isOpenImmersion V.ι f ⟨x, hx⟩).symm.trans
    ((V.ι ≫ f).fiberDimAt_eq_of_pureRelativeDimension d _)

/-- A nonempty fibre of a morphism locally of finite type and of pure relative dimension `d` has
dimension `d`. -/
theorem topologicalKrullDim_fiber_eq_of_pureRelativeDimension (d : ℕ) (f : X ⟶ Y)
    [LocallyOfFiniteType f] [TauCeti.AlgebraicGeometry.PureRelativeDimension d f] (y : Y)
    [Nonempty (f.fiber y)] : topologicalKrullDim (f.fiber y) = d := by
  rw [iSup_topologicalKrullDimAt]
  simp_rw [f.topologicalKrullDimAt_fiber y, f.fiberDimAt_eq_of_pureRelativeDimension d]
  exact ciSup_const

/-- The local fibre dimension of a morphism locally of finite type is a natural number. -/
theorem exists_fiberDimAt_eq_natCast (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) :
    ∃ n : ℕ, f.fiberDimAt x = n := by
  -- An affine open neighbourhood of the point in its fibre has finite dimension.
  obtain ⟨(U : (f.fiber (f x)).Opens), hU, hxU, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (f.fiber (f x)).isBasis_affineOpens
      (U := ⊤) (x := f.asFiber x) (by simp)
  have hU : IsAffineOpen U := hU
  have : IsAffine U := hU
  have hfin : topologicalKrullDim U ≠ ⊤ :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType
      (K := Y.residueField (f x)) (U.ι ≫ f.fiberToSpecResidueField (f x))
  have hle : f.fiberDimAt x ≤ topologicalKrullDim U := by
    rw [fiberDimAt_def]
    exact topologicalKrullDimAt_le_of_isOpen U.isOpen hxU
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1
    (WithBot.bot_lt_coe (0 : ℕ∞) |>.trans_le (f.fiberDimAt_nonneg x)).ne'
  have hd' : d ≠ ⊤ := by
    rintro rfl
    exact ne_top_of_le_ne_top hfin hle hd.symm
  lift d to ℕ using hd'
  exact ⟨d, hd.symm⟩

end AlgebraicGeometry.Scheme.Hom

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

/-- A morphism has relative dimension at most `d` exactly when its local fibre dimension
is at most `d` at every point of the source. -/
theorem relativeDimensionLE_iff_forall_fiberDimAt_le {d : ℕ} {X Y : Scheme.{u}} (f : X ⟶ Y) :
    RelativeDimensionLE d f ↔ ∀ x, f.fiberDimAt x ≤ d := by
  constructor
  · intro h x
    rw [f.fiberDimAt_def]
    exact (topologicalKrullDimAt_le _).trans (h.topologicalKrullDim_fiber_le _)
  · refine fun h ↦ ⟨fun y ↦ ?_⟩
    rw [iSup_topologicalKrullDimAt]
    exact iSup_le fun p ↦ (f.topologicalKrullDimAt_fiber y p).trans_le (h _)

/-- Local fibre dimension of a morphism locally of finite type is invariant under arbitrary
base change at every point of the pullback
([Stacks Project, Tag 02FY](https://stacks.math.columbia.edu/tag/02FY)). -/
theorem _root_.CategoryTheory.IsPullback.fiberDimAt_eq {P X Y Z : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) [LocallyOfFiniteType f] (p : P) :
    snd.fiberDimAt p = f.fiberDimAt (fst p) := by
  let y := snd p
  let := (g.residueFieldMap y).hom.toAlgebra
  rw [snd.fiberDimAt_def, IsPullback.topologicalKrullDimAt_eq_of_field
    (K := Z.residueField (g y)) (L := Y.residueField y)
    (h.isPullback_fiberBaseChangeMap y), f.topologicalKrullDimAt_fiber,
    CommSq.fiberι_fiberBaseChangeMap_apply, snd.fiberι_asFiber]

end TauCeti.AlgebraicGeometry
