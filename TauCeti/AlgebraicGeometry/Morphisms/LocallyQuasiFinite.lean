/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Taylor Dupuy, Thomas Tucker, Zhuoran Wang,
  Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.RingTheory.Unramified.LocalStructure
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.QuasiFinite.Height

import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Locally quasi-finite morphisms

Formal unramifiedness together with local finite type implies local quasi-finiteness. A proper
morphism is quasi-finite at every point lying over an affine open whose inverse image is affine,
since its restriction there is proper and affine, hence finite.

A locally quasi-finite morphism is strictly monotone for the specialization order on points
(`x ≤ y` when `y` generizes `x`): it preserves specializations because it is continuous, and two
distinct points of one fibre never specialize to each other because the fibres are discrete. This
is incomparability for quasi-finite morphisms. Consequently the codimension of a point is at most
the codimension of its image, and the dimension of the source is at most that of the target.

A locally quasi-finite morphism `π : V ⟶ Spec R` from an integral affine scheme maps every proper
closed subset of `V` into the zero locus of a single nonzero element of `R`. Étale morphisms are
locally quasi-finite, so this applies to an étale chart `V ⟶ 𝔸ⁿ`: the boundary of a dense open
of the chart is mapped into a hypersurface.

## Main results

* `AlgebraicGeometry.LocallyQuasiFinite.of_formallyUnramified`: a formally unramified morphism
  locally of finite type is locally quasi-finite.
* `AlgebraicGeometry.IsSeparated.of_locallyQuasiFinite_of_discreteTopology`: a locally quasi-finite
  morphism to a scheme with discrete underlying space is separated.
* `AlgebraicGeometry.Scheme.Hom.totallyDisconnectedSpace_of_locallyQuasiFinite`: the source of a
  locally quasi-finite morphism to a totally disconnected scheme is totally disconnected.
* `AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_of_isAffineOpen_preimage`: a proper morphism is
  quasi-finite at points lying over an affine open whose inverse image is affine.
* `AlgebraicGeometry.Scheme.Hom.QuasiFiniteAt.finite_residueField`: the residue field extension
  at a point where a morphism is quasi-finite is finite;
  `AlgebraicGeometry.Scheme.Hom.finite_residueField` is the instance for a locally
  quasi-finite morphism.
* `AlgebraicGeometry.Scheme.Hom.finite_functionFieldMap_of_locallyQuasiFinite`: `K(X)` is finite
  over `K(Y)` for a locally quasi-finite dominant morphism of irreducible schemes, if the local ring
  `K(Y)` is Artinian, for instance if `Y` is integral. It is enough that the morphism be
  quasi-finite at the generic point
  (`AlgebraicGeometry.Scheme.Hom.finite_functionFieldMap_of_quasiFiniteAt`).
* `AlgebraicGeometry.Scheme.Hom.strictMono`: a locally quasi-finite morphism
  is strictly monotone for the specialization order.
* `AlgebraicGeometry.Scheme.Hom.isClosed_singleton_of_locallyQuasiFinite`: a point over a closed
  point under a locally quasi-finite morphism is closed.
* `AlgebraicGeometry.Scheme.Hom.not_subsingleton_range_comp_of_locallyQuasiFinite`: a nontrivial
  irreducible scheme mapping injectively to the source of a locally quasi-finite morphism is not
  mapped to a single point.
* `AlgebraicGeometry.Scheme.Hom.coheight_le_coheight_apply`: under a locally quasi-finite morphism
  the coheight of a point is at most the coheight of its image.
* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_le`: the source of a locally quasi-finite
  morphism has dimension at most that of its target.
* `AlgebraicGeometry.Scheme.Hom.not_subsingleton_image_of_topologicalKrullDim_pos`: the
  scheme-theoretic image of a locally quasi-finite morphism from a scheme of positive dimension has
  more than one point.
* `AlgebraicGeometry.Scheme.Hom.isDominant_of_locallyQuasiFinite_of_topologicalKrullDim_le`:
  if the target is irreducible, its dimension is finite, and the source has dimension at
  least that of the target, the morphism is dominant.
* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_eq_of_isClosedMap_of_surjective`:
  a closed, surjective, locally quasi-finite morphism preserves dimension.
* `AlgebraicGeometry.Scheme.Hom.discreteTopology_fiber_of_topologicalKrullDim_le_zero`: a fibre
  of dimension at most zero of a morphism locally of finite type is discrete.
* `AlgebraicGeometry.Scheme.Hom.exists_ne_zero_image_subset_zeroLocus`: a locally quasi-finite
  morphism from an integral affine scheme to `Spec R` maps a proper closed subset into the zero
  locus of a nonzero element of `R`.
* `AlgebraicGeometry.Scheme.Hom.ringKrullDim_stalk_eq_of_quasiFiniteAt`: a dominant morphism of
  integral schemes, locally of finite type, which is quasi-finite at `x` with integrally closed
  local ring at `f x`, preserves the dimension of the local ring at `x`;
  `AlgebraicGeometry.Scheme.Hom.ringKrullDim_stalk_eq_of_locallyQuasiFinite` is the form for a
  locally quasi-finite morphism onto a normal scheme. Over a normal base the inequality between
  coheights becomes an equality; the ring-level input is
  `Ideal.height_eq_height_of_quasiFiniteAt`.
* `AlgebraicGeometry.Scheme.IsQuasiAffine.of_locallyQuasiFinite`: a quasi-compact scheme with a
  separated, locally quasi-finite morphism locally of finite type to an affine scheme is
  quasi-affine, by Zariski's main theorem.
* `isStableUnderBaseChange_locallyOfFiniteType_inf_locallyQuasiFinite` and
  `isMultiplicative_locallyOfFiniteType_inf_locallyQuasiFinite`: morphisms which are locally of
  finite type and locally quasi-finite are stable under base change and composition.
* `isStableUnderBaseChange_locallyOfFiniteType_inf_locallyQuasiFinite_inf_isSeparated` and
  `isZariskiLocalAtTarget_locallyOfFiniteType_inf_locallyQuasiFinite_inf_isSeparated`:
  separated morphisms which are locally of finite type and locally quasi-finite, locally
  quasi-finite in the sense of the Stacks Project, form a class of morphisms stable under base
  change and local on the target.

## References

* The Stacks Project, Tag 00PK (a quasi-finite ring map has finite residue field extensions).
* `AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_of_isAffineOpen_preimage` is adapted from
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/Morphisms/Finite.lean`.
* The strict monotonicity is a scheme form of `Pcf.height_eq_one_of_liesOver_heightOne` in
  T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  `9a20b3f351446d64e6015d704198bc71c7002008` (Apache-2.0), `lean/Pcf/Bounding/Divisors.lean`,
  whose incomparability step is proved there for integral extensions of rings.
* The dominance criterion generalizes the finite case from QPainleve (Apache-2.0),
  [`Morphisms/Finite.lean`](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Morphisms/Finite.lean).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- A proper morphism is quasi-finite over an affine open whose inverse image is affine. -/
theorem Scheme.Hom.quasiFiniteAt_of_isAffineOpen_preimage {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsProper f] {U : Y.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f ⁻¹ᵁ U)) {x : X} (hx : f x ∈ U) : f.QuasiFiniteAt x := by
  have : IsAffine U.toScheme := hU
  have : IsAffine (f ⁻¹ᵁ U).toScheme := hV
  have : IsFinite (f ∣_ U) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, isAffineHom_of_isAffine _⟩
  let z : (f ⁻¹ᵁ U).toScheme := ⟨x, hx⟩
  have h := (Scheme.Hom.quasiFiniteAt_comp_iff (g := U.ι)).mpr ((f ∣_ U).quasiFiniteAt z)
  rw [morphismRestrict_ι] at h
  exact (Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion
    (f := (f ⁻¹ᵁ U).ι) (g := f) (x := z)).mp h

/-- A formally unramified morphism that is locally of finite type is locally quasi-finite. -/
instance (priority := low) LocallyQuasiFinite.of_formallyUnramified {X Y : Scheme.{u}}
    (f : X ⟶ Y) [hform : FormallyUnramified f] [htype : LocallyOfFiniteType f] :
    LocallyQuasiFinite f := by
  rw [locallyQuasiFinite_iff]
  intro U hU V hV e
  have hform := hform.formallyUnramified_appLE hU hV e
  have htype := htype.finiteType_appLE hU hV e
  algebraize [(f.appLE U V e).hom]
  exact RingHom.quasiFinite_algebraMap.mpr inferInstance

/-- The source of a locally quasi-finite morphism to a totally disconnected scheme is totally
disconnected, since the fibres are discrete. -/
theorem Scheme.Hom.totallyDisconnectedSpace_of_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] [TotallyDisconnectedSpace Y] : TotallyDisconnectedSpace X :=
  .of_isTotallyDisconnected_preimage_singleton f.continuous fun y ↦
    (f.isDiscrete_preimage_singleton y).isTotallyDisconnected

/-- A locally quasi-finite morphism to a scheme with discrete underlying space, for instance to the
spectrum of a field, is separated: its source and the fibre product of two copies of the source are
discrete too. -/
theorem IsSeparated.of_locallyQuasiFinite_of_discreteTopology {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] [DiscreteTopology Y] : IsSeparated f := by
  have : DiscreteTopology ↥(pullback f f) := isDiscrete_univ_iff.mp
    ((pullback.fst f f ≫ f).isDiscrete_preimage (isDiscrete_univ_iff.mpr ‹_›))
  exact ⟨.of_isPreimmersion _ (isClosed_discrete _)⟩

/-- **Residue field extensions at a quasi-finite point are finite.** If `f` is quasi-finite at
`x`, then `κ(x)` is a finite extension of `κ(f x)`. Stacks, Lemma 00PK. The proof is adapted from
that of Mathlib's `Algebra.IsSeparable` instance for `f.residueFieldMap x` in
`Mathlib/AlgebraicGeometry/Morphisms/FormallyUnramified.lean`. -/
theorem Scheme.Hom.QuasiFiniteAt.finite_residueField {X Y : Scheme.{u}} {f : X ⟶ Y} {x : X}
    (hx : f.QuasiFiniteAt x) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    Module.Finite (Y.residueField (f x)) (X.residueField x) := by
  -- `κ(f x) ⟶ κ(x)` is the map of residue fields of the stalk map, a quasi-finite local
  -- homomorphism of local rings, so `IsLocalRing.ResidueField.finite_of_quasiFinite` applies.
  algebraize [(f.stalkMap x).hom]
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs <| IsLocalHom (f.stalkMap x).hom
  -- The scheme residue fields are the residue fields of the stalks, and the two algebra
  -- structures agree on the surjection from the stalk, as in Mathlib.
  suffices h : Module.Finite
      (IsLocalRing.ResidueField <| Y.presheaf.stalk (f x))
      (IsLocalRing.ResidueField <| X.presheaf.stalk x) by
    convert! h
    congr 1
    refine Algebra.algebra_ext _ _ fun r ↦ ?_
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    rfl
  have : Algebra.QuasiFinite (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
    rw [← RingHom.quasiFinite_algebraMap, RingHom.algebraMap_toAlgebra]
    exact hx
  infer_instance

/-- **Residue field extensions of a locally quasi-finite morphism are finite.** If `f` is locally
quasi-finite, then `κ(x)` is a finite extension of `κ(f x)` at every point `x`. Stacks,
Lemma 00PK. -/
instance Scheme.Hom.finite_residueField {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] (x : X) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    Module.Finite (Y.residueField (f x)) (X.residueField x) :=
  (f.quasiFiniteAt x).finite_residueField

/-- Let `f : X ⟶ Y` be a dominant morphism of irreducible schemes that is quasi-finite at the
generic point, and suppose that the local ring `K(Y)` of `Y` at its generic point is Artinian, for
instance that `Y` is integral or locally Noetherian. Then the pullback `f^* : K(Y) → K(X)` of germs
at the generic points is finite. -/
theorem Scheme.Hom.finite_functionFieldMap_of_quasiFiniteAt {X Y : Scheme.{u}} [IrreducibleSpace X]
    [IrreducibleSpace Y] [IsArtinianRing Y.functionField] (f : X ⟶ Y) [IsDominant f]
    (hf : f.QuasiFiniteAt (genericPoint X)) : f.functionFieldMap.hom.Finite := by
  have h : f.functionFieldMap.hom.QuasiFinite := by
    rw [← f.stalkCongr_hom_stalkMap_genericPoint, CommRingCat.hom_comp]
    exact RingHom.QuasiFinite.comp hf (.of_finite (.of_surjective _
      (ConcreteCategory.bijective_of_isIso _).2))
  let := f.functionFieldMap.hom.toAlgebra
  have : Algebra.QuasiFinite Y.functionField X.functionField :=
    RingHom.quasiFinite_algebraMap.mp (by rwa [RingHom.algebraMap_toAlgebra])
  have h' := RingHom.finite_algebraMap.mpr (Module.Finite.of_quasiFinite (R := Y.functionField)
    (S := X.functionField))
  rwa [RingHom.algebraMap_toAlgebra] at h'

/-- Let `f : X ⟶ Y` be a locally quasi-finite dominant morphism of irreducible schemes, for instance
a finite one, and suppose that the local ring `K(Y)` of `Y` at its generic point is Artinian, for
instance that `Y` is integral. Then the pullback `f^* : K(Y) → K(X)` of germs at the generic points
is finite. -/
theorem Scheme.Hom.finite_functionFieldMap_of_locallyQuasiFinite {X Y : Scheme.{u}}
    [IrreducibleSpace X] [IrreducibleSpace Y] [IsArtinianRing Y.functionField] (f : X ⟶ Y)
    [IsDominant f] [LocallyQuasiFinite f] : f.functionFieldMap.hom.Finite :=
  f.finite_functionFieldMap_of_quasiFiniteAt (f.quasiFiniteAt _)

/-- A quasi-compact scheme with a separated, locally quasi-finite morphism locally of finite type
to an affine scheme is quasi-affine (a consequence of Zariski's main theorem). -/
theorem Scheme.IsQuasiAffine.of_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine Y]
    [CompactSpace X] [IsSeparated f] [LocallyOfFiniteType f] [LocallyQuasiFinite f] :
    X.IsQuasiAffine := by
  -- By Zariski's main theorem `f` factors through an immersion into its normalization, which is
  -- affine because it is integral over the affine scheme `Y`.
  have : QuasiCompact f := quasiCompact_of_compactSpace f
  have : IsAffine f.normalization := isAffine_of_isAffineHom f.fromNormalization
  exact Scheme.IsQuasiAffine.of_isImmersion f.toNormalization

/-- A locally quasi-finite morphism is strictly monotone for the specialization order. -/
theorem Scheme.Hom.strictMono {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] : StrictMono f := by
  -- `f` preserves specializations, and two points of one fibre that specialize to each other are
  -- equal because the fibre is discrete.
  intro x y hxy
  have hle : f x ≤ f y := (le_iff_specializes.mp hxy.le).map f.continuous
  refine lt_of_le_not_ge hle fun hge ↦ hxy.not_ge ?_
  have hfxy : f x = f y :=
    (inseparable_iff_specializes_and.mpr ⟨le_iff_specializes.mp hge,
      le_iff_specializes.mp hle⟩).eq
  have hxy_eq : y = x :=
    (f.isDiscrete_preimage_singleton (f x)).eq_of_specializes (le_iff_specializes.mp hxy.le)
      hfxy.symm rfl
  exact hxy_eq ▸ le_rfl

/-- A point over a closed point under a locally quasi-finite morphism is closed. -/
theorem Scheme.Hom.isClosed_singleton_of_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] {x : X} (hfx : IsClosed ({f x} : Set Y)) : IsClosed ({x} : Set X) :=
  isClosed_of_subset_discrete_closed (Set.singleton_subset_iff.mpr (Set.mem_singleton (f x)))
    (f.isDiscrete_preimage_singleton (f x)) (hfx.preimage f.continuous)

/-- A nontrivial irreducible scheme mapping injectively to the source of a locally quasi-finite
morphism is not mapped to a single point of its target, since the fibres of a locally
quasi-finite morphism are discrete. -/
theorem Scheme.Hom.not_subsingleton_range_comp_of_locallyQuasiFinite {W Z C : Scheme.{u}}
    (r : W ⟶ Z) [LocallyQuasiFinite r] [IrreducibleSpace C] [Nontrivial C] (e : C ⟶ W)
    (he : Function.Injective e) : ¬ (Set.range (e ≫ r)).Subsingleton := by
  intro hsub
  obtain ⟨c₀⟩ : Nonempty C := inferInstance
  have hz : Set.range e ⊆ r ⁻¹' {r (e c₀)} := by
    rintro _ ⟨x, rfl⟩
    simpa using hsub ⟨x, rfl⟩ ⟨c₀, rfl⟩
  have hirr : IsPreirreducible (Set.range e) := Set.image_univ (f := e) ▸
    ((IrreducibleSpace.isIrreducible_univ C).image e e.continuous.continuousOn).isPreirreducible
  have hrange : (Set.range e).Subsingleton :=
    ((r.isDiscrete_preimage_singleton _).mono hz).subsingleton_of_isPreirreducible hirr
  obtain ⟨a, b, hab⟩ := exists_pair_ne C
  exact hab (he (hrange ⟨a, rfl⟩ ⟨b, rfl⟩))

/-- Under a locally quasi-finite morphism the coheight of a point is at most the coheight of its
image. -/
theorem Scheme.Hom.coheight_le_coheight_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] (x : X) : Order.coheight x ≤ Order.coheight (f x) :=
  Order.coheight_le_coheight_apply_of_strictMono _ f.strictMono x

/-- The source of a locally quasi-finite morphism has dimension at most that of its target: the
dimension of a scheme is the supremum of the coheights of its points. -/
theorem Scheme.Hom.topologicalKrullDim_le {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight, TauCeti.topologicalKrullDim_eq_iSup_coheight]
  exact iSup_le fun x ↦ (WithBot.coe_le_coe.mpr (f.coheight_le_coheight_apply x)).trans
    (le_iSup (fun y : Y ↦ (Order.coheight y : WithBot ℕ∞)) (f x))

/-- The scheme-theoretic image of a locally quasi-finite morphism `f : X ⟶ Y` from a scheme `X`
of positive dimension has more than one point. -/
theorem Scheme.Hom.not_subsingleton_image_of_topologicalKrullDim_pos {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyQuasiFinite f] (hX : 0 < topologicalKrullDim X) :
    ¬ Subsingleton f.image := by
  have : LocallyQuasiFinite (f.toImage ≫ f.imageι) := by rwa [f.toImage_imageι]
  have := LocallyQuasiFinite.of_comp f.toImage f.imageι
  exact not_subsingleton_iff_nontrivial.mpr
    (TauCeti.nontrivial_of_topologicalKrullDim_pos (hX.trans_le f.toImage.topologicalKrullDim_le))

/-- A locally quasi-finite morphism to an irreducible scheme of finite Krull dimension is
dominant if the source has Krull dimension at least that of the target. -/
theorem Scheme.Hom.isDominant_of_locallyQuasiFinite_of_topologicalKrullDim_le
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] [IrreducibleSpace Y]
    (hY : topologicalKrullDim Y ≠ ⊤) (hXY : topologicalKrullDim Y ≤ topologicalKrullDim X) :
    IsDominant f := by
  let Z := closure (Set.range f)
  let g : X → Z := fun x ↦ ⟨f x, subset_closure (Set.mem_range_self x)⟩
  -- The factorization through the closure is still strict on specialization chains.
  have hg : StrictMono g := fun _ _ h ↦ f.strictMono h
  have hdim : topologicalKrullDim X ≤ topologicalKrullDim Z := calc
    topologicalKrullDim X = Order.krullDim X := by
      rw [TauCeti.topologicalKrullDim_eq_iSup_coheight, Order.krullDim_eq_iSup_coheight]
    _ ≤ Order.krullDim Z := Order.krullDim_le_of_strictMono g hg
    _ ≤ topologicalKrullDim Z := by
      rw [← specializationPreorder_subtype]
      exact TauCeti.krullDim_le_topologicalKrullDim Z
  refine ⟨denseRange_iff_closure_range.mpr ?_⟩
  by_contra hproper
  exact (hXY.trans hdim).not_gt (isClosed_closure.topologicalKrullDim_lt hproper
    (ne_top_of_le_ne_top hY (topologicalKrullDim_subspace_le Y _)))

/-- A closed, surjective, locally quasi-finite morphism preserves Krull dimension.
The two inequalities use incomparability of its fibers and lifting of specialization chains.
Flatness is not required. -/
theorem Scheme.Hom.topologicalKrullDim_eq_of_isClosedMap_of_surjective
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] [Surjective f]
    (hf : IsClosedMap f) : topologicalKrullDim X = topologicalKrullDim Y :=
  le_antisymm f.topologicalKrullDim_le
    (hf.specializingMap.topologicalKrullDim_le_of_surjective f.surjective)

/-- A fibre of dimension at most zero of a morphism locally of finite type is discrete. -/
theorem Scheme.Hom.discreteTopology_fiber_of_topologicalKrullDim_le_zero {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] (y : Y) (h : topologicalKrullDim (f.fiber y) ≤ 0) :
    DiscreteTopology (f.fiber y) := by
  -- The fibre map is by definition the second projection of the pullback of `f` along
  -- `Spec κ(y) ⟶ Y`, so it is locally of finite type by base change.
  have : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd _ _))
  have : IsLocallyNoetherian (f.fiber y) :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField y)
  have : IsLocallyArtinian (f.fiber y) := .of_topologicalKrullDim_le_zero h
  infer_instance

/-- **Quasi-finite morphisms over a normal base preserve the dimension of local rings.** Let
`f : X ⟶ Y` be a dominant morphism of integral schemes, locally of finite type. If `f` is
quasi-finite at `x` and the local ring of `Y` at `f x` is integrally closed, then the local rings
at `x` and at `f x` have the same dimension. -/
theorem Scheme.Hom.ringKrullDim_stalk_eq_of_quasiFiniteAt {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsDominant f] [LocallyOfFiniteType f] {x : X}
    (hx : f.QuasiFiniteAt x) [IsIntegrallyClosed (Y.presheaf.stalk (f x))] :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) := by
  -- Choose affine opens `U ∋ f x` and `V ∋ x` with `V ⊆ f⁻¹ U`. The two local rings are the
  -- localizations of `Γ(Y, U) ⟶ Γ(X, V)` at the primes of `f x` and `x`, and the ring-level
  -- `Ideal.height_eq_height_of_quasiFiniteAt` compares their heights.
  obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (U := ⊤) (x := f x) trivial
  obtain ⟨V, hV, hxV, e⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (U := f ⁻¹ᵁ U) (x := x) hxU
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hft := LocallyOfFiniteType.finiteType_appLE (f := f) hU hV e
  have hqf := hx.quasiFiniteAt hV hU e hxV
  algebraize [(f.appLE U V e).hom]
  have : FaithfulSMul Γ(Y, U) Γ(X, V) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (f.appLE_injective_of_isDominant U V e)
  set q := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have hq : q.under Γ(Y, U) = (hU.primeIdealOf ⟨f x, e hxV⟩).asIdeal :=
    congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV e hxV)
  have : q.LiesOver (hU.primeIdealOf ⟨f x, e hxV⟩).asIdeal := ⟨hq.symm⟩
  let := X.presheaf.algebra_section_stalk ⟨x, hxV⟩
  let := Y.presheaf.algebra_section_stalk ⟨f x, e hxV⟩
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  have := hU.isLocalization_stalk ⟨f x, e hxV⟩
  have : IsIntegrallyClosed (Localization.AtPrime (hU.primeIdealOf ⟨f x, e hxV⟩).asIdeal) :=
    .of_equiv (IsLocalization.algEquiv (hU.primeIdealOf ⟨f x, e hxV⟩).asIdeal.primeCompl
      (Y.presheaf.stalk (f x)) _).toRingEquiv
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q,
    IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf ⟨f x, e hxV⟩).asIdeal,
    Ideal.height_eq_height_of_quasiFiniteAt (hU.primeIdealOf ⟨f x, e hxV⟩).asIdeal q]

/-- A locally quasi-finite dominant morphism `f : X ⟶ Y`, locally of finite type, from an integral
scheme onto a normal scheme preserves the dimension of every local ring:
`dim 𝒪_{X,x} = dim 𝒪_{Y,f x}` for all `x`. Normality of `X` is not needed, and `Y` is integral
for free, being reduced and the dominant image of an irreducible scheme. -/
theorem Scheme.Hom.ringKrullDim_stalk_eq_of_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsDominant f] [LocallyOfFiniteType f] [LocallyQuasiFinite f]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Y] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) := by
  -- `Y` is reduced, being normal, and irreducible, being the dominant image of `X`.
  have := f.irreducibleSpace_of_isDominant
  have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  exact f.ringKrullDim_stalk_eq_of_quasiFiniteAt (f.quasiFiniteAt x)

/-- **Proper closed subsets map into the zero locus of a nonzero element.** Let `π : V ⟶ Spec R`
be a locally quasi-finite morphism from an integral affine scheme, for instance an étale morphism
to an affine space. Then every closed subset `Z ≠ V` is mapped into the zero locus `V(h)` of some
nonzero `h : R`. When `R` is a domain, such as `MvPolynomial (Fin m) k`, `V(h)` is a hypersurface.
The element `h` need not generate the ideal of the closure of `π '' Z`. -/
theorem Scheme.Hom.exists_ne_zero_image_subset_zeroLocus {R : Type u} [CommRing R]
    {V : Scheme.{u}} [IsIntegral V] [IsAffine V] (π : V ⟶ Spec (.of R)) [LocallyQuasiFinite π]
    {Z : Set V} (hZ : IsClosed Z) (hZV : Z ≠ Set.univ) :
    ∃ h : R, h ≠ 0 ∧ π '' Z ⊆ PrimeSpectrum.zeroLocus {h} := by
  -- Write `π` as `Spec` of `φ : R ⟶ Γ(V, ⊤)` up to the isomorphism `V ≅ Spec Γ(V, ⊤)`.
  set φ : CommRingCat.of R ⟶ Γ(V, ⊤) := (Scheme.ΓSpecIso _).inv ≫ π.appTop
  have hπ : V.isoSpec.inv ≫ π = Spec.map φ := by
    rw [Iso.inv_comp_eq, Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc]
    simp [Scheme.isoSpec_hom]
  have : LocallyQuasiFinite (Spec.map φ) := hπ ▸ inferInstance
  have hφ : φ.hom.QuasiFinite := HasRingHomProperty.Spec_iff.mp this
  algebraize [φ.hom]
  -- The image `Z'` of `Z` in `Spec Γ(V, ⊤)` is a proper closed subset, so its vanishing ideal is
  -- nonzero.
  set Z' : Set (Spec Γ(V, ⊤)) := V.isoSpec.inv ⁻¹' Z
  have hmem (v : V) : V.isoSpec.hom v ∈ Z' ↔ v ∈ Z := by
    rw [Set.mem_preimage, Scheme.hom_inv_apply]
  have hZ' : PrimeSpectrum.vanishingIdeal Z' ≠ ⊥ := by
    intro h0
    apply hZV
    have hZ'c : IsClosed (X := PrimeSpectrum Γ(V, ⊤)) Z' := hZ.preimage V.isoSpec.inv.continuous
    have h1 := PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure Z'
    rw [h0, PrimeSpectrum.zeroLocus_bot, hZ'c.closure_eq] at h1
    exact Set.eq_univ_iff_forall.mpr fun v ↦ (hmem v).mp (h1 ▸ Set.mem_univ _)
  -- A nonzero element of its contraction to `R` vanishes on `π '' Z`.
  obtain ⟨h, hh, hh0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Algebra.QuasiFinite.under_ne_bot R hZ')
  refine ⟨h, hh0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hπz : π z = Spec.map φ (V.isoSpec.hom z) := by
    rw [← hπ, Scheme.Hom.comp_apply, Scheme.hom_inv_apply]
  refine (PrimeSpectrum.mem_zeroLocus _ _).mpr (Set.singleton_subset_iff.mpr ?_)
  rw [hπz]
  exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hh _ ((hmem z).mpr hz)

/-! Instance search does not apply Mathlib's instances for `⊓` and `HasRingHomProperty` to the
intersection of being locally of finite type and locally quasi-finite, with or without being
separated, so the instances are stated for it directly. -/

/-- Being locally of finite type and locally quasi-finite is stable under base change. -/
instance isStableUnderBaseChange_locallyOfFiniteType_inf_locallyQuasiFinite :
    MorphismProperty.IsStableUnderBaseChange (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite.{u}) :=
  .inf

/-- Being locally of finite type and locally quasi-finite is stable under composition and holds for
identities. -/
instance isMultiplicative_locallyOfFiniteType_inf_locallyQuasiFinite :
    MorphismProperty.IsMultiplicative (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite.{u}) :=
  .inf

/-- Separated morphisms which are locally of finite type and locally quasi-finite are stable under
base change. -/
instance isStableUnderBaseChange_locallyOfFiniteType_inf_locallyQuasiFinite_inf_isSeparated :
    MorphismProperty.IsStableUnderBaseChange
      (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite ⊓ @IsSeparated) :=
  .inf

/-- Being separated, locally of finite type and locally quasi-finite is local on the target. -/
instance isZariskiLocalAtTarget_locallyOfFiniteType_inf_locallyQuasiFinite_inf_isSeparated :
    IsZariskiLocalAtTarget (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite ⊓ @IsSeparated) :=
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFiniteType
  have : IsZariskiLocalAtTarget @LocallyQuasiFinite.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyQuasiFinite
  have : IsZariskiLocalAtTarget (@LocallyOfFiniteType.{u} ⊓ @LocallyQuasiFinite) := .inf _ _
  .inf _ _

end AlgebraicGeometry
