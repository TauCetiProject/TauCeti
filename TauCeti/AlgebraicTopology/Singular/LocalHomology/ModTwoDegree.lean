/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.Topology.IsLocalHomeomorph.Lifting

/-!
# The mod 2 degree counts preimages

Let `M` and `N` be topological `n`-manifolds, not necessarily orientable, and let `K` be a
Dedekind-finite ring, for instance a commutative one, whose only unit is `1`, such as `ZMod 2`.
With coefficients in `K` the local homology
`Hₙ(N, N ∖ {y}; K) ≅ K` has a single generator, and every compact manifold has exactly one
fundamental class (`TauCeti.existsUnique_isFundamentalClass_of_subsingleton_units`). For a map
`f : M → N` from a manifold with a fundamental class `μ` to a connected one with a fundamental
class `ν`, the class `f_* μ` is a multiple `c • ν`
(`TauCeti.IsFundamentalClass.existsUnique_eq_smul`); for `K = ZMod 2`, `c` is the mod `2` degree
of `f`.

This file computes `c` by counting preimages. Let `y` be a point of `N` whose fibre `f⁻¹(y)` is
finite, and suppose that `f` is a local homeomorphism at every point of the fibre, as it is at the
preimages of a regular value of a `C¹` map between manifolds of equal dimension. Then

`f_* μ = #f⁻¹(y) • ν`

(`TauCeti.singularHomologyMap_eq_ncard_smul`). Since `ν` is a fundamental class, this gives the
mod `2` count of Milnor: `f_* μ` vanishes in `Hₙ(N; ℤ/2)` exactly when `f⁻¹(y)` has an even number
of points (`TauCeti.singularHomologyMap_eq_zero_iff_even_ncard`). In particular the parity of the
number of preimages is the same at every such point
(`TauCeti.natCast_ncard_preimage_eq_of_isLocalHomeomorphOn`).

The proof reads `f_* μ` in the local homology at `y`
(`TauCeti.singularHomologyToLocalHomology_singularHomologyMap_eq_ncard_smul`). There it is the
image under `f` of the class of `μ` along the fibre, which splits as a sum over the fibre: around
each preimage `x` choose an open set `U` meeting the fibre only in `x` on which `f` is an open
embedding, and push the local class of `μ` at `x`, read in `U` by excision, into
`Hₙ(M, M ∖ f⁻¹(y))`. Each summand is carried by `f` to the image of a generator under an
isomorphism of local homology groups, hence to a generator of `Hₙ(N, N ∖ {y}; K)`. That group has
only one generator, so the sum is `#f⁻¹(y)` times it.

With integral coefficients each summand is instead `±` the local orientation, and the count is
signed (`TauCeti.HomologicalOrientation.degree_eq_sum_localIndex`); this needs orientations of `M`
and `N`, which the count here does not. It applies to nonorientable manifolds such as the real
projective plane, where `H₂(ℝP²; ℤ) = 0` and no integral degree is available.

## Main results

* `TauCeti.singularHomologyToLocalHomology_singularHomologyMap_eq_ncard_smul`: the image of
  `f_* μ` in the local homology at `y` is `#f⁻¹(y)` times the generator.
* `TauCeti.singularHomologyMap_eq_ncard_smul`: `f_* μ = #f⁻¹(y) • ν` for a connected target.
* `TauCeti.natCast_ncard_preimage_eq_of_isLocalHomeomorphOn`: two such points have the same
  number of preimages in `K`.
* `TauCeti.singularHomologyMap_eq_zero_iff_even_ncard`: over `ZMod 2`, `f_* μ = 0` exactly when
  `#f⁻¹(y)` is even.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Proposition 2.30 (the degree as a sum of local degrees), and Section 3.3,
  Theorem 3.26 (fundamental classes with coefficients in `ℤ/2`).
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §4 (the degree mod 2).
-/

public section

noncomputable section

open CategoryTheory Module Set Topology

universe w

namespace TauCeti

section SubsingletonUnits

variable (K : Type w) [Ring K]
  {M N E F : Type w} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

omit [T2Space N] in
/-- Around a point `x` of a finite set `Z` at which `f` is a local homeomorphism there is an open
set meeting `Z` only in `x` on which `f` is an open embedding. -/
private theorem exists_isOpen_isOpenEmbedding_domRestrict {f : C(M, N)} {Z : Set M}
    (hZ : Z.Finite) (hf : IsLocalHomeomorphOn f Z) {x : M} (hx : x ∈ Z) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ (∀ z ∈ U, z ∈ Z → z = x) ∧
      IsOpenEmbedding (U.domRestrict f) := by
  -- Keep the other points of `Z`, a finite and hence closed set, out of the source of a chart.
  obtain ⟨e, hxe, hes, hfe⟩ := hf.exists_openPartialHomeomorph_source_subset
    hZ.sdiff.isClosed.isOpen_compl hx fun h ↦ h.2 (mem_singleton x)
  refine ⟨e.source, e.open_source, hxe, fun z hz hzZ ↦ by_contra fun hzx ↦ hes hz ⟨hzZ, hzx⟩, ?_⟩
  rw [show e.source.domRestrict f = e.source.domRestrict e from funext fun z ↦ hfe z.property]
  exact e.isOpenEmbedding_restrict

section Sheet

variable {Z U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) (hUZ : ∀ z ∈ U, z ∈ Z → z = x)

/-- The sheet at `x` of a local class `a` at `x`: `a`, read in an open neighbourhood `U` of `x` by
excision, pushed into the local homology `Hₙ(M, M ∖ Z; K)` along a set `Z` that meets `U` only in
`x`. -/
private def sheet (a : (localHomology (ModuleCat.of K K) ({x} : Set M) n : ModuleCat.{w} K)) :
    (localHomology (ModuleCat.of K K) Z n : ModuleCat.{w} K) :=
  localHomologyMap (ModuleCat.of K K) ⟨Subtype.val, continuous_subtypeVal⟩
    (S := {(⟨x, hx⟩ : U)}) (fun z hz ↦ Subtype.ext (hUZ z.val z.property hz)) n
    ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of K K) hU.isOpenEmbedding_subtypeVal
      ⟨x, hx⟩ n).inv a)

/-- The sheet of `a` at `x` restricts to `a` at `x`. -/
private theorem localHomologyRestriction_sheet_self (hxZ : x ∈ Z)
    (a : (localHomology (ModuleCat.of K K) ({x} : Set M) n : ModuleCat.{w} K)) :
    localHomologyRestriction (ModuleCat.of K K) (singleton_subset_iff.2 hxZ) n
      (sheet K hU hx hUZ a) = a := by
  have h := localHomologyMap_comp_localHomologyRestriction (ModuleCat.of K K)
    ⟨Subtype.val, continuous_subtypeVal⟩ (S := {(⟨x, hx⟩ : U)}) (singleton_subset_iff.2 hxZ)
    (fun z hz ↦ Subtype.ext (hUZ z.val z.property hz)) n
  rw [sheet, ← ConcreteCategory.comp_apply, h]
  exact localHomologyIsoOfIsOpenEmbedding_inv_comp_localHomologyMap_apply (ModuleCat.of K K)
    hU.isOpenEmbedding_subtypeVal ⟨x, hx⟩ _ n a

/-- The sheet of `a` at `x` restricts to `0` at every other point of `Z`. -/
private theorem localHomologyRestriction_sheet_of_ne {z : M} (hz : z ∈ Z) (hzx : z ≠ x)
    (a : (localHomology (ModuleCat.of K K) ({x} : Set M) n : ModuleCat.{w} K)) :
    localHomologyRestriction (ModuleCat.of K K) (singleton_subset_iff.2 hz) n
      (sheet K hU hx hUZ a) = 0 := by
  have h := localHomologyMap_comp_localHomologyRestriction_eq_zero_of_notMem_range
    (ModuleCat.of K K) ⟨Subtype.val, continuous_subtypeVal⟩ (S := {(⟨x, hx⟩ : U)})
    (fun z hz ↦ Subtype.ext (hUZ z.val z.property hz)) hz
    (by rintro ⟨w, rfl⟩; exact hzx (hUZ w.val w.property hz)) n
  rw [sheet, ← ConcreteCategory.comp_apply, h]
  simp

/-- If `f` is an open embedding on `U` and `x` is the only point of `U` over `f x`, then `f` carries
the sheet of a generator `a` at `x` to a generator of the local homology at `f x`. -/
private theorem span_localHomologyMap_sheet_eq_top {f : C(M, N)}
    (hf : IsOpenEmbedding (U.domRestrict f)) (hZ : f ⁻¹' {f x} ⊆ Z)
    {a : (localHomology (ModuleCat.of K K) ({x} : Set M) n : ModuleCat.{w} K)}
    (ha : Submodule.span K {a} = ⊤) :
    Submodule.span K {localHomologyMap (ModuleCat.of K K) f hZ n (sheet K hU hx hUZ a)} = ⊤ := by
  have hpre : (f.comp ⟨Subtype.val, continuous_subtypeVal⟩ : C(U, N)) ⁻¹' {f x} =
      {(⟨x, hx⟩ : U)} := by
    ext z
    simp only [mem_preimage, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mem_singleton_iff]
    exact ⟨fun hz ↦ Subtype.ext (hUZ z.val z.property (hZ hz)), fun hz ↦ hz ▸ rfl⟩
  have := isIso_localHomologyMap (ModuleCat.of K K) _ hf hpre isClosed_singleton
    (singleton_subset_iff.2 ⟨⟨x, hx⟩, rfl⟩) n
  -- On the sheet, `f` is the map induced by the open embedding `f|_U`, an isomorphism.
  have h := localHomologyMap_comp (ModuleCat.of K K) ⟨Subtype.val, continuous_subtypeVal⟩ f
    (S := {(⟨x, hx⟩ : U)}) (fun z hz ↦ Subtype.ext (hUZ z.val z.property hz)) hZ n
  rw [sheet, ← ConcreteCategory.comp_apply, h, ModuleCat.span_singleton_apply_eq_top_iff,
    ModuleCat.span_singleton_apply_eq_top_iff]
  exact ha

end Sheet

variable [IsDedekindFiniteMonoid K] [Subsingleton Kˣ]

include hE hF in
/-- **The local image of `f_* μ` counts the preimages.** Let `μ` be a fundamental class of `M` with
coefficients in a ring `K` whose only unit is `1`, such as `ZMod 2`, and let `y ∈ N` have a finite
fibre at each point of which `f` is a local homeomorphism. Then the image of `f_* μ` in the local
homology `Hₙ(N, N ∖ {y}; K)` is the number of preimages of `y` times the generator `b`. -/
theorem singularHomologyToLocalHomology_singularHomologyMap_eq_ncard_smul {f : C(M, N)} {y : N}
    (hfin : (f ⁻¹' {y}).Finite) (hf : IsLocalHomeomorphOn f (f ⁻¹' {y}))
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hμ : IsFundamentalClass μ)
    {b : (localHomology (ModuleCat.of K K) ({y} : Set N) n : ModuleCat.{w} K)}
    (hb : Submodule.span K {b} = ⊤) :
    singularHomologyToLocalHomology (ModuleCat.of K K) y n
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) n).obj
          (ModuleCat.of K K)).map (TopCat.ofHom f)).hom μ) =
      ((f ⁻¹' {y}).ncard : K) • b := by
  have := hfin.fintype
  choose U hUo hxU hUZ hUf using fun x : f ⁻¹' {y} ↦
    exists_isOpen_isOpenEmbedding_domRestrict hfin hf x.property
  -- The class of `μ` along the fibre is the sum of the sheets of its local classes, as both
  -- restrict to the local class of `μ` at every point of the fibre.
  have hsplit :
      ((TopPair.ofSubset ((f ⁻¹' {y})ᶜ : Set (TopCat.of M))).singularHomologyπ
        (ModuleCat.of K K) n).hom μ =
      ∑ x, sheet K (hUo x) (hxU x) (hUZ x)
        (singularHomologyToLocalHomology (ModuleCat.of K K) x.val n μ) := by
    refine localHomology_ext_of_isCompact (ModuleCat.of K K) hE hfin.isCompact fun z hz ↦ ?_
    rw [← singularHomologyToLocalHomology_eq_localHomologyRestriction _ hz, map_sum,
      Finset.sum_eq_single ⟨z, hz⟩ (fun x _ hxz ↦ localHomologyRestriction_sheet_of_ne K _ _ _ hz
        (fun h ↦ hxz (Subtype.ext h.symm)) _) (by simp),
      localHomologyRestriction_sheet_self K _ _ _ hz]
  -- `f` carries each sheet to a generator of the local homology at `y`, which is `b`.
  have hsheet (x : f ⁻¹' {y}) :
      localHomologyMap (ModuleCat.of K K) f (subset_refl _) n
        (sheet K (hUo x) (hxU x) (hUZ x)
          (singularHomologyToLocalHomology (ModuleCat.of K K) x.val n μ)) = b := by
    obtain ⟨x, hx⟩ := x
    have hfx : f x = y := hx
    subst hfx
    exact eq_of_span_localHomology_eq_top K hF (span_localHomologyMap_sheet_eq_top K _ _ _
      (hUf _) (subset_refl _) ((isFundamentalClass_iff μ).1 hμ x)) hb
  -- In the local homology at `y`, `f_* μ` is the image under `f` of the class of `μ` along the
  -- fibre.
  have hnat : ((TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))).singularHomologyπ
        (ModuleCat.of K K) n).hom
        ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of K K) n).hom μ) =
      (localHomologyMap (ModuleCat.of K K) f (subset_refl (f ⁻¹' {y})) n).hom
        (((TopPair.ofSubset ((f ⁻¹' {y})ᶜ : Set (TopCat.of M))).singularHomologyπ
          (ModuleCat.of K K) n).hom μ) :=
    congrArg (fun φ ↦ φ.hom μ) (homologyMap_comp_singularHomologyπ_ofSubset
      (ModuleCat.of K K) f (subset_refl (f ⁻¹' {y})) n)
  rw [singularHomologyFunctor_obj_map_hom_apply,
    singularHomologyToLocalHomology_eq_singularHomologyπ, hnat, hsplit, map_sum,
    Finset.sum_congr rfl fun x _ ↦ hsheet x, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul K, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

include hE hF in
/-- **The mod 2 degree counts preimages.** Let `μ` and `ν` be fundamental classes of `M` and of the
connected manifold `N`, with coefficients in a ring `K` whose only unit is `1`, such as `ZMod 2`. If
`y ∈ N` has a finite fibre at each point of which `f` is a local homeomorphism, then
`f_* μ = #f⁻¹(y) • ν`. No orientation of `M` or `N` is needed. -/
theorem singularHomologyMap_eq_ncard_smul [ConnectedSpace N] {f : C(M, N)} {y : N}
    (hfin : (f ⁻¹' {y}).Finite) (hf : IsLocalHomeomorphOn f (f ⁻¹' {y}))
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hν : IsFundamentalClass ν) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) n).obj
        (ModuleCat.of K K)).map (TopCat.ofHom f)).hom μ = ((f ⁻¹' {y}).ncard : K) • ν := by
  obtain ⟨c, hc, -⟩ := hν.existsUnique_eq_smul hF
    ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) n).obj
      (ModuleCat.of K K)).map (TopCat.ofHom f)).hom μ)
  have key := singularHomologyToLocalHomology_singularHomologyMap_eq_ncard_smul K hE hF hfin hf hμ
    ((isFundamentalClass_iff ν).1 hν y)
  rw [hc, map_smul] at key
  rw [hc]
  -- In the coordinate of the local homology at `y`, the local image of `ν` is a unit, so the two
  -- coefficients agree.
  let e := localHomologySingletonLinearEquiv (ModuleCat.of K K) hF (LinearEquiv.refl K K) y
  have hu : IsUnit (e (singularHomologyToLocalHomology (ModuleCat.of K K) y n ν)) :=
    e.span_singleton_eq_top_iff_isUnit.1 ((isFundamentalClass_iff ν).1 hν y)
  have h := congrArg e key
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  rw [hu.mul_left_inj.1 h]

include hE hF in
/-- **The number of preimages in `K` does not depend on the point.** For fundamental classes of
`M` and of the connected manifold `N`, with coefficients in a ring `K` whose only unit is `1`, any
two points of `N` with finite fibres at which `f` is a local homeomorphism have the same number of
preimages in `K`. Over `ZMod 2` this is the invariance of the parity of the number of preimages. -/
theorem natCast_ncard_preimage_eq_of_isLocalHomeomorphOn [ConnectedSpace N] {f : C(M, N)}
    {y y' : N} (hfin : (f ⁻¹' {y}).Finite) (hf : IsLocalHomeomorphOn f (f ⁻¹' {y}))
    (hfin' : (f ⁻¹' {y'}).Finite) (hf' : IsLocalHomeomorphOn f (f ⁻¹' {y'}))
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hν : IsFundamentalClass ν) :
    ((f ⁻¹' {y}).ncard : K) = (f ⁻¹' {y'}).ncard := by
  obtain ⟨c, -, hc⟩ := hν.existsUnique_eq_smul hF
    ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) n).obj
      (ModuleCat.of K K)).map (TopCat.ofHom f)).hom μ)
  exact (hc _ (singularHomologyMap_eq_ncard_smul K hE hF hfin hf hμ hν)).trans
    (hc _ (singularHomologyMap_eq_ncard_smul K hE hF hfin' hf' hμ hν)).symm

end SubsingletonUnits

section ZModTwo

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

include hE hF in
/-- **Milnor's mod 2 count.** Let `μ` and `ν` be the mod `2` fundamental classes of `M` and of the
connected manifold `N`, and let `y ∈ N` have a finite fibre at each point of which `f` is a local
homeomorphism. Then `f_* μ` vanishes in `Hₙ(N; ℤ/2)` exactly when `y` has an even number of
preimages. -/
theorem singularHomologyMap_eq_zero_iff_even_ncard [ConnectedSpace N] {f : C(M, N)} {y : N}
    (hfin : (f ⁻¹' {y}).Finite) (hf : IsLocalHomeomorphOn f (f ⁻¹' {y}))
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of (ZMod 2) (ZMod 2)) n :
      ModuleCat.{0} (ZMod 2))}
    (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of (ZMod 2) (ZMod 2)) n :
      ModuleCat.{0} (ZMod 2))}
    (hν : IsFundamentalClass ν) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom f)).hom μ = 0 ↔
      Even (f ⁻¹' {y}).ncard := by
  have : Nonempty N := ConnectedSpace.toNonempty
  rw [singularHomologyMap_eq_ncard_smul (ZMod 2) hE hF hfin hf hμ hν]
  exact (hν.smul_eq_zero_iff hF).trans ZMod.natCast_eq_zero_iff_even

end ZModTwo

end TauCeti
