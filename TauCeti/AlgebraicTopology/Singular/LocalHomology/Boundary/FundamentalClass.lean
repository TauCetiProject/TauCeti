/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.IntervalGenerator
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RelativeFundamentalClass
public import TauCeti.Topology.ContinuousMap.Basic
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# The boundary of the relative fundamental class

Let `X` be a compact Hausdorff space and `ι : M → X` an open embedding of an oriented
`(n + 1)`-manifold `M`, whose complement `∂X = X ∖ ι(M)` is the image of a collared map, as for a
compact topological manifold with boundary or with corners. The connecting morphism of the pair
`(X, ∂X)` sends the relative fundamental class `[X, ∂X] ∈ Hₙ₊₁(X, ∂X; ℤ)`
(`TauCeti.HomologicalOrientation.fundamentalClassRel`) to a fundamental class of `∂X`: its image in
the local homology `Hₙ(∂X, ∂X ∖ {z}; ℤ)` generates that group at every point `z` of `∂X`
(`TauCeti.HomologicalOrientation.isFundamentalClass_singularHomologyδ_fundamentalClassRel`). No
manifold structure is assumed on `∂X`: the collar identifies its local homology at `z` with the
local homology of `M` at an interior point one dimension up. Through the cubical–singular
comparison, `TopPair.exists_boundary_eq_of_singularHomologyδ_eq` therefore gives a normalized
cubical fundamental chain of `X` relative to `∂X` whose boundary is any prescribed normalized
cubical cycle of `∂X` representing `∂[X, ∂X]`, and such a cycle is a fundamental cycle of `∂X`;
this is the homological input of fundamental chains of manifolds with corners.

The argument uses neither the orientation nor the integral coefficients, only that the class
generates the local homology at every point of a subset `S ⊆ X` whose complement `∂X = Sᶜ` is
collared (`IsCollared (Subtype.val : ↥(Sᶜ) → X)`). With coefficients in any module `R` over a ring
`Λ`, a class of `Hₙ₊₁(X, ∂X; R)` whose local images at the points of `S` generate is sent to a
fundamental class of `∂X` with coefficients in `R`
(`TauCeti.isFundamentalClass_singularHomologyδ_of_forall_span_eq_top`). With coefficients in a
Dedekind-finite ring whose only unit is `1`, such as `ZMod 2`, this applies to the fundamental class
relative to the boundary of an unoriented `X`
(`TauCeti.existsUnique_span_localHomologyRestriction_range_eq_top`);
when `∂X` is moreover a compact manifold, its image is the unique fundamental class of `∂X`
(`TauCeti.IsFundamentalClass.eq_of_subsingleton_units`). This is the homological input of the
fundamental chains of manifolds with corners over `ℤ/2` of Barraud and Cornea.

## Proof

Fix `z ∈ ∂X` and a collar `c : ∂X × [0, 1) → X` with `c (z, 0) = z`. Let `p = c (z, 1 / 2)` and
let `σ = c ({z} × [0, 1 / 2])` be the segment from `z` to `p`. The identity of `X` is a map of
triples `(X, ∂X, ∂X ∖ {z}) ⟶ (X, X ∖ {p}, X ∖ σ)`, so by naturality of connecting morphisms the
image of `∂[X, ∂X]` in `Hₙ(∂X, ∂X ∖ {z})` maps to the image under the connecting morphism of the
second triple of the restriction of `[X, ∂X]` to the local homology at `p`, which is the local
orientation at `p`. The comparison is made in the model `B × [0, 1)`, which the collar carries
onto an open subset of `X`:

* the local homology of `B × [0, 1)` along `{b} × [0, 1 / 2]` vanishes, since pushing the depth
  coordinate up deforms the product into the complement of the segment; so the connecting morphism
  `Hₙ₊₁(P, P ∖ {(b, 1 / 2)}) ⟶ Hₙ(P ∖ {(b, 1 / 2)}, P ∖ {b} × [0, 1 / 2])` of the model triple is an
  isomorphism;
* excising the points of depth at least `1 / 2` and contracting the depth coordinate show that
  `m ↦ (m, 0)` induces isomorphisms from `Hₙ(B, B ∖ {b})` to the homology of the inner pair of the
  model triple.

The collar is an open embedding, so by excision it induces isomorphisms on local homology, and the
two isomorphisms above transport to the triple in `X`. The composite of these isomorphisms carries
the local class of `[X, ∂X]` at `p`, a generator, to the image of `∂[X, ∂X]` at `z`, which is
therefore a generator.

The comparison uses the collar only above `z`. It holds for a collar `c` of an open part `D` of
`∂X` whose points of positive depth lie outside `∂X`, a local collar in the sense of M. Brown: the
identity of `X` is still a map of triples `(X, ∂X, ∂X ∖ {z}) ⟶ (X, X ∖ {p}, X ∖ σ)`, and by
excision the inclusion of `D` into `∂X` is an isomorphism on local homology at `z`
(`TauCeti.IsCollar.singularHomologyδ_comp_singularHomologyπ_of_subset`). So the local image of the
boundary of a relative class at `z` can be read off any local collar above `z`, such as one given
by a chart of a manifold with corners at a point of an open face, where no global collar of the
boundary is at hand.

## Main definitions

* `TauCeti.CollarModel.half`: the depth `1 / 2` of the collar coordinate `[0, 1)`.
* `TauCeti.CollarModel.localHomologySuccIso`: the suspension
  `Hₖ₊₁(P, P ∖ {(b, 1 / 2)}) ≅ Hₖ(B, B ∖ {b})` of local homology in the model `P = B × [0, 1)`.
* `TauCeti.IsCollar.localHomologySuccIso`: the collar suspension
  `Hₖ₊₁(X, X ∖ {c (z, 1 / 2)}) ≅ Hₖ(D, D ∖ {z})` of local homology, for a collar of any subset `D`
  and any coefficients in an abelian category.
* `TauCeti.CollarModel.depthMap`: the inclusion `m ↦ (m, t)` of `(B, B ∖ {b})` into the model at a
  depth `t < 1 / 2`, whose map on homology does not depend on `t`
  (`TauCeti.CollarModel.singularHomologyMap_depthMap`).

## Main results

* `TauCeti.IsCollar.apply_half_notMem`: the point `c (z, 1 / 2)` of a collar `c` of `D` lies
  outside `D`, and outside every set met by the collar only at depth `0`
  (`TauCeti.CollarModel.apply_half_notMem_of_forall`).
* `TauCeti.IsCollar.singularHomologyδ_comp_singularHomologyπ`,
  `TauCeti.IsCollar.singularHomologyToLocalHomology_singularHomologyδ`: the local image at `z` of
  the boundary of a class of `Hₖ₊₁(X, ∂X)` is the collar suspension of its local image at
  `c (z, 1 / 2)`.
* `TauCeti.IsCollar.singularHomologyδ_comp_singularHomologyπ_of_subset`,
  `TauCeti.IsCollar.singularHomologyToLocalHomology_singularHomologyδ_of_subset`: the same for a
  local collar of an open part of `∂X`, followed by the inclusion of that part into `∂X`.
* `TauCeti.IsCollar.localHomologyMap_comp_localHomologySuccIso_hom`: through the collar, the collar
  suspension is the suspension of the model.
* `TauCeti.IsCollar.cubeRelClass_pathPairHom_localHomologySuccIso_hom`: the collar suspension
  sends the class of a path running up the collar through `c (z, 1 / 2)` to minus the class of
  `z`.
* `TauCeti.isFundamentalClass_singularHomologyδ_of_forall_span_eq_top`: the connecting morphism
  `Hₙ₊₁(X, ∂X; R) ⟶ Hₙ(∂X; R)` carries a class generating the local homology at every interior
  point to a fundamental class of `∂X`.
* `TauCeti.HomologicalOrientation.isFundamentalClass_singularHomologyδ_fundamentalClassRel`: the
  connecting morphism `Hₙ₊₁(X, ∂X; ℤ) ⟶ Hₙ(∂X; ℤ)` carries the relative fundamental class to a
  fundamental class of `∂X`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3: fundamental
  classes of compact manifolds with boundary and Lefschetz duality.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Annals of
  Mathematics 166 (2007), Lemma 2.2 and Appendix A, where fundamental chains relative to the
  boundary, with boundary the fundamental cycle of the boundary, form the representing chain
  systems.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Module

universe w v u

namespace TauCeti

namespace CollarModel

/-! ### The model `B × [0, 1)` -/

section ModelSet

/-- The depth `0` of the collar coordinate. -/
private def bottom : Ico (0 : ℝ) 1 := ⟨0, le_rfl, by norm_num⟩

/-- The depth `1 / 2` of the collar coordinate `[0, 1)`: the collar suspension
`TauCeti.IsCollar.localHomologySuccIso` compares the local homology at `z` with the local homology
at `c (z, half)`. -/
def half : Ico (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The real value of `TauCeti.CollarModel.half` is `1 / 2`. -/
@[simp]
theorem coe_half : (half : ℝ) = 1 / 2 := (rfl)

private lemma bottom_lt_half : ((bottom : Ico (0 : ℝ) 1) : ℝ) < 1 / 2 := by
  norm_num [bottom]

/-- A map `c` on `B × [0, 1)` sending only points of depth `0` into a set `T`, such as a local
collar of a part of the boundary `T` of a manifold, sends the points of depth `1 / 2` outside
`T`. -/
theorem apply_half_notMem_of_forall {B Y : Type*} {c : B × Ico (0 : ℝ) 1 → Y} {T : Set Y}
    (hT : ∀ q, c q ∈ T → (q.2 : ℝ) = 0) (b : B) : c (b, half) ∉ T := fun h ↦ by
  have := hT _ h
  norm_num [half] at this

variable {B : Type w} (b : B)

/-- The segment `{b} × [0, 1 / 2]` of `B × [0, 1)`. -/
def segment : Set (B × Ico (0 : ℝ) 1) := {q | q.1 = b ∧ (q.2 : ℝ) ≤ 1 / 2}

/-- A point `(m, t)` of `B × [0, 1)` lies on the segment above `b` when `m = b` and `t ≤ 1 / 2`. -/
@[simp]
theorem mem_segment_iff {q : B × Ico (0 : ℝ) 1} : q ∈ segment b ↔ q.1 = b ∧ (q.2 : ℝ) ≤ 1 / 2 :=
  Iff.rfl

/-- Pushing the depth coordinate up to at least `3τ / 4` at time `τ`. -/
private def pushUp (τ : unitInterval) (q : B × Ico (0 : ℝ) 1) : B × Ico (0 : ℝ) 1 :=
  (q.1, ⟨max q.2 (τ * (3 / 4)), le_max_of_le_left q.2.property.1,
    max_lt q.2.property.2 (by nlinarith [τ.property.1, τ.property.2])⟩)

private lemma pushUp_zero (q : B × Ico (0 : ℝ) 1) : pushUp 0 q = q :=
  Prod.ext rfl (Subtype.ext (by simp [pushUp, q.2.property.1]))

private lemma pushUp_one_notMem (q : B × Ico (0 : ℝ) 1) : pushUp 1 q ∉ segment b := fun h ↦ by
  have := h.2
  simp only [pushUp, Set.Icc.coe_one, one_mul] at this
  exact absurd ((le_max_right _ _).trans this) (by norm_num)

private lemma pushUp_notMem {τ : unitInterval} {q : B × Ico (0 : ℝ) 1} (hq : q ∉ segment b) :
    pushUp τ q ∉ segment b :=
  fun h ↦ hq ⟨h.1, (le_max_left _ _).trans h.2⟩

/-- A point of `B × [0, 1)` of depth other than `1 / 2` is not the point `(b, 1 / 2)`. -/
theorem mk_ne_mk_half {t : Ico (0 : ℝ) 1} (ht : (t : ℝ) ≠ 1 / 2) (m : B) : (m, t) ≠ (b, half) :=
  fun h ↦ ht ((congrArg (fun q : B × Ico (0 : ℝ) 1 ↦ (q.2 : ℝ)) h).trans coe_half)

/-- The segment above `b` ends at the point `(b, 1 / 2)`. -/
lemma mk_half_mem_segment : (b, half) ∈ segment b :=
  ⟨rfl, le_of_eq (rfl : ((half : Ico (0 : ℝ) 1) : ℝ) = 1 / 2)⟩

/-- The complement of the segment above `b` lies in the complement of its end `(b, 1 / 2)`. -/
lemma compl_segment_subset :
    (segment b)ᶜ ⊆ ({(b, half)}ᶜ : Set (B × Ico (0 : ℝ) 1)) :=
  compl_subset_compl.2 (singleton_subset_iff.2 (mk_half_mem_segment b))

variable (B) in
/-- The points of `B × [0, 1)` of depth less than `1 / 2`. -/
private def lower : Set (B × Ico (0 : ℝ) 1) := {q | (q.2 : ℝ) < 1 / 2}

private lemma lower_subset : lower B ⊆ ({(b, half)}ᶜ : Set (B × Ico (0 : ℝ) 1)) := by
  rintro q hq rfl
  exact lt_irrefl (1 / 2 : ℝ) hq

private lemma bottom_notMem_singleton (m : B) :
    (m, bottom) ∈ ({(b, half)}ᶜ : Set (B × Ico (0 : ℝ) 1)) :=
  lower_subset b bottom_lt_half

end ModelSet

section ModelTop

variable {B : Type w} [TopologicalSpace B] (b : B)

/-- The segment above a closed point is closed. -/
lemma isClosed_segment [T1Space B] : IsClosed (segment b) :=
  (isClosed_singleton.preimage continuous_fst).inter
    (isClosed_le (continuous_subtypeVal.comp continuous_snd) continuous_const)

/-- The segment above a point is compact. -/
lemma isCompact_segment : IsCompact (segment b) := by
  have hI : IsCompact (Iic half) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Set.image_subtype_val_Ico_Iic half]
    exact isCompact_Icc
  exact isCompact_singleton.prod hI

private lemma continuous_pushUp : Continuous fun x : unitInterval × (B × Ico (0 : ℝ) 1) ↦
    pushUp x.1 x.2 := by
  unfold pushUp; fun_prop

/-- The triple `(B × [0, 1), B × [0, 1) ∖ {(b, 1 / 2)}, B × [0, 1) ∖ {b} × [0, 1 / 2])`. -/
abbrev triple : TopTriple.{w} :=
  TopTriple.ofSubset (X := TopCat.of (B × Ico (0 : ℝ) 1)) (compl_segment_subset b)

/-- The pair `(B × [0, 1 / 2), (B ∖ {b}) × [0, 1 / 2))`. -/
private abbrev lowerPair : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of (B × Ico (0 : ℝ) 1))
    (inter_subset_left : lower B ∩ (segment b)ᶜ ⊆ lower B)

/-- The inclusion of `lowerPair b` into the inner pair of the triple. -/
private def lowerPairMap : lowerPair b ⟶ TopTriple.innerPair.obj (triple b) :=
  TopPair.ofInclusionMap _ (compl_segment_subset b) (ContinuousMap.inclusion (lower_subset b))
    -- The ascription unfolds the coercion of `ContinuousMap.inclusion` to `Subtype.val`, where
    -- `hx.2` applies.
    fun x hx ↦ show ((ContinuousMap.inclusion (lower_subset b) x : B × Ico (0 : ℝ) 1)) ∈
      (segment b)ᶜ from hx.2

private lemma lowerPairMap_fst :
    TopPair.Hom.fst (lowerPairMap b) = TopCat.ofHom (ContinuousMap.inclusion (lower_subset b)) :=
  TopPair.ofInclusionMap_fst _ _

/-- The inclusion `m ↦ (m, t)` of `(B, B ∖ {b})` into `lowerPair b` at a depth `t < 1 / 2`. -/
private def toLowerAt (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2) :
    TopPair.ofSubset ({b}ᶜ : Set (TopCat.of B)) ⟶ lowerPair b :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun m ↦ ⟨(m, t), ht⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun m ↦ ⟨(m.val, t), ht, fun h ↦ m.property h.1⟩,
      (continuous_subtypeVal.prodMk continuous_const).subtype_mk _⟩) rfl

/-- The inclusion `m ↦ (m, 0)` of `(B, B ∖ {b})` into `lowerPair b`. -/
private def toLower : TopPair.ofSubset ({b}ᶜ : Set (TopCat.of B)) ⟶ lowerPair b :=
  toLowerAt b bottom bottom_lt_half

/-- The projection `(m, t) ↦ m` of `lowerPair b` onto `(B, B ∖ {b})`. -/
private def fromLower : lowerPair b ⟶ TopPair.ofSubset ({b}ᶜ : Set (TopCat.of B)) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun q : lower B ↦ (q : B × Ico (0 : ℝ) 1).1, by fun_prop⟩)
    (TopCat.ofHom ⟨fun q : ↥(lower B ∩ (segment b)ᶜ) ↦
      ⟨(q : B × Ico (0 : ℝ) 1).1, fun h ↦ q.property.2 ⟨h, q.property.1.le⟩⟩,
      (continuous_fst.comp continuous_subtypeVal).subtype_mk _⟩) rfl

private lemma toLowerAt_comp_fromLower (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2) :
    toLowerAt b t ht ≫ fromLower b = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ rfl

private lemma toLower_comp_fromLower : toLower b ≫ fromLower b = 𝟙 _ :=
  toLowerAt_comp_fromLower b _ _

variable (B) in
/-- Contracting the depth coordinate of `B × [0, 1 / 2)` to `0`. -/
private def lowerContraction : C(lower B, lower B) :=
  ⟨fun q ↦ ⟨((q : B × Ico (0 : ℝ) 1).1, bottom), bottom_lt_half⟩,
    ((continuous_fst.comp continuous_subtypeVal).prodMk continuous_const).subtype_mk _⟩

variable (B) in
/-- Scaling the depth coordinate deforms `lowerContraction B` into the identity of `lower B`. -/
private def lowerHomotopy :
    (lowerContraction B).Homotopy (ContinuousMap.id (lower B)) where
  toFun x := ⟨((x.2 : B × Ico (0 : ℝ) 1).1, ⟨x.1 * ((x.2 : B × Ico (0 : ℝ) 1).2 : ℝ),
      mul_nonneg x.1.property.1 (x.2 : B × Ico (0 : ℝ) 1).2.property.1,
      (mul_le_of_le_one_left (x.2 : B × Ico (0 : ℝ) 1).2.property.1 x.1.property.2).trans_lt
        (x.2 : B × Ico (0 : ℝ) 1).2.property.2⟩),
    (mul_le_of_le_one_left (x.2 : B × Ico (0 : ℝ) 1).2.property.1 x.1.property.2).trans_lt
        x.2.property⟩
  continuous_toFun := by fun_prop
  map_zero_left q := by
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    simp [lowerContraction, bottom]
  map_one_left q := by
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    simp

private lemma fromLower_comp_toLower :
    fromLower b ≫ toLower b =
      TopPair.ofInclusionMap inter_subset_left inter_subset_left (lowerContraction B)
        -- The ascription unfolds the point `lowerContraction B q` to its underlying pair, whose
        -- first coordinate is that of `q`.
        fun q (hq : (q : B × Ico (0 : ℝ) 1) ∈ lower B ∩ (segment b)ᶜ) ↦
          show ((lowerContraction B q : lower B) : B × Ico (0 : ℝ) 1) ∈ lower B ∩ (segment b)ᶜ
            from ⟨(lowerContraction B q).property, fun h ↦ hq.2 ⟨h.1, hq.1.le⟩⟩ :=
  TopPair.hom_ext_of_fst _ (by rw [TopPair.ofInclusionMap_fst]; rfl)

/-- The inclusion `m ↦ (m, 0)` of `(B, B ∖ {b})` into the inner pair of the model triple. -/
def boundaryMap :
    TopPair.ofSubset ({b}ᶜ : Set (TopCat.of B)) ⟶ TopTriple.innerPair.obj (triple b) :=
  toLower b ≫ lowerPairMap b

private lemma boundaryMap_fst :
    TopPair.Hom.fst (boundaryMap b) =
      TopCat.ofHom ⟨fun m ↦ ⟨(m, bottom), bottom_notMem_singleton b m⟩,
        (continuous_id.prodMk continuous_const).subtype_mk _⟩ := by
  rw [boundaryMap, TopPair.Hom.fst_comp, lowerPairMap_fst]
  rfl

/-- The inclusion `m ↦ (m, 0)` into the model on the ambient spaces. -/
@[simp]
lemma coe_boundaryMap_fst_apply (m : B) :
    (TopPair.Hom.fst (boundaryMap b) m).val = (m, ⟨0, le_rfl, by norm_num⟩) := by
  rw [boundaryMap_fst]
  rfl

/-- The inclusion `m ↦ (m, t)` of `(B, B ∖ {b})` into the inner pair of the model triple, at a
depth `t < 1 / 2`. On homology it does not depend on `t`
(`TauCeti.CollarModel.singularHomologyMap_depthMap`). -/
def depthMap (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2) :
    TopPair.ofSubset ({b}ᶜ : Set (TopCat.of B)) ⟶ TopTriple.innerPair.obj (triple b) :=
  toLowerAt b t ht ≫ lowerPairMap b

/-- The inclusion `m ↦ (m, t)` into the model on the ambient spaces. -/
@[simp]
lemma coe_depthMap_fst_apply (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2) (m : B) :
    (TopPair.Hom.fst (depthMap b t ht) m).val = (m, t) := by
  rw [depthMap, TopPair.Hom.fst_comp, lowerPairMap_fst]
  rfl

end ModelTop

section ModelHomology

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {B : Type w} [TopologicalSpace B] (b : B)

/-- **The local homology of `B × [0, 1)` along the segment `{b} × [0, 1 / 2]` vanishes**: pushing
the depth coordinate up deforms the whole product into the complement of the segment, keeping that
complement in place. -/
private lemma isZero_localHomology_segment (k : ℕ) :
    IsZero (localHomology R (segment b) k) :=
  TopPair.isZero_singularHomology_ofSubset_of_homotopy (ρ := TopCat.ofHom
      ⟨pushUp 1, continuous_pushUp.comp (Continuous.prodMk_right 1)⟩)
    { toFun := fun x ↦ pushUp x.1 x.2
      continuous_toFun := continuous_pushUp
      map_zero_left := pushUp_zero
      map_one_left := fun _ ↦ rfl }
    (fun _ _ hq ↦ pushUp_notMem b hq) (pushUp_one_notMem b) R k

/-- The connecting morphism of the triple is an isomorphism, since the local homology along the
segment vanishes. -/
private instance isIso_singularHomologyδ_triple (k : ℕ) :
    IsIso ((triple b).singularHomologyδ R (k + 1) k) :=
  isIso_singularHomologyδ_ofSubset_compl R (singleton_subset_iff.2 (mk_half_mem_segment b)) k
    (isZero_localHomology_segment R b _)
    (isZero_localHomology_segment R b _)

/-- The inclusion `lowerPairMap b` induces an isomorphism on relative singular homology in every
degree, by excising the closed subset of points of depth at least `1 / 2` in
`B × [0, 1) ∖ {(b, 1 / 2)}`, which lies inside the open complement of the segment. -/
private instance isIso_singularHomologyMap_lowerPairMap [T1Space B] (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (lowerPairMap b) R k) := by
  refine TopPair.isIso_singularHomologyMap_of_open_cover R (lowerPairMap b) ?_ ?_
    (fun i : Bool ↦ bif i then Subtype.val ⁻¹' lower B else Subtype.val ⁻¹' (segment b)ᶜ) ?_ ?_
    ?_ k
  · rw [lowerPairMap_fst]
    exact IsEmbedding.inclusion (lower_subset b)
  · rintro (x : lower B) ⟨(y : ((segment b)ᶜ : Set (B × Ico (0 : ℝ) 1))), hy⟩
    rw [lowerPairMap_fst] at hy
    have hyx : (y : B × Ico (0 : ℝ) 1) = x := congrArg Subtype.val hy
    exact ⟨⟨x, x.property, hyx ▸ y.property⟩, rfl⟩
  · rintro (_ | _)
    · exact (isClosed_segment b).isOpen_compl.preimage continuous_subtypeVal
    · exact (isOpen_lt (continuous_subtypeVal.comp continuous_snd) continuous_const).preimage
        continuous_subtypeVal
  · refine eq_univ_of_forall fun (w : ({(b, half)}ᶜ : Set (B × Ico (0 : ℝ) 1))) ↦
      mem_iUnion.2 ?_
    by_cases hw : ((w : B × Ico (0 : ℝ) 1).2 : ℝ) < 1 / 2
    · exact ⟨true, hw⟩
    · refine ⟨false, fun hs ↦ w.property (Prod.ext hs.1 (Subtype.ext ?_))⟩
      exact le_antisymm hs.2 (not_lt.1 hw)
  · rintro (_ | _)
    · exact Or.inl fun (w : ({(b, half)}ᶜ : Set (B × Ico (0 : ℝ) 1))) hw ↦ ⟨⟨w, hw⟩, rfl⟩
    · refine Or.inr fun (w : ({(b, half)}ᶜ : Set (B × Ico (0 : ℝ) 1))) hw ↦ ⟨⟨w, hw⟩, ?_⟩
      rw [lowerPairMap_fst]
      rfl

/-- `(B, B ∖ {b}) ⟶ lowerPair b` induces isomorphisms on relative homology: the projection is a
homotopy inverse. -/
private instance isIso_singularHomologyMap_toLower (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (toLower b) R k) := by
  refine TopPair.isIso_singularHomologyMap _ (fromLower b)
    (toLower_comp_fromLower b ▸ TopPair.Homotopy.refl _) ?_ R k
  rw [fromLower_comp_toLower, ← TopPair.ofInclusionMap_id]
  exact TopPair.ofInclusionHomotopy (hst := inter_subset_left) (hst' := inter_subset_left)
    -- As in `fromLower_comp_toLower`, the ascription unfolds the point to its underlying pair.
    (lowerHomotopy B) fun τ q (hq : (q : B × Ico (0 : ℝ) 1) ∈ lower B ∩ (segment b)ᶜ) ↦
      (⟨(lowerHomotopy B (τ, q)).property, fun h ↦ hq.2 ⟨h.1, hq.1.le⟩⟩ :
        ((lowerHomotopy B (τ, q) : lower B) : B × Ico (0 : ℝ) 1) ∈ lower B ∩ (segment b)ᶜ)

/-- The inclusion `m ↦ (m, 0)` of `(B, B ∖ {b})` into the inner pair of the model triple induces
isomorphisms on homology. -/
instance isIso_singularHomologyMap_boundaryMap [T1Space B] (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (boundaryMap b) R k) := by
  rw [boundaryMap, TopPair.singularHomologyMap_comp]
  infer_instance

/-- The inclusions `m ↦ (m, t)` of `(B, B ∖ {b})` into the inner pair of the model triple at depths
`t < 1 / 2` all induce the same map on homology as the inclusion at depth `0`: they are sections of
the projection of `B × [0, 1 / 2)` onto `B`. -/
lemma singularHomologyMap_depthMap (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2) (k : ℕ) :
    TopPair.singularHomologyMap (depthMap b t ht) R k =
      TopPair.singularHomologyMap (boundaryMap b) R k := by
  have h (s : Ico (0 : ℝ) 1) (hs : (s : ℝ) < 1 / 2) :
      TopPair.singularHomologyMap (toLowerAt b s hs) R k ≫
        TopPair.singularHomologyMap (fromLower b) R k = 𝟙 _ := by
    rw [← TopPair.singularHomologyMap_comp, toLowerAt_comp_fromLower,
      TopPair.singularHomologyMap_id]
  have : IsIso (TopPair.singularHomologyMap (fromLower b) R k) :=
    IsIso.of_isIso_fac_left (f := TopPair.singularHomologyMap (toLower b) R k)
      (h bottom bottom_lt_half)
  rw [depthMap, boundaryMap, TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp]
  exact congrArg (· ≫ _) ((cancel_mono (TopPair.singularHomologyMap (fromLower b) R k)).1
    ((h t ht).trans (h bottom bottom_lt_half).symm))

/-- **The suspension of local homology in the model `B × [0, 1)`**:
`Hₖ₊₁(P, P ∖ {(b, 1 / 2)}) ≅ Hₖ(B, B ∖ {b})` for `P = B × [0, 1)`, the connecting morphism of the
triple `(P, P ∖ {(b, 1 / 2)}, P ∖ {b} × [0, 1 / 2])` followed by the inverse of the inclusion
`m ↦ (m, 0)`. The collar suspension `TauCeti.IsCollar.localHomologySuccIso` is its transport along a
collar. -/
def localHomologySuccIso [T1Space B] (k : ℕ) :
    localHomology R {(b, half)} (k + 1) ≅ localHomology R ({b} : Set B) k :=
  asIso ((triple b).singularHomologyδ R (k + 1) k rfl) ≪≫
    (asIso (TopPair.singularHomologyMap (boundaryMap b) R k)).symm

/-- The connecting morphism of the model triple is the suspension
`TauCeti.CollarModel.localHomologySuccIso` followed by the inclusion `m ↦ (m, 0)`. -/
@[reassoc]
lemma localHomologySuccIso_hom_comp_singularHomologyMap_boundaryMap [T1Space B] (k : ℕ) :
    (localHomologySuccIso R b k).hom ≫ TopPair.singularHomologyMap (boundaryMap b) R k =
      (triple b).singularHomologyδ R (k + 1) k rfl := by
  simp [localHomologySuccIso]

end ModelHomology

/-! ### The comparison in a space with a collared subset -/

section Collar

private lemma compl_image_segment_subset {X : Type w} {D : Set X} {c : D × Ico (0 : ℝ) 1 → X}
    (z : D) : (c '' segment z)ᶜ ⊆ {c (z, half)}ᶜ :=
  compl_subset_compl.2 (singleton_subset_iff.2 (mem_image_of_mem c (mk_half_mem_segment z)))

section CollarTriples

variable {X : Type w} [TopologicalSpace X] {D : Set X} {c : D × Ico (0 : ℝ) 1 → X} (z : D)

/-- The triple `(X, X ∖ {p}, X ∖ σ)` for the point `p = c (z, 1 / 2)` and the segment
`σ = c ({z} × [0, 1 / 2])` from `z` to `p`. -/
private abbrev spaceTriple : TopTriple.{w} :=
  TopTriple.ofSubset (X := TopCat.of X) (compl_image_segment_subset (c := c) z)

/-- The triple `(X, D, D ∖ {z})`. -/
private abbrev boundaryTriple : TopTriple.{w} :=
  TopTriple.of (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
      TopCat.of ↥({z}ᶜ : Set D) ⟶ TopCat.of D)
    (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of D ⟶ TopCat.of X)
    IsEmbedding.subtypeVal IsEmbedding.subtypeVal

/-- The inclusion `m ↦ (m, 0)` of the model, as a map out of the inner pair of
`boundaryTriple z`. -/
-- `boundaryMap z` has this type because `TopTriple.innerPair.obj (boundaryTriple z)` unfolds, by
-- the `abbrev`s `TopTriple.innerPair` and `TopTriple.of`, to the pair of the inclusion
-- `Subtype.val : D ∖ {z} → D`, which is `TopPair.ofSubset ({z}ᶜ : Set D)` by definition.
private def boundaryTripleInnerMap :
    TopTriple.innerPair.obj (boundaryTriple z) ⟶ TopTriple.innerPair.obj (triple z) :=
  boundaryMap z

private instance isIso_singularHomologyMap_boundaryTripleInnerMap {A : Type u} [Category.{v} A]
    [HasCoproducts.{w} A] [Abelian A] (R : A) [T1Space X] (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (boundaryTripleInnerMap z) R k) :=
  isIso_singularHomologyMap_boundaryMap R z k

end CollarTriples

section CollarMaps

variable {X : Type w} [TopologicalSpace X] {D : Set X} {c : D × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : D → X) c) (z : D)
include hc

private lemma apply_mem_iff (q : D × Ico (0 : ℝ) 1) :
    c q ∈ D ↔ q.2 = ⟨0, by norm_num⟩ := by
  have h := congrArg (q ∈ ·) hc.preimage_range
  simp only [Subtype.range_coe_subtype, ofPred_mem_eq, mem_preimage, mem_prod, mem_univ,
    mem_singleton_iff, true_and, eq_iff_iff] at h
  exact h

/-- The point `c (z, 1 / 2)` of depth `1 / 2` of a collar `c` of `D` lies outside `D`. -/
theorem _root_.TauCeti.IsCollar.apply_half_notMem : c (z, half) ∉ D :=
  apply_half_notMem_of_forall (fun q hq ↦ congrArg Subtype.val ((apply_mem_iff hc q).1 hq)) z

/-- A collar `c` of `D` does not send a point of depth other than `1 / 2` to `c (z, 1 / 2)`. -/
theorem _root_.TauCeti.IsCollar.apply_ne_apply_half {m : D} {t : Ico (0 : ℝ) 1}
    (ht : (t : ℝ) ≠ 1 / 2) : c (m, t) ≠ c (z, half) :=
  fun h ↦ mk_ne_mk_half z ht m (hc.isOpenEmbedding.injective h)

/-- A point of a set `T` met by the collar only at depth `0` lies on the segment
`c ({z} × [0, 1 / 2])` only if it is `z`. -/
private lemma notMem_image_segment {T : Set X} (hT : ∀ q, c q ∈ T → (q.2 : ℝ) = 0) {w : X}
    (hwT : w ∈ T) (hw : w ≠ z) : w ∉ c '' segment z := by
  rintro ⟨q, hq, rfl⟩
  have h0 : q.2 = ⟨0, by norm_num⟩ := Subtype.ext (hT q hwT)
  refine hw ?_
  rw [← hc.apply_zero z, ← hq.1, ← h0]

private lemma preimage_image_segment : c ⁻¹' (c '' segment z) = segment z :=
  hc.isOpenEmbedding.injective.preimage_image _

/-- The collar as a map of triples from the model triple to `spaceTriple z`. -/
private def collarTripleMap : triple z ⟶ spaceTriple (c := c) z :=
  ⟨ComposableArrows.homMk₂
    (TopCat.ofHom ⟨fun q : ↥(segment z)ᶜ ↦ ⟨c q, fun h ↦
      q.property (hc.isOpenEmbedding.injective.mem_set_image.1 h)⟩, by
        have := hc.isOpenEmbedding.continuous; fun_prop⟩)
    (TopCat.ofHom ⟨fun q : ↥({(z, half)}ᶜ : Set (D × Ico (0 : ℝ) 1)) ↦ ⟨c q, fun h ↦
      q.property (hc.isOpenEmbedding.injective h)⟩, by
        have := hc.isOpenEmbedding.continuous; fun_prop⟩)
    (TopCat.ofHom ⟨c, hc.isOpenEmbedding.continuous⟩) rfl rfl⟩

/-- The collar, as a map of the outer pairs of the triples, is the map of pairs induced by `c`. -/
private lemma outerPair_map_collarTripleMap :
    TopTriple.outerPair.map (collarTripleMap hc z) =
      TopPair.ofSubsetMap (X := TopCat.of (D × Ico (0 : ℝ) 1)) (Y := TopCat.of X)
        (B := ({(z, half)}ᶜ : Set (D × Ico (0 : ℝ) 1))) (B' := {c (z, half)}ᶜ)
        (TopCat.ofHom ⟨c, hc.isOpenEmbedding.continuous⟩)
        (fun _ hq h ↦ hq (hc.isOpenEmbedding.injective h)) :=
  TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm

variable {T : Set X} (hDT : D ⊆ T) (hT : ∀ q, c q ∈ T → (q.2 : ℝ) = 0)

/-- The identity of `X` as a map of triples `(X, T, T ∖ {z}) ⟶ (X, X ∖ {p}, X ∖ σ)`, for a set
`T ⊇ D` met by the collar only at depth `0`. -/
private def boundaryTripleMap :
    boundaryTriple (Set.inclusion hDT z : T) ⟶ spaceTriple (c := c) z :=
  ⟨ComposableArrows.homMk₂
    (TopCat.ofHom ⟨fun w : ↥({Set.inclusion hDT z}ᶜ : Set T) ↦ ⟨(w : T),
      notMem_image_segment hc z hT (w : T).property fun h ↦ w.property (Subtype.ext h)⟩, by
        fun_prop⟩)
    (TopCat.ofHom ⟨fun w : T ↦ ⟨w, fun h ↦ apply_half_notMem_of_forall hT z
      (h ▸ w.property)⟩, by fun_prop⟩)
    (𝟙 _) rfl rfl⟩

/-- The inclusion `(D, D ∖ {z}) ⟶ (T, T ∖ {z})` followed by `boundaryTripleMap` is the inclusion
`m ↦ (m, 0)` of the model followed by the collar. -/
private lemma ofSubsetMap_inclusion_comp_innerPair_map_boundaryTripleMap :
    TopPair.ofSubsetMap (X := TopCat.of D) (Y := TopCat.of T) (B := {z}ᶜ)
        (B' := {Set.inclusion hDT z}ᶜ) (TopCat.ofHom (ContinuousMap.inclusion hDT))
        ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2
          (ContinuousMap.preimage_inclusion_singleton hDT z).subset)) ≫
      TopTriple.innerPair.map (boundaryTripleMap hc z hDT hT) =
      boundaryTripleInnerMap z ≫ TopTriple.innerPair.map (collarTripleMap hc z) := by
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, boundaryTripleInnerMap, boundaryMap_fst,
    TopPair.ofSubsetMap_fst]
  ext w
  exact Subtype.ext (hc.apply_zero w).symm

end CollarMaps

section CollarHomology

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
  {c : D × Ico (0 : ℝ) 1 → X} (hc : IsCollar (Subtype.val : D → X) c) (z : D)
include hc

private lemma isClosed_image_segment : IsClosed (c '' segment z) :=
  ((isCompact_segment z).image hc.isOpenEmbedding.continuous).isClosed

omit [T2Space X] in
/-- The collar carries only `(z, 1 / 2)` to `c (z, 1 / 2)`. -/
lemma _root_.TauCeti.IsCollar.preimage_apply_half : c ⁻¹' {c (z, half)} = {(z, half)} := by
  rw [← image_singleton, hc.isOpenEmbedding.injective.preimage_image]

omit [T2Space X] in
/-- The collar, as a map of the outer pairs of the triples, is the map it induces on local
homology. -/
private lemma singularHomologyMap_outerPair_collarTripleMap (k : ℕ) :
    TopPair.singularHomologyMap (TopTriple.outerPair.map (collarTripleMap hc z)) R k =
      localHomologyMap R ⟨c, hc.isOpenEmbedding.continuous⟩ (hc.preimage_apply_half z).subset
        k := by
  rw [localHomologyMap_def, outerPair_map_collarTripleMap]

private instance isIso_singularHomologyMap_outerPair_collarTripleMap (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopTriple.outerPair.map (collarTripleMap hc z)) R k) := by
  rw [singularHomologyMap_outerPair_collarTripleMap]
  exact isIso_localHomologyMap R ⟨c, hc.isOpenEmbedding.continuous⟩ hc.isOpenEmbedding
    (hc.preimage_apply_half z) isClosed_singleton (singleton_subset_iff.2 (mem_range_self _)) k

private lemma isZero_localHomology_image_segment (k : ℕ) :
    IsZero (localHomology R (c '' segment z) k) :=
  have := isIso_localHomologyMap R ⟨c, hc.isOpenEmbedding.continuous⟩ hc.isOpenEmbedding
    (preimage_image_segment hc z) (isClosed_image_segment hc z) (image_subset_range _ _) k
  (isZero_localHomology_segment R z k).of_iso
    (asIso (localHomologyMap R ⟨c, hc.isOpenEmbedding.continuous⟩
      (preimage_image_segment hc z).subset k)).symm

private lemma isIso_singularHomologyδ_spaceTriple (k : ℕ) :
    IsIso ((spaceTriple (c := c) z).singularHomologyδ R (k + 1) k) :=
  isIso_singularHomologyδ_ofSubset_compl R
    (singleton_subset_iff.2 (mem_image_of_mem c (mk_half_mem_segment z))) k
    (isZero_localHomology_image_segment R hc z _) (isZero_localHomology_image_segment R hc z _)

end CollarHomology

end Collar

end CollarModel

/-! ### The collar suspension of local homology -/

section CollarSuspension

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} {c : ↥D × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : ↥D → X) c) (z : ↥D)
include hc

/-- **The collar suspension of local homology.** Let `c : D × [0, 1) → X` be a collar of a subset
`D` of a Hausdorff space `X`, such as the boundary `∂X` of a manifold or an open part of it, and
`z ∈ D`. The local homology of `X` at the point `c (z, 1 / 2)` of the collar is the local homology
of `D` at `z`, one degree down:

`Hₖ₊₁(X, X ∖ {c (z, 1 / 2)}) ≅ Hₖ(D, D ∖ {z})`.

It is the inverse of the map induced by the collar on local homology at `(z, 1 / 2)`, followed by
the connecting morphism of the triple `(D × [0, 1), D × [0, 1) ∖ {(z, 1 / 2)},
D × [0, 1) ∖ {z} × [0, 1 / 2])` and the inverse of the inclusion `m ↦ (m, 0)`. The connecting
morphisms of `(X, ∂X)` are read through it at collared points
(`TauCeti.IsCollar.singularHomologyδ_comp_singularHomologyπ`, and
`TauCeti.IsCollar.singularHomologyδ_comp_singularHomologyπ_of_subset` for a collar of an open part
of `∂X`). No manifold structure is assumed on `X` or on `D`. -/
-- The composite has this type because `TopTriple.outerPair.obj` of `CollarModel.spaceTriple z` and
-- of `CollarModel.triple z` unfold, by the `abbrev`s `TopTriple.outerPair` and
-- `TopTriple.ofSubset`, to the pairs `TopPair.ofSubset {c (z, half)}ᶜ` and
-- `TopPair.ofSubset {(z, half)}ᶜ` of local homology.
def IsCollar.localHomologySuccIso (k : ℕ) :
    localHomology R {c (z, CollarModel.half)} (k + 1) ≅ localHomology R ({z} : Set ↥D) k :=
  (asIso (TopPair.singularHomologyMap
      (TopTriple.outerPair.map (CollarModel.collarTripleMap hc z)) R (k + 1))).symm ≪≫
    CollarModel.localHomologySuccIso R z k

open CollarModel in
/-- `TauCeti.IsCollar.localHomologySuccIso` as the composite of the inverse of the collar on local
homology at `c (z, 1 / 2)`, the connecting morphism of the model triple, and the inverse of the
inclusion `m ↦ (m, 0)`. -/
private lemma localHomologySuccIso_hom (k : ℕ) :
    (hc.localHomologySuccIso R z k).hom =
      inv (TopPair.singularHomologyMap (TopTriple.outerPair.map (collarTripleMap hc z)) R (k + 1)) ≫
        (triple z).singularHomologyδ R (k + 1) k rfl ≫
          inv (TopPair.singularHomologyMap (boundaryTripleInnerMap z) R k) :=
  rfl

/-- **The collar suspension in the model.** The map induced by the collar on local homology at
`(z, 1 / 2)`, followed by the collar suspension, is the suspension of the model `D × [0, 1)`
(`TauCeti.CollarModel.localHomologySuccIso`). -/
@[reassoc]
theorem IsCollar.localHomologyMap_comp_localHomologySuccIso_hom (k : ℕ) :
    localHomologyMap R ⟨c, hc.isOpenEmbedding.continuous⟩ (hc.preimage_apply_half z).subset
        (k + 1) ≫ (hc.localHomologySuccIso R z k).hom =
      (CollarModel.localHomologySuccIso R z k).hom := by
  rw [← CollarModel.singularHomologyMap_outerPair_collarTripleMap R hc z,
    IsCollar.localHomologySuccIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, IsIso.hom_inv_id_assoc]

variable {T : Set X} (hDT : D ⊆ T) (hT : ∀ q, c q ∈ T → (q.2 : ℝ) = 0)

open CollarModel in
/-- **The connecting morphism of `(X, T, T ∖ {z})` at a collared point**, for a set `T ⊇ D` which
the collar meets only at depth `0`, so that `D` is open in `T`: restriction to the local homology
of `X` at `p = c (z, 1 / 2)`, followed by `TauCeti.IsCollar.localHomologySuccIso` and the inclusion
of `D` into `T`. -/
private lemma singularHomologyδ_boundaryTriple (k : ℕ) :
    (boundaryTriple (Set.inclusion hDT z : T)).singularHomologyδ R (k + 1) k =
      TopPair.singularHomologyMap (TopTriple.outerPair.map (boundaryTripleMap hc z hDT hT)) R
          (k + 1) ≫
        (hc.localHomologySuccIso R z k).hom ≫ localHomologyMap R (ContinuousMap.inclusion hDT)
          (T := {Set.inclusion hDT z})
          (ContinuousMap.preimage_inclusion_singleton hDT z).subset k := by
  rw [localHomologySuccIso_hom]
  have hΨ := TopTriple.singularHomologyδ_naturality (boundaryTripleMap hc z hDT hT) R (k + 1) k
  have hΦ := TopTriple.singularHomologyδ_naturality (collarTripleMap hc z) R (k + 1) k
  -- The inclusion of `D` into `T` followed by the identity of `X` is the inclusion `m ↦ (m, 0)`
  -- followed by the collar.
  have hinner : localHomologyMap R (ContinuousMap.inclusion hDT)
        (T := {Set.inclusion hDT z}) (ContinuousMap.preimage_inclusion_singleton hDT z).subset k ≫
      TopPair.singularHomologyMap (TopTriple.innerPair.map (boundaryTripleMap hc z hDT hT)) R k =
      TopPair.singularHomologyMap (boundaryTripleInnerMap z) R k ≫
        TopPair.singularHomologyMap (TopTriple.innerPair.map (collarTripleMap hc z)) R k := by
    rw [localHomologyMap_def, ← TopPair.singularHomologyMap_comp,
      ← TopPair.singularHomologyMap_comp,
      ofSubsetMap_inclusion_comp_innerPair_map_boundaryTripleMap hc z hDT hT]
  -- All the maps of the inner pairs are isomorphisms.
  have := isIso_singularHomologyδ_spaceTriple R hc z k
  have : IsIso ((triple z).singularHomologyδ R (k + 1) k rfl ≫
      TopPair.singularHomologyMap (TopTriple.innerPair.map (collarTripleMap hc z)) R k) := by
    rw [hΦ]
    infer_instance
  have := IsIso.of_isIso_comp_left ((triple z).singularHomologyδ R (k + 1) k rfl)
    (TopPair.singularHomologyMap (TopTriple.innerPair.map (collarTripleMap hc z)) R k)
  -- By excision, as `D` is open in `T`.
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding R (ContinuousMap.inclusion hDT)
    (IsOpenEmbedding.inclusion hDT (by simpa using hc.isOpen_preimage_range_of_forall hT))
    (b := Set.inclusion hDT z) rfl
    (ContinuousMap.preimage_inclusion_singleton hDT z).subset k
  have : IsIso (localHomologyMap R (ContinuousMap.inclusion hDT)
        (T := {Set.inclusion hDT z}) (ContinuousMap.preimage_inclusion_singleton hDT z).subset k ≫
      TopPair.singularHomologyMap (TopTriple.innerPair.map (boundaryTripleMap hc z hDT hT)) R
        k) := by
    rw [hinner]
    infer_instance
  have := IsIso.of_isIso_comp_left (localHomologyMap R (ContinuousMap.inclusion hDT)
    (T := {Set.inclusion hDT z}) (ContinuousMap.preimage_inclusion_singleton hDT z).subset k)
    (TopPair.singularHomologyMap (TopTriple.innerPair.map (boundaryTripleMap hc z hDT hT)) R k)
  rw [← cancel_mono
    (TopPair.singularHomologyMap (TopTriple.innerPair.map (boundaryTripleMap hc z hDT hT)) R k)]
  simp only [Category.assoc]
  rw [hinner, IsIso.inv_hom_id_assoc, hΦ, IsIso.inv_hom_id_assoc, hΨ]

/-- **The connecting morphism of `(X, ∂X)` at a point with a local collar.** Let `D` be a part of
the boundary `∂X = X ∖ S`, collared in `X` by a collar `c` whose points of positive depth lie
outside `∂X`, as for a local collar in the sense of M. Brown (`TauCeti.IsLocallyCollaredAt`); such
a `D` is open in `∂X` (`TauCeti.IsCollar.isOpen_preimage_range_of_forall`). For
`z ∈ D`, the connecting morphism `Hₖ₊₁(X, ∂X) ⟶ Hₖ(∂X)`, followed by the passage to the local
homology `Hₖ(∂X, ∂X ∖ {z})`, is the restriction to the local homology of `X` at the point
`c (z, 1 / 2)`, followed by the collar suspension `TauCeti.IsCollar.localHomologySuccIso` and the
inclusion of `D` into `∂X`. So the local image of the boundary of a relative class at `z` is
determined by the local image of the class at one point of any local collar above `z`. -/
@[reassoc]
theorem IsCollar.singularHomologyδ_comp_singularHomologyπ_of_subset {S : Set X} (hDS : D ⊆ Sᶜ)
    (hS : ∀ q, c q ∈ Sᶜ → (q.2 : ℝ) = 0) (k : ℕ) :
    (TopPair.ofSubset (X := TopCat.of X) Sᶜ).singularHomologyδ R (k + 1) k rfl ≫
        (TopPair.ofSubset ({Set.inclusion hDS z}ᶜ : Set (TopCat.of ↥Sᶜ))).singularHomologyπ R k =
      localHomologyRestriction R
          (singleton_subset_iff.2
            (notMem_compl_iff.1 (CollarModel.apply_half_notMem_of_forall hS z))) (k + 1) ≫
        (hc.localHomologySuccIso R z k).hom ≫ localHomologyMap R (ContinuousMap.inclusion hDS)
          (T := {Set.inclusion hDS z})
          (ContinuousMap.preimage_inclusion_singleton hDS z).subset k := by
  have houter : TopPair.singularHomologyMap
      (TopTriple.outerPair.map (CollarModel.boundaryTripleMap hc z hDS hS)) R (k + 1) =
      localHomologyRestriction R
        (singleton_subset_iff.2 (notMem_compl_iff.1 (CollarModel.apply_half_notMem_of_forall hS z)))
        (k + 1) := by
    rw [localHomologyRestriction_def]
    exact congrArg (TopPair.singularHomologyMap · _ _)
      (TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm)
  rw [← houter]
  -- The inner pair of `boundaryTriple z` unfolds, by the `abbrev`s `TopTriple.innerPair` and
  -- `TopTriple.of`, to `TopPair.ofSubset ({z}ᶜ : Set ∂X)`, and the outer pair of `spaceTriple z`
  -- unfolds, by `TopTriple.outerPair` and `TopTriple.ofSubset`, to `TopPair.ofSubset {p}ᶜ`. So the
  -- connecting morphism of the triple `boundaryTriple z` is the one of the pair `(X, ∂X)` followed
  -- by passage to local homology.
  exact (TopTriple.singularHomologyδ_eq_comp_singularHomologyπ
    (CollarModel.boundaryTriple (Set.inclusion hDS z : ↥Sᶜ)) R (k + 1) k).symm.trans
      (singularHomologyδ_boundaryTriple R hc z hDS hS k)

omit hc in
open CollarModel in
/-- In the model `D × [0, 1)`, the connecting morphism of the model triple, read through the
inclusion `m ↦ (m, 0)`, sends the class of the path `t ↦ (z, τ t)`, which crosses depth `1 / 2`
upwards, to minus the class of the point `z`: its boundary is `[(z, τ 1)] - [(z, τ 0)]`, where
`(z, τ 1)` lies above the segment `{z} × [0, 1 / 2]` and `(z, τ 0)` is joined to `(z, 0)` below
depth `1 / 2`. -/
private lemma cubeRelClass_pathPairHom_triple_singularHomologyδ
    (τ : C(unitInterval, Ico (0 : ℝ) 1)) (h₀ : (τ 0 : ℝ) < 1 / 2) (h₁ : 1 / 2 < (τ 1 : ℝ)) :
    cubeRelClass R ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of (↥D × Ico (0 : ℝ) 1)) ⟨fun t ↦ (z, τ t), by fun_prop⟩
          (mk_ne_mk_half z h₀.ne z) (mk_ne_mk_half z h₁.ne' z)) R 1 ≫
        (triple z).singularHomologyδ R (0 + 1) 0 rfl ≫
          inv (TopPair.singularHomologyMap (boundaryTripleInnerMap z) R 0) =
      -localHomologyPointClass R ({z} : Set ↥D) z := by
  set σ : C(unitInterval, ↥D × Ico (0 : ℝ) 1) := ⟨fun t ↦ (z, τ t), by fun_prop⟩
  have hσ₀ : σ 0 ∈ ({(z, half)}ᶜ : Set (↥D × Ico (0 : ℝ) 1)) := mk_ne_mk_half z h₀.ne z
  have hσ₁ : σ 1 ∈ ({(z, half)}ᶜ : Set (↥D × Ico (0 : ℝ) 1)) := mk_ne_mk_half z h₁.ne' z
  have hb : ((z, bottom) : ↥D × Ico (0 : ℝ) 1) ∈ ({(z, half)}ᶜ : Set (↥D × Ico (0 : ℝ) 1)) :=
    bottom_notMem_singleton z z
  have hjoin : Joined (⟨σ 0, hσ₀⟩ : ↥({(z, half)}ᶜ : Set (↥D × Ico (0 : ℝ) 1))) ⟨_, hb⟩ := by
    refine ⟨⟨⟨fun s ↦ ⟨(z, ⟨(1 - s) * τ 0, mul_nonneg (by linarith [s.property.2])
      (τ 0).property.1, lt_of_le_of_lt (mul_le_of_le_one_left (τ 0).property.1
        (by linarith [s.property.1])) (τ 0).property.2⟩), fun h ↦ ?_⟩, by fun_prop⟩, ?_, ?_⟩⟩
    · have := congrArg (fun q : ↥D × Ico (0 : ℝ) 1 ↦ (q.2 : ℝ)) h
      simp only [coe_half] at this
      nlinarith [s.property.1, s.property.2, (τ 0).property.1]
    · exact Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [σ])))
    · exact Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [bottom])))
  have hσ₁' : σ 1 ∈ (segment z)ᶜ := fun h ↦ by
    have := h.2
    simp only [σ, ContinuousMap.coe_mk] at this
    linarith
  rw [TopTriple.singularHomologyδ_eq_comp_singularHomologyπ (triple z) R 1 0]
  have hδ := cubeRelClass_singularHomologyMap_pathPairHom_singularHomologyδ R
    (X := TopCat.of (↥D × Ico (0 : ℝ) 1)) σ hσ₀ hσ₁
  have hzero := TopPair.singularHomology₀Section_comp_singularHomologyπ
    (TopTriple.innerPair.obj (triple z)) R ⟨σ 1, hσ₁'⟩
  have hpt := TopPair.singularHomology₀Section_singularHomologyMap
    (TopPair.ofSubset ({z}ᶜ : Set (TopCat.of ↥D))) R (boundaryMap z) z ⟨_, hb⟩
    (by rw [boundaryMap_fst]; rfl)
  -- The remaining steps are the associativity and cancellation of composites, stated for
  -- abstract morphisms: the composites above are well typed only up to unfolding the pairs of
  -- the model triple, which blocks rewriting them in place.
  have assemble : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ : A} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (d : X₂ ⟶ X₃)
      (p : X₃ ⟶ X₄) (i : X₄ ⟶ X₅) (s : X₀ ⟶ X₃),
      a ≫ b ≫ d = s → a ≫ b ≫ (d ≫ p) ≫ i = (s ≫ p) ≫ i := by
    intro _ _ _ _ _ _ a b d p i s h
    rw [← h]
    simp only [Category.assoc]
  have cancel : ∀ {Y₀ Y₁ Y₂ Y₃ : A} (s₁ s₀ : Y₀ ⟶ Y₁) (p : Y₁ ⟶ Y₂) (m : Y₃ ⟶ Y₂) [IsIso m]
      (q : Y₀ ⟶ Y₃), s₁ ≫ p = 0 → s₀ ≫ p = q ≫ m → ((s₁ - s₀) ≫ p) ≫ inv m = -q := by
    intro _ _ _ _ s₁ s₀ p m _ q h₁ h₀
    rw [Preadditive.sub_comp, h₁, h₀, zero_sub, Preadditive.neg_comp, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  refine (assemble _ _ _ _ _ _ hδ).trans ((cancel _ _ _ _ _ hzero
    ((congrArg (· ≫ _) (singularHomology₀Section_eq_of_joined R hjoin)).trans hpt.symm)).trans ?_)
  -- `rw` closes the goal by `rfl`: the inner pair `TopTriple.innerPair.obj (boundaryTriple z)` of
  -- the projection is `TopPair.ofSubset ({z}ᶜ : Set ↥D)` after unfolding the `abbrev`s
  -- `TopTriple.innerPair` and `TopTriple.of`, as for `boundaryTripleInnerMap`.
  rw [localHomologyPointClass_def]

open CollarModel in
/-- **The collar suspension of a path up the collar.** Let `c` be a collar of a subset `D` and
`z ∈ D`, and let `τ` be a path of depths with `τ 0 < 1 / 2 < τ 1`. The class in
`H₁(X, X ∖ {c (z, 1 / 2)})` of the path `t ↦ c (z, τ t)`, which runs up the collar above `z`
through `c (z, 1 / 2)`, away from `D`, is carried by the collar suspension
`TauCeti.IsCollar.localHomologySuccIso` to minus the class of the point `z` in
`H₀(D, D ∖ {z})`. -/
theorem IsCollar.cubeRelClass_pathPairHom_localHomologySuccIso_hom
    (τ : C(unitInterval, Ico (0 : ℝ) 1)) (h₀ : (τ 0 : ℝ) < 1 / 2) (h₁ : 1 / 2 < (τ 1 : ℝ)) :
    cubeRelClass R ≫ TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of X) (B := {c (z, half)}ᶜ)
          ⟨fun t ↦ c (z, τ t), hc.isOpenEmbedding.continuous.comp (by fun_prop)⟩
          (hc.apply_ne_apply_half z h₀.ne) (hc.apply_ne_apply_half z h₁.ne')) R 1 ≫
        (hc.localHomologySuccIso R z 0).hom =
      -localHomologyPointClass R ({z} : Set ↥D) z := by
  -- The collar carries the class of the model path `σ : t ↦ (z, τ t)` to the given class.
  set σ : C(unitInterval, ↥D × Ico (0 : ℝ) 1) := ⟨fun t ↦ (z, τ t), by fun_prop⟩
  have hσ₀ : σ 0 ∈ ({(z, half)}ᶜ : Set (↥D × Ico (0 : ℝ) 1)) := mk_ne_mk_half z h₀.ne z
  have hσ₁ : σ 1 ∈ ({(z, half)}ᶜ : Set (↥D × Ico (0 : ℝ) 1)) := mk_ne_mk_half z h₁.ne' z
  have hcol : pathPairHom (X := TopCat.of (↥D × Ico (0 : ℝ) 1)) σ hσ₀ hσ₁ ≫
      TopTriple.outerPair.map (collarTripleMap hc z) =
      pathPairHom (X := TopCat.of X) (B := {c (z, half)}ᶜ)
        ⟨fun t ↦ c (z, τ t), hc.isOpenEmbedding.continuous.comp (by fun_prop)⟩
        (hc.apply_ne_apply_half z h₀.ne) (hc.apply_ne_apply_half z h₁.ne') := by
    rw [outerPair_map_collarTripleMap]
    exact pathPairHom_comp_ofSubsetMap (X := TopCat.of (↥D × Ico (0 : ℝ) 1))
      (B := ({(z, half)}ᶜ : Set (↥D × Ico (0 : ℝ) 1))) σ hσ₀ hσ₁ _ _
  have hMc : TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of (↥D × Ico (0 : ℝ) 1)) σ hσ₀ hσ₁) R 1 ≫
      TopPair.singularHomologyMap (TopTriple.outerPair.map (collarTripleMap hc z)) R (0 + 1) =
      TopPair.singularHomologyMap (pathPairHom (X := TopCat.of X) (B := {c (z, half)}ᶜ)
        ⟨fun t ↦ c (z, τ t), hc.isOpenEmbedding.continuous.comp (by fun_prop)⟩
        (hc.apply_ne_apply_half z h₀.ne) (hc.apply_ne_apply_half z h₁.ne')) R 1 :=
    (TopPair.singularHomologyMap_comp _ R _ 1).symm.trans
      (congrArg (TopPair.singularHomologyMap · R 1) hcol)
  rw [localHomologySuccIso_hom]
  -- `erw`: the class lives in degree `1` and the collar map in degree `0 + 1`, and the outer pair
  -- of the model triple is `TopPair.ofSubset {(z, 1 / 2)}ᶜ` only after unfolding.
  erw [← hMc, Category.assoc, IsIso.hom_inv_id_assoc]
  exact cubeRelClass_pathPairHom_triple_singularHomologyδ R z τ h₀ h₁

end CollarSuspension

section GlobalCollar

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X : Type w} [TopologicalSpace X] [T2Space X] {S : Set X} {c : ↥Sᶜ × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : ↥Sᶜ → X) c) (z : ↥Sᶜ)

/-- **The connecting morphism of `(X, ∂X)` at a collared point.** For a collar `c` of the
complement `∂X = X ∖ S`, the connecting morphism `Hₖ₊₁(X, ∂X) ⟶ Hₖ(∂X)`, followed by the passage
to the local homology `Hₖ(∂X, ∂X ∖ {z})`, is the restriction to the local homology of `X` at the
point `c (z, 1 / 2)` followed by the collar suspension
`TauCeti.IsCollar.localHomologySuccIso`. So the local image of the boundary of a relative class at
a point `z` of `∂X` is determined by the local image of the class at one interior point of the
collar above `z`. -/
@[reassoc]
theorem IsCollar.singularHomologyδ_comp_singularHomologyπ (k : ℕ) :
    (TopPair.ofSubset (X := TopCat.of X) Sᶜ).singularHomologyδ R (k + 1) k rfl ≫
        (TopPair.ofSubset ({z}ᶜ : Set (TopCat.of ↥Sᶜ))).singularHomologyπ R k =
      localHomologyRestriction R
          (singleton_subset_iff.2 (notMem_compl_iff.1 (hc.apply_half_notMem z))) (k + 1) ≫
        (hc.localHomologySuccIso R z k).hom := by
  refine (hc.singularHomologyδ_comp_singularHomologyπ_of_subset R z (subset_refl Sᶜ)
    (fun q hq ↦ hc.apply_mem_range_iff.1 (by rwa [Subtype.range_coe])) k).trans ?_
  -- The inclusion of `∂X` into itself is the identity.
  have hid : localHomologyMap R (ContinuousMap.inclusion (subset_refl Sᶜ))
      (T := {Set.inclusion (subset_refl Sᶜ) z})
      (ContinuousMap.preimage_inclusion_singleton (subset_refl Sᶜ) z).subset k = 𝟙 _ :=
    localHomologyMap_eq_id R (ContinuousMap.ext fun _ ↦ rfl) _ k
  rw [hid, Category.comp_id]

end GlobalCollar

/-! ### The boundary of a relative class with generating interior local classes -/

section Coefficients

variable {X : Type w} [TopologicalSpace X] [T2Space X] {Λ : Type w} [Ring Λ] (R : ModuleCat.{w} Λ)
  {n : ℕ}

/-- **The local image of a boundary at a collared point**, elementwise: for a collar `c` of the
complement `∂X = X ∖ S`, the image of `∂γ ∈ Hₙ(∂X; R)` in the local homology of `∂X` at `z` is the
collar suspension of the image of `γ ∈ Hₙ₊₁(X, ∂X; R)` in the local homology of `X` at
`c (z, 1 / 2)`. -/
theorem IsCollar.singularHomologyToLocalHomology_singularHomologyδ {S : Set X}
    {c : ↥Sᶜ × Ico (0 : ℝ) 1 → X} (hc : IsCollar (Subtype.val : ↥Sᶜ → X) c) (z : ↥Sᶜ)
    (γ : (localHomology R S (n + 1) : ModuleCat.{w} Λ)) :
    singularHomologyToLocalHomology R z n
        ((TopPair.ofSubset (X := TopCat.of X) Sᶜ).singularHomologyδ R (n + 1) n rfl γ) =
      (hc.localHomologySuccIso R z n).hom
        (localHomologyRestriction R
          (singleton_subset_iff.2 (notMem_compl_iff.1 (hc.apply_half_notMem z))) (n + 1) γ) :=
  (singularHomologyToLocalHomology_eq_singularHomologyπ _ z _).trans
    (congrArg (fun φ ↦ φ.hom γ) (hc.singularHomologyδ_comp_singularHomologyπ R z n))

/-- **The local image of a boundary at a point with a local collar**, elementwise: for a collar
`c` of a part `D` of the complement `∂X = X ∖ S`, whose points of positive depth lie outside
`∂X`, and `z ∈ D`, the image of `∂γ ∈ Hₙ(∂X; R)` in the local homology of `∂X` at `z` is the image,
under the inclusion of `D` into `∂X`, of the collar suspension of the image of
`γ ∈ Hₙ₊₁(X, ∂X; R)` in the local homology of `X` at `c (z, 1 / 2)`. -/
theorem IsCollar.singularHomologyToLocalHomology_singularHomologyδ_of_subset {S D : Set X}
    {c : ↥D × Ico (0 : ℝ) 1 → X} (hc : IsCollar (Subtype.val : ↥D → X) c) (z : ↥D)
    (hDS : D ⊆ Sᶜ) (hS : ∀ q, c q ∈ Sᶜ → (q.2 : ℝ) = 0)
    (γ : (localHomology R S (n + 1) : ModuleCat.{w} Λ)) :
    singularHomologyToLocalHomology R (Set.inclusion hDS z) n
        ((TopPair.ofSubset (X := TopCat.of X) Sᶜ).singularHomologyδ R (n + 1) n rfl γ) =
      localHomologyMap R (ContinuousMap.inclusion hDS) (T := {Set.inclusion hDS z})
        (ContinuousMap.preimage_inclusion_singleton hDS z).subset n
        ((hc.localHomologySuccIso R z n).hom
          (localHomologyRestriction R (singleton_subset_iff.2 (notMem_compl_iff.1
            (CollarModel.apply_half_notMem_of_forall hS z))) (n + 1) γ)) :=
  (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ _).trans
    (congrArg (fun φ ↦ φ.hom γ)
      (hc.singularHomologyδ_comp_singularHomologyπ_of_subset R z hDS hS n))

/-- **The boundary of a relative class generating at every point of a subset with collared
complement is a fundamental class of the complement.** Let `X` be a Hausdorff space, `S ⊆ X` a
subset whose complement `∂X = Sᶜ` is collared (`IsCollared (Subtype.val : ↥(Sᶜ) → X)`), and `R` a
module over a ring `Λ`. If the image of `γ ∈ Hₙ₊₁(X, ∂X; R)` in the local homology
`Hₙ₊₁(X, X ∖ {p}; R)` generates that `Λ`-module at every point `p` of `S`, then the connecting
morphism `Hₙ₊₁(X, ∂X; R) ⟶ Hₙ(∂X; R)` sends `γ` to a fundamental class of `∂X`.

No manifold structure is used, on `S` or on `∂X`: the collar identifies the local homology of `∂X`
at `z` with that of `X` at a point of `S` one dimension up. For integral coefficients and
`S = range ι` this gives
`TauCeti.HomologicalOrientation.isFundamentalClass_singularHomologyδ_fundamentalClassRel`. With
coefficients in a Dedekind-finite ring whose only unit is `1`, such as `ZMod 2`, it applies to the
fundamental class relative to the boundary of
`TauCeti.existsUnique_span_localHomologyRestriction_range_eq_top`, with no orientation. -/
theorem isFundamentalClass_singularHomologyδ_of_forall_span_eq_top {S : Set X}
    (hS : IsCollared (Subtype.val : ↥(Sᶜ) → X))
    {γ : (localHomology R S (n + 1) : ModuleCat.{w} Λ)}
    (hγ : ∀ p (hp : p ∈ S),
      Submodule.span Λ {localHomologyRestriction R (singleton_subset_iff.2 hp) (n + 1) γ} = ⊤) :
    IsFundamentalClass (M := ↥(Sᶜ : Set X)) (n := n)
      ((TopPair.ofSubset (X := TopCat.of X) Sᶜ).singularHomologyδ R (n + 1) n rfl γ) := by
  refine (isFundamentalClass_iff _).2 fun z ↦ ?_
  obtain ⟨c, hc⟩ := isCollared_iff.1 hS
  rw [hc.singularHomologyToLocalHomology_singularHomologyδ]
  exact (ModuleCat.span_singleton_apply_eq_top_iff (hc.localHomologySuccIso R z n).hom).2
    (hγ _ (notMem_compl_iff.1 (hc.apply_half_notMem z)))

end Coefficients

/-! ### The boundary of the relative fundamental class -/

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
  (o : HomologicalOrientation M E (n + 1)) (hn : finrank ℝ E = n + 1) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f)

/-- **The boundary of the relative fundamental class is a fundamental class of the boundary.**
Let `X` be a compact Hausdorff space containing an oriented `(n + 1)`-manifold `M` as an open
subset `ι(M)`, whose complement `∂X` is collared. The connecting morphism
`Hₙ₊₁(X, ∂X; ℤ) ⟶ Hₙ(∂X; ℤ)` sends the relative fundamental class `[X, ∂X]` to a fundamental class
of `∂X`: its image in the local homology `Hₙ(∂X, ∂X ∖ {z}; ℤ)` generates that group at every point
`z` of the boundary. -/
theorem isFundamentalClass_singularHomologyδ_fundamentalClassRel :
    IsFundamentalClass (M := ↥((range ι)ᶜ : Set X)) (n := n)
      ((TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1) n rfl (o.fundamentalClassRel hn hι hιf hf)) :=
  isFundamentalClass_singularHomologyδ_of_forall_span_eq_top _
    ((by rw [hιf, compl_compl] : range f = (range ι)ᶜ) ▸ hf.subtypeVal_range) fun _ hp ↦
    (isLocalOrientation_iff_span_eq_top _ _ _).1
      (o.isLocalOrientation_localHomologyRestriction_fundamentalClassRel hn hι hιf hf hp)

end HomologicalOrientation

end TauCeti
