/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ConvolutionIdentity
public import TauCeti.RepresentationTheory.Automorphic.Form
public import TauCeti.RepresentationTheory.Continuous.LpKoopman.RightTranslation
public import TauCeti.MeasureTheory.Constructions.BorelSpace.OrbitQuotient
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.InvariantFunction
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Weighted
import TauCeti.MeasureTheory.Group.Convolution.RightRegularIntegral
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.RepresentationTheory.Continuous.Integrated.Adelic
import TauCeti.RepresentationTheory.Continuous.InvariantComplement
import TauCeti.Topology.Algebra.Group.Quotient.Periodic

/-!
# Classes of automorphic functions in `Lᵖ(Γ \ (G × D))`

Let `G` be the archimedean group and `D` the group of finite adelic points, let `Γ` be a closed
subgroup of `G × D` and `ν` a right invariant measure on `Γ \ (G × D)`, finite on compact sets. This
file studies the classes in `Lᵖ(Γ \ (G × D), ν)` that are represented by a smooth function of finite
level on `G × D`, left invariant under `Γ`, finite under the maximal compact subgroup `K` of `G`,
and finite under the centre of the enveloping algebra. They form the subspace
`automorphicLp I Γ p ν K`.
No condition on the growth of the function is imposed besides integrability of `|f|ᵖ`. If
`Γ \ (G × D)` is compact and `ν` is finite, then the functions concerned are the automorphic forms.

The main result is that this subspace is compatible with the representation theory of
`Lᵖ(Γ \ (G × D))`: for `p < ∞`, every bounded operator that commutes with right translation maps it
to itself. An example is the orthogonal projection of `L²` to a closed invariant subspace. The proof
is by Harish-Chandra's theorem. Let `f` represent the class `u`. There is a test function `α` on `G`
with `f = f * α`, and with the normalised indicator `e_J` of a level `J` of `f` this says that `u`
is fixed by the operator `R(α ⊗ e_J)`, the integral of right translations against `α ⊗ e_J`. An
operator `T` that commutes with right translation commutes with `R(α ⊗ e_J)`, so that `T u` is fixed
by it as well. The operator is smoothing, hence `T u` is represented by a smooth function of level
`J`. The derivatives of `f` and of this function are given by the same operators `R(β ⊗ e_J)`,
hence elements of the enveloping algebra that annihilate `f` annihilate it too.

## Main definitions

* `TauCeti.adelicSmoothFunctions.leftInvariantMemLp I Γ p ν`: the left `Γ`-invariant smooth
  functions of finite level with `|f|ᵖ` integrable over `Γ \ (G × D)`.
* `TauCeti.adelicSmoothFunctions.toLp I Γ p ν`: the map from these functions to `Lᵖ(Γ \ (G × D))`.
* `TauCeti.adelicSmoothFunctions.automorphicLp I Γ p ν K`: the classes of those functions that are
  finite under `K` and the centre of the enveloping algebra.
* `TauCeti.adelicSmoothFunctions.automorphicLpSubrepresentation I Γ p ν K`: this space with the
  action of the normalizer of `K` and of `D` by right translation.

## Main results

* `TauCeti.adelicSmoothFunctions.toLp_injective`: the map to `Lᵖ` is injective for `ν ≠ 0`, and
  `TauCeti.adelicSmoothFunctions.toLp_rightTranslate`: it commutes with right translation.
* `TauCeti.adelicSmoothFunctions.lpRightTranslation_mem_automorphicLp`: right translation by
  `(a, t)` takes `automorphicLp` for `K` to `automorphicLp` for `a K a⁻¹`.
* `TauCeti.adelicSmoothFunctions.exists_integral_smul_lpRightTranslation_eq`: a class in
  `automorphicLp`, for `p < ∞` and `K` the maximal compact subgroup of a reductive group `G`, is
  fixed by the integral of right translations against some continuous function of compact support.
* `TauCeti.adelicSmoothFunctions.apply_mem_automorphicLp`: bounded operators that commute
  with right translation preserve `automorphicLp`, for the same `p` and `K`.
* `TauCeti.adelicSmoothFunctions.starProjection_mem_automorphicLp`: orthogonal projections to closed
  invariant subspaces of `L²(Γ \ (G × D))` preserve `automorphicLp`, for the same `K`.
* `TauCeti.adelicSmoothFunctions.mem_leftInvariantMemLp_of_compactSpace`: on a compact quotient
  every left `Γ`-invariant smooth function of finite level has a class in `Lᵖ`.
* `TauCeti.adelicSmoothFunctions.mem_automorphicLp_iff_of_compactSpace`: on a compact quotient the
  classes in `automorphicLp` are those of the automorphic forms.

## References

* Harish-Chandra, *Automorphic forms on semisimple Lie groups*, Lecture Notes in Mathematics 62,
  Springer (1968), Chapter I.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure
  Math. 33, Part 1 (1979), 189–202, §§1.8 and 4.6.
-/

public section

noncomputable section

open LocallyConstant MeasureTheory Measure MulAction Set
open TauCeti.UniversalEnvelopingAlgebra
open scoped CompactlySupported ContRepresentation ContDiff ENNReal Manifold Pointwise TensorProduct

namespace TauCeti.adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {Γ : Subgroup (G × D)} {f g : adelicSmoothFunctions I G D}

/-! ### Left-invariant functions on the orbit space -/

/-- A left `Γ`-invariant function may be evaluated at the representative of an orbit. -/
theorem apply_out_mk (hf : f ∈ leftInvariant I Γ) (x : G × D) :
    f.val (Quotient.mk (orbitRel Γ (G × D)) x).out = f.val x :=
  TauCeti.MulAction.apply_out_mk_of_smul_invariant (G := Γ) (F := f.val)
    (fun γ x ↦ mem_leftInvariant_iff.1 hf γ γ.property x) x

/-- Right translation by `y` on the orbit space is right multiplication by `y` on
representatives, for a left `Γ`-invariant function. -/
theorem apply_out_op_smul (hf : f ∈ leftInvariant I Γ) (y : G × D)
    (q : orbitRel.Quotient Γ (G × D)) :
    f.val (MulOpposite.op y • q).out = f.val (q.out * y) := by
  simpa using (TauCeti.MulAction.apply_smul_out_of_smul_invariant (G := Γ) (F := f.val)
    (fun γ x ↦ mem_leftInvariant_iff.1 hf γ γ.property x) (MulOpposite.op y) q).symm

/-- If `Γ \ (G × D)` is compact, then left `Γ`-invariant smooth functions of finite level are
bounded. -/
theorem exists_forall_norm_le_of_compactSpace [CompactSpace (orbitRel.Quotient Γ (G × D))]
    [ContinuousConstSMul D D] (hf : f ∈ leftInvariant I Γ) : ∃ C, ∀ x, ‖f.val x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Γ.isCompact_range_of_forall_mul_eq
    (fun γ x ↦ mem_leftInvariant_iff.1 hf γ γ.property x)
    (adelicSmoothFunctions.continuous f)).isBounded.exists_norm_le
  exact ⟨C, fun x ↦ hC _ (mem_range_self x)⟩

variable [MeasurableSpace G] [MeasurableSpace D] {p : ℝ≥0∞}
  {ν : Measure (orbitRel.Quotient Γ (G × D))}

variable (I Γ p ν) in
/-- The left `Γ`-invariant smooth functions of finite level that define a class in
`Lᵖ(Γ \ (G × D), ν)`. -/
def leftInvariantMemLp : Submodule ℂ (adelicSmoothFunctions I G D) where
  carrier := {f | f ∈ leftInvariant I Γ ∧
    MemLp (fun q : orbitRel.Quotient Γ (G × D) ↦ f.val q.out) p ν}
  zero_mem' := ⟨zero_mem _, MemLp.zero'⟩
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1, hf.2.const_smul c⟩

/-- Membership in `leftInvariantMemLp` is left invariance together with integrability of `|f|ᵖ`. -/
theorem mem_leftInvariantMemLp_iff : f ∈ leftInvariantMemLp I Γ p ν ↔ f ∈ leftInvariant I Γ ∧
    MemLp (fun q : orbitRel.Quotient Γ (G × D) ↦ f.val q.out) p ν :=
  Iff.rfl

variable (I Γ p ν) in
/-- The class in `Lᵖ(Γ \ (G × D), ν)` of a left `Γ`-invariant smooth function of finite level. -/
def toLp : leftInvariantMemLp I Γ p ν →ₗ[ℂ] Lp ℂ p ν where
  toFun f := MemLp.toLp (fun q ↦ f.val.val q.out) (mem_leftInvariantMemLp_iff.1 f.property).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The class of `f` is represented by `f`, evaluated at representatives of the orbits. -/
theorem coeFn_toLp (f : leftInvariantMemLp I Γ p ν) :
    toLp I Γ p ν f =ᵐ[ν] fun q ↦ f.val.val q.out :=
  MemLp.coeFn_toLp (mem_leftInvariantMemLp_iff.1 f.property).2

/-- A class that is represented by the left `Γ`-invariant function `f` is the class of `f`. -/
theorem exists_toLp_eq (hf : f ∈ leftInvariant I Γ) {u : Lp ℂ p ν}
    (hu : u =ᵐ[ν] fun q ↦ f.val q.out) :
    ∃ h : f ∈ leftInvariantMemLp I Γ p ν, toLp I Γ p ν ⟨f, h⟩ = u :=
  have h := mem_leftInvariantMemLp_iff.2 ⟨hf, (memLp_congr_ae hu).1 (Lp.memLp u)⟩
  ⟨h, Lp.ext ((coeFn_toLp ⟨f, h⟩).trans hu.symm)⟩

/-! ### The space of classes -/

section Classes

variable [LieGroup I ∞ G] [CompleteSpace E] [IsTopologicalGroup D]

variable (I Γ p ν) in
/-- The classes in `Lᵖ(Γ \ (G × D), ν)` of the left `Γ`-invariant smooth functions of finite level
that are finite under right translation by `K` and under the centre of the enveloping algebra. -/
def automorphicLp (K : Subgroup G) : Submodule ℂ (Lp ℂ p ν) :=
  ((Representation.gFiniteSubmodule ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp K.subtype)) ⊓
    (centerFiniteSubmodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)
      (adelicSmoothFunctions I G D)).toSubmodule).comap
    (leftInvariantMemLp I Γ p ν).subtype).map (toLp I Γ p ν)

/-- A class belongs to `automorphicLp` if and only if it is represented by a left `Γ`-invariant
smooth function of finite level that is finite under `K` and the centre of the enveloping
algebra. -/
theorem mem_automorphicLp_iff {K : Subgroup G} {u : Lp ℂ p ν} :
    u ∈ automorphicLp I Γ p ν K ↔ ∃ f ∈ leftInvariant I Γ,
      Representation.IsGFinite ((rightTranslate I G D).comp
        ((MonoidHom.inl G D).comp K.subtype)) f ∧
      IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f ∧ u =ᵐ[ν] fun q ↦ f.val q.out := by
  simp only [automorphicLp, Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf,
    Representation.mem_gFiniteSubmodule, LieSubmodule.mem_toSubmodule, mem_centerFiniteSubmodule,
    Submodule.subtype_apply]
  constructor
  · rintro ⟨f, ⟨hK, hZ⟩, rfl⟩
    exact ⟨f, (mem_leftInvariantMemLp_iff.1 f.property).1, hK, hZ, coeFn_toLp f⟩
  · rintro ⟨f, hf, hK, hZ, hu⟩
    obtain ⟨hf', rfl⟩ := exists_toLp_eq hf hu
    exact ⟨⟨f, hf'⟩, ⟨hK, hZ⟩, rfl⟩

end Classes

/-! ### A function is determined by its class -/

section Injective

variable [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
  [LocallyCompactSpace G] [IsTopologicalGroup D] [SecondCountableTopology D] [BorelSpace D]
  [LocallyCompactSpace D] [T2Space D] [IsClosed (Γ : Set (G × D))]
  [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Γ (G × D)) ν]
  [IsFiniteMeasureOnCompacts ν] [NeZero ν]

/-- Two left `Γ`-invariant smooth functions that agree almost everywhere on `Γ \ (G × D)`, for a
measure `ν ≠ 0`, are equal. -/
theorem eq_of_ae_eq_out (hf : f ∈ leftInvariant I Γ) (hg : g ∈ leftInvariant I Γ)
    (h : (fun q : orbitRel.Quotient Γ (G × D) ↦ f.val q.out) =ᵐ[ν] fun q ↦ g.val q.out) :
    f = g := by
  have := I.t1Space G
  have h' := (Γ.quasiMeasurePreserving_quotient_mk_of_isHaarMeasure haar ν).ae_eq_comp h
  simp only [Function.comp_def, apply_out_mk hf, apply_out_mk hg] at h'
  exact Subtype.ext (((adelicSmoothFunctions.continuous f).ae_eq_iff_eq haar
    (adelicSmoothFunctions.continuous g)).1 h')

/-- For `ν ≠ 0`, a left `Γ`-invariant smooth function of finite level is determined by its
class. -/
theorem toLp_injective : Function.Injective (toLp I Γ p ν) := fun f g h ↦
  Subtype.ext <| eq_of_ae_eq_out (ν := ν) (mem_leftInvariantMemLp_iff.1 f.property).1
    (mem_leftInvariantMemLp_iff.1 g.property).1 <|
      (coeFn_toLp f).symm.trans (h ▸ coeFn_toLp g)

/-- For `ν ≠ 0`, the class of `f` belongs to `automorphicLp` if and only if `f` is finite under `K`
and the centre of the enveloping algebra. -/
theorem toLp_mem_automorphicLp_iff [LieGroup I ∞ G] [CompleteSpace E] {K : Subgroup G}
    (f : leftInvariantMemLp I Γ p ν) :
    toLp I Γ p ν f ∈ automorphicLp I Γ p ν K ↔
      Representation.IsGFinite ((rightTranslate I G D).comp
        ((MonoidHom.inl G D).comp K.subtype)) f.val ∧
      IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f.val := by
  rw [mem_automorphicLp_iff]
  have hf := (mem_leftInvariantMemLp_iff.1 f.property).1
  refine ⟨fun ⟨g, hg, hK, hZ, h⟩ ↦ ?_, fun ⟨hK, hZ⟩ ↦ ⟨f, hf, hK, hZ, coeFn_toLp f⟩⟩
  rw [eq_of_ae_eq_out hf hg ((coeFn_toLp f).symm.trans h)]
  exact ⟨hK, hZ⟩

end Injective

/-! ### Right translation -/

section Translation

variable [ContMDiffMul I ∞ G] [BorelSpace G] [SecondCountableTopology D] [BorelSpace D]
  [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Γ (G × D)) ν]

/-- Right translation preserves the functions with a class in `Lᵖ(Γ \ (G × D))`, for a right
invariant measure. -/
theorem rightTranslate_mem_leftInvariantMemLp [ContinuousMul D]
    (hf : f ∈ leftInvariantMemLp I Γ p ν) (y : G × D) :
    rightTranslate I G D y f ∈ leftInvariantMemLp I Γ p ν := by
  have := continuousMul_of_contMDiffMul I ∞ (G := G)
  refine ⟨rightTranslate_mem_leftInvariant hf.1 y, (memLp_congr_ae (.of_forall fun q ↦ ?_)).1
    (hf.2.comp_measurePreserving (measurePreserving_smul (MulOpposite.op y) ν))⟩
  simpa [Prod.mul_def] using apply_out_op_smul hf.1 y q

variable [Fact (1 ≤ p)]

/-- The map to `Lᵖ(Γ \ (G × D))` commutes with right translation. -/
theorem toLp_rightTranslate [ContinuousMul G] [ContinuousMul D] (y : G × D)
    (f : leftInvariantMemLp I Γ p ν) :
    toLp I Γ p ν ⟨rightTranslate I G D y f, rightTranslate_mem_leftInvariantMemLp f.property y⟩ =
      lpRightTranslation (G × D) ℂ ℂ p ν y (toLp I Γ p ν f) := by
  refine Lp.ext ((coeFn_toLp _).trans ?_)
  filter_upwards [coeFn_lpRightTranslation (𝕜 := ℂ) y (toLp I Γ p ν f),
    (measurePreserving_smul (MulOpposite.op y) ν).quasiMeasurePreserving.ae (coeFn_toLp f)]
    with q h1 h2
  rw [h1, h2, apply_out_op_smul (mem_leftInvariantMemLp_iff.1 f.property).1]
  simp [Prod.mul_def]

variable [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [IsTopologicalGroup D] [LocallyCompactSpace D] [T2Space D]
  [IsClosed (Γ : Set (G × D))] [IsFiniteMeasureOnCompacts ν] [NeZero ν]

/-- For `ν ≠ 0`, a function is finite under a monoid acting by right translation exactly when its
class in `Lᵖ(Γ \ (G × D))` is. -/
theorem isGFinite_toLp_iff {K : Type*} [Monoid K] (j : K →* G × D)
    (f : leftInvariantMemLp I Γ p ν) :
    Representation.IsGFinite ((lpRightTranslation (G × D) ℂ ℂ p ν).toRepresentation.comp j)
        (toLp I Γ p ν f) ↔ Representation.IsGFinite ((rightTranslate I G D).comp j) f.val := by
  let S : Subrepresentation ((rightTranslate I G D).comp j) :=
    ⟨leftInvariantMemLp I Γ p ν, fun k _ hf ↦ rightTranslate_mem_leftInvariantMemLp hf (j k)⟩
  let T : S.toRepresentation.IntertwiningMap
      ((lpRightTranslation (G × D) ℂ ℂ p ν).toRepresentation.comp j) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (toLp I Γ p ν) fun k f ↦
      toLp_rightTranslate (j k) f
  -- Instance search does not find this within its limits.
  let _ : AddCommGroup S.toSubmodule := Submodule.addCommGroup _
  exact ⟨fun h ↦ (S.isGFinite_toRepresentation_iff f).1 (.of_injective T toLp_injective h),
    fun h ↦ ((S.isGFinite_toRepresentation_iff f).2 h).map T⟩

end Translation

section TranslationClasses

variable [LieGroup I ∞ G] [CompleteSpace E] [ContinuousMul G] [BorelSpace G]
  [IsTopologicalGroup D] [SecondCountableTopology D] [BorelSpace D]
  [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Γ (G × D)) ν] [Fact (1 ≤ p)]
  {K : Subgroup G} {u : Lp ℂ p ν}

/-- Right translation by `y` takes the classes in `automorphicLp` for `K` to those for the conjugate
`y.1 K y.1⁻¹`. -/
theorem lpRightTranslation_mem_automorphicLp (hu : u ∈ automorphicLp I Γ p ν K) (y : G × D) :
    lpRightTranslation (G × D) ℂ ℂ p ν y u ∈ automorphicLp I Γ p ν (MulAut.conj y.1 • K) := by
  obtain ⟨f, hf, hK, hZ, huf⟩ := mem_automorphicLp_iff.1 hu
  obtain ⟨hfm, rfl⟩ := exists_toLp_eq hf huf
  rw [← toLp_rightTranslate]
  exact mem_automorphicLp_iff.2 ⟨_, rightTranslate_mem_leftInvariant hf y,
    isGFinite_rightTranslate hK y, isCenterFinite_rightTranslate hZ y, coeFn_toLp _⟩

/-- Right translation by `y` preserves `automorphicLp` if `y.1` normalizes `K`, in particular if
`y.1` belongs to `K`. -/
theorem lpRightTranslation_mem_automorphicLp_of_mem_normalizer
    (hu : u ∈ automorphicLp I Γ p ν K) {y : G × D} (hy : y.1 ∈ Subgroup.normalizer (K : Set G)) :
    lpRightTranslation (G × D) ℂ ℂ p ν y u ∈ automorphicLp I Γ p ν K := by
  have hK : MulAut.conj y.1 • K = K := Subgroup.mem_normalizer_iff_map_conj_eq.mp hy
  simpa only [hK] using lpRightTranslation_mem_automorphicLp hu y

variable (I Γ p ν K) in
/-- **Right translation on the space of classes.** The space `automorphicLp` is stable under the
normalizer of `K` in `G` and under `D`. In particular `K` and `D` act on it. -/
def automorphicLpSubrepresentation :
    Subrepresentation ((lpRightTranslation (G × D) ℂ ℂ p ν).toRepresentation.comp
      ((Subgroup.normalizer (K : Set G)).subtype.prodMap (MonoidHom.id D))) where
  toSubmodule := automorphicLp I Γ p ν K
  apply_mem_toSubmodule y _ hu :=
    lpRightTranslation_mem_automorphicLp_of_mem_normalizer hu y.1.property

@[simp]
theorem automorphicLpSubrepresentation_toSubmodule :
    (automorphicLpSubrepresentation I Γ p ν K).toSubmodule = automorphicLp I Γ p ν K :=
  (rfl)

@[simp]
theorem mem_automorphicLpSubrepresentation :
    u ∈ automorphicLpSubrepresentation I Γ p ν K ↔ u ∈ automorphicLp I Γ p ν K := by
  rw [← Subrepresentation.mem_toSubmodule, automorphicLpSubrepresentation_toSubmodule]

/-- The action of `D` on `automorphicLp` is smooth: every class is fixed by a level of the function
that represents it. -/
instance isSmooth_automorphicLpSubrepresentation :
    Representation.IsSmooth ((automorphicLpSubrepresentation I Γ p ν K).toRepresentation.comp
      (MonoidHom.inr (Subgroup.normalizer (K : Set G)) D)) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_⟩
  obtain ⟨f, hf, -, -, huf⟩ := mem_automorphicLp_iff.1 (mem_automorphicLpSubrepresentation.1 hu)
  obtain ⟨hfm, rfl⟩ := exists_toLp_eq hf huf
  refine Subgroup.isOpen_mono (fun t ht ↦ ?_)
    (Representation.IsSmooth.isOpen_stabilizer (ρ := finiteRightTranslate I G D) f)
  rw [Representation.mem_stabilizer, ← rightTranslate_one_mk] at ht
  rw [Representation.mem_stabilizer]
  refine Subtype.ext ?_
  have h := toLp_rightTranslate (1, t) ⟨f, hfm⟩
  simp only [ht] at h
  rw [MonoidHom.comp_apply, Subrepresentation.coe_toRepresentation_apply, MonoidHom.comp_apply,
    ContRepresentation.toRepresentation_apply]
  simpa using h.symm

end TranslationClasses

/-! ### Right convolution by test functions -/

section Operator

variable [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [LocallyCompactSpace G]
  [IsTopologicalGroup D] [SecondCountableTopology D] [BorelSpace D] [LocallyCompactSpace D]
  [T2Space D]

/-- The adelic test function `β ⊗ e_J`, for `e_J` the normalised indicator of `J`. -/
private def levelTestFunction (J : OpenSubgroup D) (hJ : IsCompact (J : Set D))
    (β : LieTestFunction I G) : AdelicTestFunction I G D :=
  β ⊗ₜ[ℂ] (HeckeAlgebra.normalizedIndicator _ J hJ
    (HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply ℂ haar J hJ)).toCompactlySupported

/-- Integrating a function `F` of level `J` against `β ⊗ e_J` is integrating it against `β` over
`G`. -/
private theorem integral_levelTestFunction_mul (J : OpenSubgroup D) (hJ : IsCompact (J : Set D))
    (β : LieTestFunction I G) {F : G × D → ℂ}
    (hF : ∀ x t, ∀ u ∈ J, F (x, t * u) = F (x, t)) (x : G × D) :
    ∫ y, AdelicTestFunction.toFunction I G D (levelTestFunction J hJ β) y * F (x * y)
      ∂(haar : Measure G).prod haar = ∫ y, β y * F (x.1 * y, x.2) ∂haar := by
  have h := HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply ℂ (haar : Measure D) J hJ
  set e := (HeckeAlgebra.normalizedIndicator _ J hJ h).toCompactlySupported
  have he : ∫ t, (e : LocallyConstant D ℂ) t ∂haar = 1 := by
    rw [← HaarMeasureWithValues.integral_ofMeasureRCLike]
    exact HeckeAlgebra.integral_normalizedIndicator h
  have hpt (y : G × D) : AdelicTestFunction.toFunction I G D (levelTestFunction J hJ β) y *
      F (x * y) = β y.1 * F (x.1 * y.1, x.2) * (e : LocallyConstant D ℂ) y.2 := by
    rw [levelTestFunction, AdelicTestFunction.toFunction_tmul]
    by_cases hy : y.2 ∈ J
    · rw [Prod.mul_def, hF _ _ _ hy]
      ring
    · simp [e, hy]
  simp_rw [hpt]
  rw [integral_prod_mul (fun y ↦ β y * F (x.1 * y, x.2)) (fun t ↦ (e : LocallyConstant D ℂ) t), he,
    mul_one]

variable [T2Space G] [Fact (1 ≤ p)] [IsClosed (Γ : Set (G × D))] [IsFiniteMeasureOnCompacts ν]
  [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Γ (G × D)) ν]

/-- The operator `R(β ⊗ e_J)` on `Lᵖ(Γ \ (G × D))`, the integral of right translations against
`β ⊗ e_J`. -/
private def levelOperator (hp : p ≠ ⊤) (J : OpenSubgroup D) (hJ : IsCompact (J : Set D))
    (β : LieTestFunction I G) : Lp ℂ p ν →L[ℂ] Lp ℂ p ν :=
  ContRepresentation.adelicIntegratedOperator (lpRightTranslation (G × D) ℂ ℂ p ν)
    (Γ.continuous_lpRightTranslation_apply hp) haar haar (levelTestFunction J hJ β)

/-- The operator `R(β ⊗ e_J)` is given pointwise by integration along the orbits. -/
private theorem coeFn_levelOperator (hp : p ≠ ⊤) (J : OpenSubgroup D) (hJ : IsCompact (J : Set D))
    (β : LieTestFunction I G) (u : Lp ℂ p ν) :
    levelOperator hp J hJ β u =ᵐ[ν] fun q ↦
      ∫ y, AdelicTestFunction.toFunction I G D (levelTestFunction J hJ β) y *
        u (Quotient.mk (orbitRel Γ (G × D)) (q.out * y)) ∂(haar : Measure G).prod haar := by
  have : LocallyCompactSpace (orbitRel.Quotient Γ (G × D)) :=
    isOpenQuotientMap_quotientMk.locallyCompactSpace
  have : SecondCountableTopology (orbitRel.Quotient Γ (G × D)) :=
    ContinuousConstSMul.secondCountableTopology
  rw [levelOperator, ContRepresentation.adelicIntegratedOperator_apply]
  refine (coeFn_integral_smul_lpRightTranslation_ae_eq_integral_smul hp
    (AdelicTestFunction.continuous_toFunction _)
    (AdelicTestFunction.hasCompactSupport_toFunction _) u).trans (.of_forall fun q ↦ ?_)
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ← op_smul_eq_mul (b := q.out), ← orbitRel.Quotient.smul_mk, Quotient.out_eq]

/-- Bounded operators that commute with right translation commute with the operators
`R(β ⊗ e_J)`. -/
private theorem levelOperator_apply_comm {Γ' : Subgroup (G × D)} [IsClosed (Γ' : Set (G × D))]
    {p' : ℝ≥0∞} [Fact (1 ≤ p')] {ν' : Measure (orbitRel.Quotient Γ' (G × D))}
    [IsFiniteMeasureOnCompacts ν']
    [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Γ' (G × D)) ν']
    (hp : p ≠ ⊤) (hp' : p' ≠ ⊤) (J : OpenSubgroup D) (hJ : IsCompact (J : Set D))
    (β : LieTestFunction I G)
    (T : lpRightTranslation (G × D) ℂ ℂ p ν →ⁱL lpRightTranslation (G × D) ℂ ℂ p' ν')
    (u : Lp ℂ p ν) : levelOperator hp' J hJ β (T u) = T (levelOperator hp J hJ β u) := by
  simp only [levelOperator, ContRepresentation.adelicIntegratedOperator_eq_integratedOperatorCc]
  exact congr($(T.comp_integratedOperatorCc _ (Γ.continuous_lpRightTranslation_apply hp)
    (Γ'.continuous_lpRightTranslation_apply hp') _) u).symm

variable [NeZero ν]

omit [T2Space G] in
/-- Let the left `Γ`-invariant function `F` of level `J` represent `u`. Then integrating
`y ↦ u (Γ x y)` against `β ⊗ e_J` is convolving `F` with `β` in the archimedean variable. -/
private theorem integral_levelTestFunction_mul_mk (J : OpenSubgroup D) (hJ : IsCompact (J : Set D))
    (β : LieTestFunction I G) {F : G × D → ℂ} (hFΓ : ∀ γ ∈ Γ, ∀ x, F (γ * x) = F x)
    (hFJ : ∀ x t, ∀ j ∈ J, F (x, t * j) = F (x, t)) {u : orbitRel.Quotient Γ (G × D) → ℂ}
    (hu : u =ᵐ[ν] fun q ↦ F q.out) (x : G × D) :
    ∫ y, AdelicTestFunction.toFunction I G D (levelTestFunction J hJ β) y *
      u (Quotient.mk (orbitRel Γ (G × D)) (x * y)) ∂(haar : Measure G).prod haar =
        ∫ y, β y * F (x.1 * y, x.2) ∂haar := by
  have := I.t1Space G
  have hu' : (fun x ↦ u (Quotient.mk (orbitRel Γ (G × D)) x)) =ᵐ[(haar : Measure G).prod haar] F :=
    ((Γ.quasiMeasurePreserving_quotient_mk_of_isHaarMeasure _ ν).ae_eq_comp hu).trans
      (.of_forall fun x ↦ TauCeti.MulAction.apply_out_mk_of_smul_invariant (G := Γ) (F := F)
        (fun γ x ↦ hFΓ γ γ.property x) x)
  rw [← integral_levelTestFunction_mul J hJ β hFJ x]
  refine integral_congr_ae ?_
  filter_upwards [(measurePreserving_mul_left _ x).quasiMeasurePreserving.ae hu'] with y hy
  rw [hy]

omit [NeZero ν] in
/-- On the class of a function `f` of level `J`, the operator `R(β ⊗ e_J)` is convolution of `f`
with `β` in the archimedean variable. -/
private theorem levelOperator_ae_eq (hp : p ≠ ⊤) (J : OpenSubgroup D) (hJ : IsCompact (J : Set D))
    (β : LieTestFunction I G) {u : Lp ℂ p ν} (hf : f ∈ leftInvariantLevel I Γ J)
    (hu : u =ᵐ[ν] fun q ↦ f.val q.out) :
    levelOperator hp J hJ β u =ᵐ[ν] fun q ↦ ∫ y, β y * f.val (q.out.1 * y, q.out.2) ∂haar := by
  obtain rfl | _ := eq_zero_or_neZero ν
  · simp [Filter.EventuallyEq]
  rw [mem_leftInvariantLevel_iff, mem_level_iff] at hf
  exact (coeFn_levelOperator hp J hJ β u).trans (.of_forall fun q ↦
    integral_levelTestFunction_mul_mk J hJ β (mem_leftInvariant_iff.1 hf.1)
      (fun x t j hj ↦ mem_rightTranslationStabilizer.1 (hf.2.2 x hj) t) hu q.out)

variable [LieGroup I ∞ G]

/-- **Smoothing.** A class `u` in `Lᵖ(Γ \ (G × D))` with `R(α ⊗ e_J) u = u` is represented by a
smooth function `f` of level `J`, and `f` is its own convolution with `α`. -/
private theorem exists_mem_leftInvariantLevel_of_levelOperator_eq (hp : p ≠ ⊤)
    (J : OpenSubgroup D) (hJ : IsCompact (J : Set D)) (α : LieTestFunction I G) {u : Lp ℂ p ν}
    (h : levelOperator hp J hJ α u = u) :
    ∃ f ∈ leftInvariantLevel I Γ J, u =ᵐ[ν] (fun q ↦ f.val q.out) ∧
      ∀ x t, ∫ y, α y * f.val (x * y, t) ∂haar = f.val (x, t) := by
  set Φ : AdelicTestFunction I G D := levelTestFunction J hJ α with hΦ
  let F (x : G × D) : ℂ := ∫ y, AdelicTestFunction.toFunction I G D Φ y *
    u (Quotient.mk (orbitRel Γ (G × D)) (x * y)) ∂(haar : Measure G).prod haar
  have hFc : Continuous F :=
    continuous_integral_smul_apply_mul_of_hasCompactSupport
      (AdelicTestFunction.continuous_toFunction Φ)
      (AdelicTestFunction.hasCompactSupport_toFunction Φ)
      (Γ.locallyIntegrable_coeFn_Lp_comp_mk _ u)
  have hFΓ (γ : G × D) (hγ : γ ∈ Γ) (x : G × D) : F (γ * x) = F x := by
    simp only [F, mul_assoc, Γ.orbitRel_mk_mul_of_mem hγ]
  have hFJ (x : G) (t : D) (j : D) (hj : j ∈ J) : F (x, t * j) = F (x, t) := by
    simp only [F]
    rw [← integral_mul_left_eq_self _ ((1, j) : G × D)⁻¹]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have h1 : (x, t * j) * (((1, j) : G × D)⁻¹ * y) = (x, t) * y := by simp [Prod.mul_def]
    have h2 : AdelicTestFunction.toFunction I G D Φ (((1, j) : G × D)⁻¹ * y) =
        AdelicTestFunction.toFunction I G D Φ y := by
      simp only [hΦ, levelTestFunction, AdelicTestFunction.toFunction_tmul, Prod.fst_mul,
        Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, inv_one, one_mul]
      rw [HeckeAlgebra.normalizedIndicator_apply_mul_left _ (J.inv_mem hj)]
    dsimp only
    rw [h1, h2]
  have hu : u =ᵐ[ν] fun q ↦ F q.out := by
    simpa only [h] using coeFn_levelOperator hp J hJ α u
  have hfix (x : G) (t : D) : ∫ y, α y * F (x * y, t) ∂haar = F (x, t) :=
    (integral_levelTestFunction_mul_mk J hJ α hFΓ hFJ hu (x, t)).symm
  have hFs (t : D) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ F (x, t) := by
    have h1 := (ContinuousLinearMap.mul ℝ ℂ).contMDiff_integral_comp_inv_mul (I := I) (ν := haar)
      α.contMDiff α.hasCompactSupport (hFc.comp (.prodMk_left t))
    refine h1.congr fun x ↦ ?_
    simpa [hfix] using integral_mul_left_eq_self (μ := haar) (fun y ↦ α (x⁻¹ * y) * F (y, t)) x
  have hF : F ∈ level I G J.toSubgroup :=
    mem_level_iff.2 ⟨hFs, fun x j hj ↦ mem_rightTranslationStabilizer.2 fun t ↦ hFJ x t j hj⟩
  exact ⟨⟨F, level_le J hF⟩, mem_leftInvariantLevel_iff.2 ⟨mem_leftInvariant_iff.2 hFΓ, hF⟩, hu,
    hfix⟩

end Operator

/-! ### Operators commuting with right translation -/

section Intertwining

variable [LieGroup I ∞ G] [FiniteDimensional ℝ E] [IsTopologicalGroup G]
  [SecondCountableTopology G] [BorelSpace G] [NonarchimedeanGroup D]
  [SecondCountableTopology D] [BorelSpace D] [LocallyCompactSpace D] [T2Space D]
  [Fact (1 ≤ p)] [IsClosed (Γ : Set (G × D))] [IsFiniteMeasureOnCompacts ν]
  [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Γ (G × D)) ν]
  (C : Lie.ReductiveCartanDatum I G)

/-- **Harish-Chandra's theorem for classes.** For the class `u` of a function `f` that is finite
under `K` and the centre there are a level `J` of `f` and a test function `α` on `G` with
`f = f * α` and `R(α ⊗ e_J) u = u`. -/
private theorem exists_levelOperator_apply_eq [LocallyCompactSpace G] [T2Space G]
    (hp : p ≠ ⊤) {u : Lp ℂ p ν} (hf : f ∈ leftInvariant I Γ)
    (hfK : Representation.IsGFinite ((rightTranslate I G D).comp
      ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) f)
    (hfZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f)
    (hu : u =ᵐ[ν] fun q ↦ f.val q.out) :
    ∃ (J : OpenSubgroup D) (hJ : IsCompact (J : Set D)) (α : LieTestFunction I G),
      f ∈ leftInvariantLevel I Γ J ∧ (∀ x t, ∫ y, α y * f.val (x * y, t) ∂haar = f.val (x, t)) ∧
      levelOperator hp J hJ α u = u := by
  obtain ⟨J, hJ, hfJ⟩ := mem_iff_exists_isCompact_openSubgroup.1 f.property
  have hfl : f ∈ leftInvariantLevel I Γ J := mem_leftInvariantLevel_iff.2 ⟨hf, hfJ⟩
  obtain ⟨α, -, hα⟩ := exists_lieTestFunction_forall_integral_mul_eq C haar hfK hfZ
  exact ⟨J, hJ, α, hfl, hα, Lp.ext ((levelOperator_ae_eq hp J hJ α hfl hu).trans
    ((Filter.EventuallyEq.of_eq (funext fun q ↦ hα _ _)).trans hu.symm))⟩

/-- Let `p < ∞`, and let `K` be the maximal compact subgroup of a reductive group `G`. Then every
class in `automorphicLp` is fixed by the integral of right translations against some continuous
function of compact support. -/
theorem exists_integral_smul_lpRightTranslation_eq [LocallyCompactSpace G] (hp : p ≠ ⊤)
    {u : Lp ℂ p ν} (hu : u ∈ automorphicLp I Γ p ν C.fixedSubgroup) :
    ∃ φ : C_c(G × D, ℂ), ∫ y, φ y • lpRightTranslation (G × D) ℂ ℂ p ν y u
      ∂(haar : Measure G).prod haar = u := by
  have := I.t1Space G
  obtain ⟨f, hf, hfK, hfZ, huf⟩ := mem_automorphicLp_iff.1 hu
  obtain ⟨J, hJ, α, -, -, h⟩ := exists_levelOperator_apply_eq C hp hf hfK hfZ huf
  rw [levelOperator, ContRepresentation.adelicIntegratedOperator_apply] at h
  exact ⟨⟨⟨_, AdelicTestFunction.continuous_toFunction _⟩,
    AdelicTestFunction.hasCompactSupport_toFunction _⟩, h⟩

/-- **Operators that commute with right translation preserve the classes of automorphic functions.**
Let `K` be the maximal compact subgroup of a reductive group `G`, and let `T` be a bounded operator
from `Lᵖ(Γ \ (G × D))` to `Lᵖ'(Γ' \ (G × D))`, for finite exponents, that commutes with right
translation. If `u` is represented by a left `Γ`-invariant smooth function of finite level that is
finite under `K` and the centre of the enveloping algebra, then `T u` is represented by such a
function for `Γ'`. -/
theorem apply_mem_automorphicLp {Γ' : Subgroup (G × D)} [IsClosed (Γ' : Set (G × D))]
    {p' : ℝ≥0∞} [Fact (1 ≤ p')] {ν' : Measure (orbitRel.Quotient Γ' (G × D))}
    [IsFiniteMeasureOnCompacts ν']
    [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Γ' (G × D)) ν']
    (hp : p ≠ ⊤) (hp' : p' ≠ ⊤)
    (T : lpRightTranslation (G × D) ℂ ℂ p ν →ⁱL lpRightTranslation (G × D) ℂ ℂ p' ν')
    {u : Lp ℂ p ν} (hu : u ∈ automorphicLp I Γ p ν C.fixedSubgroup) :
    T u ∈ automorphicLp I Γ' p' ν' C.fixedSubgroup := by
  obtain rfl | _ := eq_zero_or_neZero ν'
  · rw [show T u = 0 from Lp.ext (by simp [Filter.EventuallyEq])]
    exact zero_mem _
  obtain rfl | _ := eq_zero_or_neZero ν
  · rw [show u = 0 from Lp.ext (by simp [Filter.EventuallyEq]), map_zero]
    exact zero_mem _
  have := Manifold.locallyCompact_of_finiteDimensional (M := G) I
  have := I.t1Space G
  obtain ⟨f, hf, hfK, hfZ, huf⟩ := mem_automorphicLp_iff.1 hu
  obtain ⟨J, hJ, α, hfl, hα, hαu⟩ := exists_levelOperator_apply_eq C hp hf hfK hfZ huf
  -- `T u` has a smooth representative `g` of the same level, with `g = g * α`.
  obtain ⟨g, hg, hug, hαg⟩ := exists_mem_leftInvariantLevel_of_levelOperator_eq hp' J hJ
    α (u := T u) (by rw [levelOperator_apply_comm hp hp', hαu])
  have hg' := (mem_leftInvariantLevel_iff.1 hg).1
  refine mem_automorphicLp_iff.2 ⟨g, hg', ?_, ?_, hug⟩
  · obtain ⟨hfm, hu'⟩ := exists_toLp_eq hf huf
    obtain ⟨hgm, hTu⟩ := exists_toLp_eq hg' hug
    refine (isGFinite_toLp_iff _ ⟨g, hgm⟩).1 ?_
    rw [hTu]
    have h := (isGFinite_toLp_iff _ ⟨f, hfm⟩).2 hfK
    rw [hu'] at h
    simpa using h.map (T.toIntertwiningMap.res _)
  · -- For central `z` the functions `z f` and `z g` represent `R(β ⊗ e_J) u` and
    -- `R(β ⊗ e_J) (T u) = T (R(β ⊗ e_J) u)`, for the same `β`.
    obtain ⟨A, hA, hfA⟩ := isCenterFinite_iff.1 hfZ
    refine isCenterFinite_iff.2 ⟨A, hA, fun z hz ↦ ?_⟩
    obtain ⟨β, hβ⟩ := exists_lieTestFunction_forall_representation_eq_integral (D := D) haar z.val α
    have h0 := hfA z hz
    rw [centralAction_apply] at h0 ⊢
    refine eq_of_ae_eq_out (ν := ν') (representation_mem_leftInvariant hg' _) (zero_mem _) ?_
    have h1 : levelOperator hp J hJ β u = 0 := by
      refine Lp.ext ((levelOperator_ae_eq hp J hJ β hfl huf).trans ?_)
      refine .trans (.of_eq (funext fun q ↦ ?_)) (Lp.coeFn_zero ℂ p ν).symm
      rw [← hβ f f fun x t ↦ (hα x t).symm, h0]
      simp
    have h2 := levelOperator_ae_eq hp' J hJ β hg hug
    rw [levelOperator_apply_comm hp hp', h1, map_zero] at h2
    filter_upwards [h2, Lp.coeFn_zero ℂ p' ν'] with q hq hq0
    rw [hβ g g fun x t ↦ (hαg x t).symm, ← hq, hq0]
    simp

/-- Let `K` be the maximal compact subgroup of a reductive group `G`. The orthogonal projection to a
closed invariant subspace of `L²(Γ \ (G × D))` preserves the classes of the smooth functions finite
under `K` and the centre of the enveloping algebra. -/
theorem starProjection_mem_automorphicLp {V : Submodule ℂ (Lp ℂ 2 ν)} [V.HasOrthogonalProjection]
    (hV : ∀ g, ∀ v ∈ V, lpRightTranslation (G × D) ℂ ℂ 2 ν g v ∈ V) {u : Lp ℂ 2 ν}
    (hu : u ∈ automorphicLp I Γ 2 ν C.fixedSubgroup) :
    V.starProjection u ∈ automorphicLp I Γ 2 ν C.fixedSubgroup :=
  ContRepresentation.IsUnitary.starProjectionIntertwiner_apply isUnitary_lpRightTranslation hV u ▸
    apply_mem_automorphicLp C ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top _ hu

/-- Let `K` be the maximal compact subgroup of a reductive group `G`. The orthogonal projection
inside a closed invariant subspace `W` of `L²(Γ \ (G × D))` to a closed invariant subspace of `W`
preserves the classes in `automorphicLp`. -/
theorem coe_starProjection_mem_automorphicLp {W : Submodule ℂ (Lp ℂ 2 ν)}
    (hinv : ∀ g, ∀ u ∈ W, lpRightTranslation (G × D) ℂ ℂ 2 ν g u ∈ W) {V : Submodule ℂ W}
    [CompleteSpace V]
    (hV : ∀ g, ∀ v ∈ V, (lpRightTranslation (G × D) ℂ ℂ 2 ν).subrepresentation W hinv g v ∈ V)
    {u : W} (hu : (u : Lp ℂ 2 ν) ∈ automorphicLp I Γ 2 ν C.fixedSubgroup) :
    (V.starProjection u : Lp ℂ 2 ν) ∈ automorphicLp I Γ 2 ν C.fixedSubgroup := by
  have : CompleteSpace (V.map W.subtypeₗᵢ.toLinearMap) := W.subtypeₗᵢ.completeSpace_map V
  have h := W.subtypeₗᵢ.map_starProjection V u
  rw [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, Submodule.subtype_apply] at h
  rw [h]
  refine starProjection_mem_automorphicLp C ?_ hu
  rintro g _ ⟨v, hv, rfl⟩
  exact ⟨_, hV g v hv, by simp⟩

end Intertwining

/-! ### Compact quotients -/

section CompactSpace

variable [CompactSpace (orbitRel.Quotient Γ (G × D))]

/-- If `Γ \ (G × D)` is compact, then every left `Γ`-invariant smooth function of finite level, in
particular every automorphic form, has a class in `Lᵖ`, for a finite measure. -/
theorem mem_leftInvariantMemLp_of_compactSpace [ContinuousConstSMul D D]
    [OpensMeasurableSpace G] [OpensMeasurableSpace D] [SecondCountableTopologyEither G D]
    [IsFiniteMeasure ν] (hf : f ∈ leftInvariant I Γ) : f ∈ leftInvariantMemLp I Γ p ν := by
  have hm : Measurable fun q : orbitRel.Quotient Γ (G × D) ↦ f.val q.out :=
    measurable_from_quotient.2 <| by
      simpa only [Function.comp_def, Quotient.mk''_eq_mk, apply_out_mk hf] using
        (adelicSmoothFunctions.continuous f).measurable
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_compactSpace hf
  exact mem_leftInvariantMemLp_iff.2
    ⟨hf, .of_bound hm.aestronglyMeasurable C (.of_forall fun q ↦ hC q.out)⟩

/-- If `Γ \ (G × D)` is compact, then the classes in `automorphicLp` are the classes of the
automorphic forms. The height is arbitrary, because left `Γ`-invariant continuous functions are
bounded. -/
theorem mem_automorphicLp_iff_of_compactSpace [LieGroup I ∞ G] [CompleteSpace E]
    [IsTopologicalGroup D] {K : Subgroup G} (height : G × D → ℝ)
    {u : Lp ℂ p ν} : u ∈ automorphicLp I Γ p ν K ↔
      ∃ f : adelicSmoothFunctions I G D, IsAutomorphicForm Γ K height f ∧
        u =ᵐ[ν] fun q ↦ f.val q.out := by
  rw [mem_automorphicLp_iff]
  refine ⟨fun ⟨f, hf, hK, hZ, hu⟩ ↦ ⟨f, ⟨hf, hK, hZ, ?_⟩, hu⟩,
    fun ⟨f, hf, hu⟩ ↦ ⟨f, hf.left, hf.compactFinite, hf.centerFinite, hu⟩⟩
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_compactSpace hf
  exact .of_bounded hC

end CompactSpace

end TauCeti.adelicSmoothFunctions
