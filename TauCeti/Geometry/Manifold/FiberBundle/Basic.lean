/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.Group.Action.TotalSpace
public import TauCeti.Geometry.Manifold.ContMDiff.Groupoid
public import TauCeti.Topology.FiberBundle.Trivial
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Smooth fibre bundles with a manifold as fibre

Let `E` be a fibre bundle over a manifold `B` modelled on `IB`, whose model fibre `F` is itself a
manifold modelled on `IF`. It is a `C^n` fibre bundle, `TauCeti.ContMDiffFiberBundle n F E IB IF`,
when the coordinate changes `(b, v) ↦ e.coordChange e' b v` between the trivializations of its
atlas are `C^n` maps on the product manifold `B × F` over the overlaps of their base sets. For a
fibre that is a normed space with its self model, every `C^n` vector bundle is such a bundle.

The total space of a `C^n` fibre bundle is then a `C^n` manifold modelled on `IB.prod IF`: its
charts are the trivializations of the atlas followed by product charts of `B × F`. Mathlib already
charts the total space of every fibre bundle by `FiberBundle.chartedSpace`, modelled on
`ModelProd HB F` with the fibre `F` itself as fibre model, and `ChartedSpace` determines its model.
The new atlas therefore lives on the type copy `TauCeti.ManifoldTotalSpace F E`, which carries the
topology of `Bundle.TotalSpace F E` and is identified with it by the homeomorphism
`TauCeti.ManifoldTotalSpace.homeomorph`. No second topology is introduced. When `F` is a normed
space with its self model, this identification is a `C^n` diffeomorphism to Mathlib's charts.

The main tool for maps into the total space is `TauCeti.ManifoldTotalSpace.contMDiffWithinAt_iff`,
which mirrors Mathlib's `Bundle.contMDiffWithinAt_totalSpace_iff`: a map is `C^n` exactly when its
projection to the base is `C^n` and its fibre coordinate in the trivialization at the base point
is `C^n` into `F`. The trivializations of the atlas are `C^n` on their sources with `C^n` inverses,
and the projection is `C^n`.

Maps out of the base descend smoothly along the projection. For any `b₀ : B` and `v : F`, the
local section `b ↦ e⁻¹ (b, v)` of the preferred trivialization `e` at `b₀` is `C^n` at `b₀`.
In particular, every point `x` of the total space lies on such a section at its base point, with
constant fibre coordinate `(e x).2`. A map `h` out of the base therefore agrees, near the
base point of `x`, with the composite of `h ∘ π` and this section, so `h` is `C^n` at the base point
of `x` exactly when `h ∘ π` is `C^n` at `x`. When the fibre is nonempty the projection is
surjective, so a `C^n` map on the total space that is constant on the fibres descends uniquely to a
`C^n` map on the base. These descent statements use neither smoothness of the coordinate changes
nor `IsManifold` instances. For a principal bundle, a map on the total space invariant under the
right action is constant on the fibres, because each fibre is a single orbit
(`TauCeti.ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq`).

## Main definitions

* `TauCeti.ContMDiffFiberBundle n F E IB IF`: the coordinate changes of the atlas are `C^n`.
* `TauCeti.ManifoldTotalSpace F E`: a copy of the total space charted through the charts of the
  fibre, modelled on `ModelProd HB HF`.
* `TauCeti.ManifoldTotalSpace.proj F E`: the base point of a point of the charted total space.
* `TauCeti.ManifoldTotalSpace.equivSigma F E`: the charted total space as the sigma type of the
  fibres.
* `TauCeti.ManifoldTotalSpace.fiberwiseMap`: the map of charted total spaces induced by a family
  `∀ b, E b → E' b`, with no continuity assumed. It represents bundle maps over a fixed base.
* `TauCeti.ManifoldTotalSpace.instSMul` and `TauCeti.ManifoldTotalSpace.instMulAction`: the
  fibrewise scalar and monoid actions on the charted total space induced by actions on the fibres.
* `TauCeti.ManifoldTotalSpace.fiberCoord F E b₀`: the fibre coordinate in the trivialization of
  the atlas at `b₀`.
* `TauCeti.ManifoldTotalSpace.diffeomorphProd`: the canonical `C^n` diffeomorphism identifying
  `ManifoldTotalSpace F (Bundle.Trivial B F)` with `B × F`.
* `TauCeti.ManifoldTotalSpace.unitSection`: the canonical global section `b ↦ (b, 1)` of
  `Bundle.Trivial B F` (when `[One F]`).
* `TauCeti.ManifoldTotalSpace.trivialFiberCoord`: the fibre coordinate `(b, f) ↦ f` of
  `Bundle.Trivial B F`.

## Main results

* `TauCeti.ContMDiffFiberBundle.zero`: every fibre bundle is a `C^0` fibre
  bundle.
* `TauCeti.ManifoldTotalSpace.contMDiff_zero_fiberwiseMap_iff`: a fibrewise map is `C^0` for the
  charts through the fibres exactly when it is continuous between the total spaces.
* `TauCeti.ManifoldTotalSpace.isManifold`: the total space of a `C^n` fibre bundle is a `C^n`
  manifold modelled on `IB.prod IF`.
* `TauCeti.ManifoldTotalSpace.apply_eq_of_isLocallyConstant_of_proj_eq`: over a preconnected
  base, a locally constant function on the total space that is constant on the fibres is constant.
* `TauCeti.ManifoldTotalSpace.contMDiffWithinAt_iff` and `contMDiffAt_iff`: maps into the total
  space are `C^n` exactly when their projection and their fibre coordinate are.
* `TauCeti.ManifoldTotalSpace.extChartAt_proj_extChartAt_symm`: in preferred charts, the projection
  is the first coordinate.
* `TauCeti.ManifoldTotalSpace.contMDiff_proj` and `mdifferentiableAt_proj`: the projection is
  `C^n` and differentiable.
* `TauCeti.ManifoldTotalSpace.mfderiv_proj_mfderiv_homeomorph_mk`: the derivative of the
  projection undoes the derivative of a section.
* `TauCeti.ManifoldTotalSpace.contMDiffAt_trivializationAt_symm` and
  `TauCeti.ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm`: the local section of
  the preferred trivialization with any constant fibre coordinate is `C^n` at its centre, using
  either the total-space inverse or the fibre-valued inverse followed by `TotalSpace.mk`.
  `TauCeti.contMDiffAt_totalSpaceMk_trivializationAt_symm` is the same statement in Mathlib's
  total-space charts for a normed fibre, with no smoothness assumption on coordinate changes.
* `TauCeti.mdifferentiableWithinAt_comp_proj_iff` and `TauCeti.mdifferentiableAt_comp_proj_iff`:
  for a normed model fibre, differentiability within a set at `z.proj` is equivalent to
  differentiability of the pullback within its preimage at `z`, even at the boundary.
* `TauCeti.mfderiv_comp_proj`: the chain rule for pulling back a map by the bundle projection,
  including points of nondifferentiability.
* `TauCeti.ManifoldTotalSpace.contMDiffWithinAt_comp_proj_iff` and `contMDiffAt_comp_proj_iff`: a
  map out of the base is `C^n` at the base point of `x` exactly when its composite with the
  projection is `C^n` at `x`.
* `TauCeti.ManifoldTotalSpace.contMDiffOn_comp_proj_iff` and `contMDiff_comp_proj_iff`: for a
  nonempty fibre, the same on a set of the base and globally.
* `TauCeti.ManifoldTotalSpace.existsUnique_contMDiff_comp_proj_eq`: a `C^n` map constant on the
  fibres is the composite of a unique `C^n` map of the base with the projection.
* `TauCeti.ManifoldTotalSpace.contMDiffAt_trivializationAt_snd`: near each point, the fibre
  coordinate in the trivialization at its base point is `C^n`.
* `TauCeti.ManifoldTotalSpace.contMDiffAt_fiberCoord`: over the base set of a trivialization of
  the atlas, the fibre coordinate in it is `C^n`.
* `TauCeti.ManifoldTotalSpace.mdifferentiableAt_trivializationAt_snd`: the fibre coordinate of a
  family differentiable at `x`, in the preferred trivialization at its base point, is
  differentiable at `x`.
* `TauCeti.ManifoldTotalSpace.contMDiffOn_trivialization` and `contMDiffOn_trivialization_symm`:
  the trivializations of the atlas are `C^n` with `C^n` inverses.
* `TauCeti.ManifoldTotalSpace.contMDiffOn_totalSpaceMk_trivialization_symm`: over a subset of the
  base set of a trivialization of the atlas, a section with `C^n` fibre coordinate is `C^n`.
* `TauCeti.ManifoldTotalSpace.exists_contMDiffOn_section_apply_eq`: a `C^n` local section passes
  through every point of the total space.
* `TauCeti.ManifoldTotalSpace.contMDiff_homeomorph` and `contMDiff_homeomorph_symm`: for a normed
  space fibre with its self model, the new charts are `C^n` compatible with
  `FiberBundle.chartedSpace`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §9.1 and §9.2 (fibre bundles, their atlases and smooth transition functions).
* The characterization of maps into the total space follows the proof of Mathlib's
  `Bundle.contMDiffWithinAt_totalSpace_iff`, with a manifold fibre model in place of the fibre.
* The groupoid compatibility of the atlas and the resulting `IsManifold` instance follow Mathlib's
  `ContMDiffFiberwiseLinear.hasGroupoid` and `Bundle.TotalSpace.isManifold`, generalized from
  fibrewise-linear transitions to `TauCeti.contMDiffGroupoid`.
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorems 4.26 (local sections of submersions), 4.29 (characteristic property of
  surjective submersions) and 4.30 (passing smoothly to the quotient), for smooth descent.
-/

public section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {n : ℕ∞ω} {𝕜 B F M : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]

section ManifoldFiber

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*}
  [TopologicalSpace HF] {IF : ModelWithCorners 𝕜 EF HF} [TopologicalSpace F] [ChartedSpace HF F]
  [FiberBundle F E]

variable (n F E IB IF) in
/-- A fibre bundle `E` over a manifold `B` modelled on `IB`, whose model fibre `F` is a manifold
modelled on `IF`, is a `C^n` fibre bundle when the coordinate changes between any two
trivializations of its atlas are `C^n` maps of `B × F` to `F` over the overlap of their base sets.
The base component of a coordinate change is the identity, so this makes the transition maps of
the atlas `C^n` maps of the product manifold `B × F`. -/
class ContMDiffFiberBundle : Prop where
  protected contMDiffOn_coordChange :
    ∀ (e e' : Trivialization F (π F E)) [MemTrivializationAtlas e] [MemTrivializationAtlas e'],
      ContMDiffOn (IB.prod IF) IF n (fun p : B × F ↦ e.coordChange e' p.1 p.2)
        ((e.baseSet ∩ e'.baseSet) ×ˢ univ)

namespace ContMDiffFiberBundle

/-- A `C^n` fibre bundle is a `C^m` fibre bundle for `m ≤ n`. -/
protected theorem of_le {m : ℕ∞ω} (hmn : m ≤ n) [h : ContMDiffFiberBundle n F E IB IF] :
    ContMDiffFiberBundle m F E IB IF :=
  ⟨fun e e' _ _ ↦ (h.contMDiffOn_coordChange e e').of_le hmn⟩

/-- **Every fibre bundle is a `C^0` fibre bundle**: its coordinate changes are continuous. -/
protected instance zero : ContMDiffFiberBundle 0 F E IB IF where
  contMDiffOn_coordChange e e' _ _ := contMDiffOn_zero_iff.2 <| by
    have h : ContinuousOn (fun p : B × F ↦ e' (e.toOpenPartialHomeomorph.symm p))
        ((e.baseSet ∩ e'.baseSet) ×ˢ univ) :=
      e'.continuousOn.comp (e.toOpenPartialHomeomorph.continuousOn_symm.mono fun p hp ↦
          e.mem_target.2 hp.1.1)
        fun p hp ↦ e'.mem_source.2 (by rw [e.proj_symm_apply' hp.1.1]; exact hp.1.2)
    refine (continuous_snd.comp_continuousOn h).congr fun p hp ↦ ?_
    rw [Function.comp_apply, ← e.mk_coordChange e' hp.1.1 hp.1.2]

instance {a : ℕ∞ω} [ContMDiffFiberBundle ∞ F E IB IF] [h : ENat.LEInfty a] :
    ContMDiffFiberBundle a F E IB IF :=
  ContMDiffFiberBundle.of_le (n := ∞) h.out

instance {a : ℕ∞ω} [ContMDiffFiberBundle ω F E IB IF] : ContMDiffFiberBundle a F E IB IF :=
  ContMDiffFiberBundle.of_le (n := ω) le_top

instance [ContMDiffFiberBundle 2 F E IB IF] : ContMDiffFiberBundle 1 F E IB IF :=
  ContMDiffFiberBundle.of_le (n := 2) one_le_two

instance [ContMDiffFiberBundle 3 F E IB IF] : ContMDiffFiberBundle 2 F E IB IF :=
  ContMDiffFiberBundle.of_le (n := 3) (by norm_cast)

variable [ContMDiffFiberBundle n F E IB IF]

/-- For a fixed fibre coordinate `v`, the coordinate change between two trivializations of the
atlas of a `C^n` fibre bundle is a `C^n` function of the base point on the overlap of their base
sets. -/
theorem contMDiffOn_coordChange_apply (e e' : Trivialization F (π F E))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] (v : F) :
    ContMDiffOn IB IF n (fun b ↦ e.coordChange e' b v) (e.baseSet ∩ e'.baseSet) :=
  (ContMDiffFiberBundle.contMDiffOn_coordChange e e').comp
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun _ hb ↦ ⟨hb, mem_univ _⟩

variable (IB IF) in
/-- The transition map between two trivializations of the atlas of a `C^n` fibre bundle is `C^n`
on its source, as a map of the product manifold `B × F`. -/
theorem contMDiffOn_symm_trans (e e' : Trivialization F (π F E)) [MemTrivializationAtlas e]
    [MemTrivializationAtlas e'] :
    ContMDiffOn (IB.prod IF) (IB.prod IF) n
      (e.toOpenPartialHomeomorph.symm ≫ₕ e'.toOpenPartialHomeomorph)
      ((e.baseSet ∩ e'.baseSet) ×ˢ univ) := by
  refine (contMDiffOn_fst.prodMk (ContMDiffFiberBundle.contMDiffOn_coordChange e e')).congr ?_
  rintro ⟨b, v⟩ ⟨hb, -⟩
  exact (e.mk_coordChange e' hb.1 hb.2 v).symm

/-- The trivializations of a `C^n` fibre bundle, viewed as charts of the total space with values
in the manifold `B × F`, have transition maps in the groupoid of `C^n` local diffeomorphisms of
`B × F`. -/
instance hasGroupoid :
    HasGroupoid (TotalSpace F E) (contMDiffGroupoid (IB.prod IF) n (B × F)) where
  compatible := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    have : MemTrivializationAtlas e := ⟨he⟩
    have : MemTrivializationAtlas e' := ⟨he'⟩
    refine mem_contMDiffGroupoid_iff.2 ⟨?_, ?_⟩
    · -- The source of the transition map is the product of the base overlap with the fibre.
      have hs : (e.toOpenPartialHomeomorph.symm ≫ₕ e'.toOpenPartialHomeomorph).source =
          (e.baseSet ∩ e'.baseSet) ×ˢ univ := e.symm_trans_source_eq e'
      exact hs ▸ contMDiffOn_symm_trans IB IF e e'
    · -- The inverse of the transition map from `e` to `e'` is the transition map from `e'` to `e`.
      have hs : (e.toOpenPartialHomeomorph.symm ≫ₕ e'.toOpenPartialHomeomorph).target =
          (e'.baseSet ∩ e.baseSet) ×ˢ univ := by
        rw [inter_comm]
        exact e.symm_trans_target_eq e'
      rw [hs, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm]
      exact contMDiffOn_symm_trans IB IF e' e

end ContMDiffFiberBundle

variable (n B F IB IF) in
/-- The trivial bundle `B × F` with a manifold `F` as fibre is a `C^n` fibre bundle: its atlas
consists of a single trivialization, whose coordinate change with itself is the identity. -/
instance ContMDiffFiberBundle.trivial : ContMDiffFiberBundle n F (Bundle.Trivial B F) IB IF where
  contMDiffOn_coordChange e e' _ _ := by
    obtain rfl := Bundle.Trivial.eq_trivialization B F e
    obtain rfl := Bundle.Trivial.eq_trivialization B F e'
    exact contMDiffOn_snd.congr fun p _ ↦
      Trivialization.coordChange_same_apply _ (by simp) p.2

variable (F E) in
/-- A copy of the total space of a fibre bundle whose model fibre `F` is a manifold modelled on
`HF`. It carries the topology of `Bundle.TotalSpace F E` and the charts obtained by following the
trivializations of the atlas with product charts of `B × F`, modelled on `ModelProd HB HF`. -/
-- Lean's module system needs this body to compile the instances on the copy and its carrier maps.
@[expose] def ManifoldTotalSpace := TotalSpace F E

namespace ManifoldTotalSpace

/-- The copy carries the topology of the total space. -/
instance : TopologicalSpace (ManifoldTotalSpace F E) :=
  inferInstanceAs (TopologicalSpace (TotalSpace F E))

variable (F E) in
/-- The identity homeomorphism from the total space to its copy charted through the fibre. -/
def homeomorph : TotalSpace F E ≃ₜ ManifoldTotalSpace F E where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

section Proj

omit [TopologicalSpace B] [∀ b, TopologicalSpace (E b)] [TopologicalSpace F] [FiberBundle F E]

variable (F E) in
/-- The base point of a point of the charted total space. -/
abbrev proj (x : ManifoldTotalSpace F E) : B :=
  ((homeomorph F E).symm x).proj

variable (F) in
/-- The base point of the charted point over `b` is `b`. -/
@[simp]
theorem proj_homeomorph (b : B) (p : E b) : proj F E (homeomorph F E ⟨b, p⟩) = b := by
  rw [proj, Homeomorph.symm_apply_apply]

variable (F E) in
/-- The charted total space as the sigma type of the fibres: a point corresponds to its base point
together with its point of the fibre. -/
def equivSigma : ManifoldTotalSpace F E ≃ Σ b, E b where
  toFun x := ⟨proj F E x, ((homeomorph F E).symm x).snd⟩
  invFun v := homeomorph F E ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem equivSigma_apply (x : ManifoldTotalSpace F E) :
    equivSigma F E x = ⟨proj F E x, ((homeomorph F E).symm x).snd⟩ :=
  (rfl)

/-- The point of the charted total space given by `v` in the fibre over `b` corresponds to the
pair `⟨b, v⟩`. -/
@[simp]
theorem equivSigma_homeomorph (b : B) (v : E b) :
    equivSigma F E (homeomorph F E ⟨b, v⟩) = ⟨b, v⟩ :=
  (rfl)

@[simp]
theorem equivSigma_symm_apply (v : Σ b, E b) :
    (equivSigma F E).symm v = homeomorph F E ⟨v.1, v.2⟩ :=
  (rfl)

/-- **A map lying over a map to the base is a family of points of the fibres.** If `q x` lies over
`f x` for every `x ∈ s` and the fibres over `f` are nonempty, then on `s` the map `q` is
`x ↦ ⟨f x, σ x⟩` for a family `σ x` of points of the fibres over `f x`. -/
theorem exists_eqOn_homeomorph_mk {M : Type*} {f : M → B} {q : M → ManifoldTotalSpace F E}
    {s : Set M} [∀ x, Nonempty (E (f x))] (h : ∀ x ∈ s, proj F E (q x) = f x) :
    ∃ σ : ∀ x, E (f x), Set.EqOn (fun x ↦ homeomorph F E ⟨f x, σ x⟩) q s := by
  classical
  refine ⟨fun x ↦ if hx : proj F E (q x) = f x then
    cast (congrArg E hx) ((homeomorph F E).symm (q x)).snd else Classical.arbitrary _,
    fun x hx ↦ ?_⟩
  simp only [dite_eq_left (h x hx)]
  exact (congrArg (homeomorph F E) (TotalSpace.mk_cast (h x hx) _)).trans
    (Homeomorph.apply_symm_apply _ _)

end Proj

variable (F E) in
/-- For a nonempty model fibre, the projection of the charted total space is surjective. -/
theorem proj_surjective [Nonempty F] : Function.Surjective (proj F E) :=
  (FiberBundle.surjective_proj F E).comp (homeomorph F E).symm.surjective

/-- **A locally constant function on the total space that is constant on the fibres is constant**,
over a preconnected base and for a nonempty model fibre. It is the pullback of a function on the
base, whose level sets are the images of its level sets on the total space, hence open because the
projection is an open map. -/
theorem apply_eq_of_isLocallyConstant_of_proj_eq [Nonempty F] [PreconnectedSpace B] {α : Type*}
    {f : ManifoldTotalSpace F E → α} (hf : IsLocallyConstant f)
    (hfib : ∀ x y, proj F E x = proj F E y → f x = f y) (x y : ManifoldTotalSpace F E) :
    f x = f y := by
  have hsurj := proj_surjective F E
  have hπ : IsOpenMap (proj F E) :=
    (FiberBundle.isOpenMap_proj F E).comp (homeomorph F E).symm.isOpenMap
  set g := f ∘ Function.surjInv hsurj
  have hfg : f = g ∘ proj F E :=
    funext fun x ↦ hfib _ _ (Function.surjInv_eq hsurj _).symm
  have hg : IsLocallyConstant g := fun s ↦ by
    rw [← hsurj.image_preimage (g ⁻¹' s), ← Set.preimage_comp, ← hfg]
    exact hπ _ (hf s)
  rw [hfg, Function.comp_apply, Function.comp_apply, hg.apply_eq_of_preconnectedSpace]

section FiberwiseMap

omit [TopologicalSpace B] [∀ b, TopologicalSpace (E b)] [TopologicalSpace F] [FiberBundle F E]

variable {F' : Type*} {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')]

/-- The map on charted total spaces induced by a family of maps between fibres over the same
base. No continuity or smoothness of the family is assumed. -/
def fiberwiseMap (φ : ∀ b, E b → E' b) (x : ManifoldTotalSpace F E) :
    ManifoldTotalSpace F' E' :=
  homeomorph F' E' ⟨((homeomorph F E).symm x).proj, φ _ ((homeomorph F E).symm x).snd⟩

/-- A fibrewise map evaluated on a point transported from the original total space. -/
@[simp]
theorem fiberwiseMap_homeomorph (φ : ∀ b, E b → E' b) (p : TotalSpace F E) :
    fiberwiseMap φ (homeomorph F E p) = homeomorph F' E' ⟨p.proj, φ _ p.snd⟩ := by
  unfold fiberwiseMap
  rw [Homeomorph.symm_apply_apply]

/-- Reading a fibrewise map back in the original total space evaluates the map on its fibre. -/
@[simp]
theorem homeomorph_symm_fiberwiseMap (φ : ∀ b, E b → E' b) (x : ManifoldTotalSpace F E) :
    (homeomorph F' E').symm (fiberwiseMap φ x) =
      ⟨((homeomorph F E).symm x).proj, φ _ ((homeomorph F E).symm x).snd⟩ := by
  simp [fiberwiseMap]

/-- A fibrewise map lies over the identity of the base. -/
@[simp]
theorem proj_fiberwiseMap (φ : ∀ b, E b → E' b) (x : ManifoldTotalSpace F E) :
    proj F' E' (fiberwiseMap φ x) = proj F E x := by
  simp only [proj, homeomorph_symm_fiberwiseMap]

/-- A fibrewise map lies over the identity of the base, as an equation of maps. -/
theorem proj_comp_fiberwiseMap (φ : ∀ b, E b → E' b) :
    proj F' E' ∘ fiberwiseMap (F := F) φ = proj F E :=
  funext (proj_fiberwiseMap φ)

/-- The fibrewise map of the identity maps is the identity on the charted total space. -/
@[simp]
theorem fiberwiseMap_id :
    fiberwiseMap (F := F) (F' := F) (fun b ↦ (id : E b → E b)) = id := by
  funext x
  obtain ⟨p, rfl⟩ := (homeomorph F E).surjective x
  simp

/-- The fibrewise map of a family of composites is the composite of the fibrewise maps. -/
theorem fiberwiseMap_comp {F'' : Type*} {E'' : B → Type*}
    [TopologicalSpace (TotalSpace F'' E'')]
    (ψ : ∀ b, E' b → E'' b) (φ : ∀ b, E b → E' b) :
    fiberwiseMap (F := F) (F' := F'') (fun b ↦ ψ b ∘ φ b) =
      fiberwiseMap (F := F') ψ ∘ fiberwiseMap φ := by
  funext x
  obtain ⟨p, rfl⟩ := (homeomorph F E).surjective x
  simp

/-- Expanding `fiberwiseMap` as a function through `homeomorph`. -/
theorem fiberwiseMap_eq (φ : ∀ b, E b → E' b) :
    fiberwiseMap (F := F) φ = fun x : ManifoldTotalSpace F E ↦
      homeomorph F' E' ⟨((homeomorph F E).symm x).proj, φ _ ((homeomorph F E).symm x).snd⟩ := by
  unfold fiberwiseMap; rfl

/-- A fibrewise map of charted total spaces is continuous exactly when it is continuous as a map
between the original total spaces. -/
@[simp]
theorem continuous_fiberwiseMap_iff {φ : ∀ b, E b → E' b} :
    Continuous (fiberwiseMap (F := F) (F' := F') φ) ↔
      Continuous fun p : TotalSpace F E ↦ (⟨p.proj, φ p.proj p.snd⟩ : TotalSpace F' E') := by
  rw [← (homeomorph F E).comp_continuous_iff', ← (homeomorph F' E').comp_continuous_iff]
  simp only [Function.comp_def, fiberwiseMap_homeomorph]

end FiberwiseMap

section SMul

omit [TopologicalSpace B] [∀ b, TopologicalSpace (E b)] [TopologicalSpace F] [FiberBundle F E]

/-- A family of scalar actions on the fibres of a bundle acts fibrewise on the charted total space,
preserving base points. -/
instance instSMul {α : Type*} [∀ b, SMul α (E b)] : SMul α (ManifoldTotalSpace F E) where
  smul a := fiberwiseMap fun _ ↦ (a • ·)

/-- Fibrewise scalar multiplication evaluated on a point transported from the original total
space. -/
@[simp]
theorem smul_homeomorph {α : Type*} [∀ b, SMul α (E b)] (a : α) (p : TotalSpace F E) :
    a • homeomorph F E p = homeomorph F E ⟨p.proj, a • p.snd⟩ :=
  fiberwiseMap_homeomorph _ p

/-- The homeomorphism from the original total space intertwines the two fibrewise actions.
Use this form to keep the action on the entire point. The simp rule `smul_homeomorph` instead
expands it in the fibre coordinate. -/
theorem smul_homeomorph_eq {α : Type*} [∀ b, SMul α (E b)] (a : α) (p : TotalSpace F E) :
    a • homeomorph F E p = homeomorph F E (a • p) := by
  rw [smul_homeomorph, ← TotalSpace.smul_mk, TotalSpace.eta]

/-- Reading fibrewise scalar multiplication back in the original total space acts on the fibre
coordinate. -/
@[simp]
theorem homeomorph_symm_smul {α : Type*} [∀ b, SMul α (E b)] (a : α)
    (x : ManifoldTotalSpace F E) :
    (homeomorph F E).symm (a • x) =
      ⟨((homeomorph F E).symm x).proj, a • ((homeomorph F E).symm x).snd⟩ :=
  homeomorph_symm_fiberwiseMap _ x

/-- The inverse homeomorphism also intertwines the two fibrewise actions. As in
`smul_homeomorph_eq`, this form keeps the action on the entire point. -/
theorem homeomorph_symm_smul_eq {α : Type*} [∀ b, SMul α (E b)] (a : α)
    (x : ManifoldTotalSpace F E) :
    (homeomorph F E).symm (a • x) = a • (homeomorph F E).symm x := by
  rw [homeomorph_symm_smul, ← TotalSpace.smul_mk, TotalSpace.eta]

/-- Fibrewise scalar multiplication preserves base points. -/
theorem proj_smul {α : Type*} [∀ b, SMul α (E b)] (a : α) (x : ManifoldTotalSpace F E) :
    proj F E (a • x) = proj F E x := by
  rw [proj, homeomorph_symm_smul_eq, TotalSpace.proj_smul]

/-- If scalar multiplication is cancellative on each fibre, it is cancellative on the
charted total space. In particular, a group acting freely on each fibre acts freely here. -/
instance instIsCancelSMul {α : Type*} [∀ b, SMul α (E b)] [∀ b, IsCancelSMul α (E b)] :
    IsCancelSMul α (ManifoldTotalSpace F E) where
  left_cancel' a x y h := by
    obtain ⟨⟨b, p⟩, rfl⟩ := (homeomorph F E).surjective x
    obtain ⟨⟨c, q⟩, rfl⟩ := (homeomorph F E).surjective y
    have hbc := congrArg (proj F E) h
    simp only [proj_smul, proj_homeomorph] at hbc
    subst hbc
    rw [smul_homeomorph, smul_homeomorph, (homeomorph F E).injective.eq_iff,
      TotalSpace.mk_inj] at h
    rw [IsCancelSMul.left_cancel a p q h]
  right_cancel' a b x h := by
    obtain ⟨⟨c, p⟩, rfl⟩ := (homeomorph F E).surjective x
    rw [smul_homeomorph, smul_homeomorph, (homeomorph F E).injective.eq_iff,
      TotalSpace.mk_inj] at h
    exact IsCancelSMul.right_cancel a b p h

open MulOpposite in
/-- If the right action is transitive on each fibre, any two points of the charted total space
with the same projection differ by a right translation. -/
theorem exists_op_smul_eq_of_proj_eq (α : Type*) [∀ b, SMul αᵐᵒᵖ (E b)]
    [∀ b, MulAction.IsPretransitive αᵐᵒᵖ (E b)] {x y : ManifoldTotalSpace F E}
    (h : proj F E x = proj F E y) : ∃ g : α, op g • x = y := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (homeomorph F E).surjective x
  obtain ⟨⟨b', q⟩, rfl⟩ := (homeomorph F E).surjective y
  simp only [proj_homeomorph] at h
  subst h
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq αᵐᵒᵖ p q
  exact ⟨g.unop, by rw [op_unop, smul_homeomorph, hg]⟩

open MulOpposite in
/-- If the right action is transitive on each fibre and `s` lifts a surjection to the base,
every point of the total space is a right translate of a value of `s`. -/
theorem exists_op_smul_lift_eq (α : Type*) [∀ b, SMul αᵐᵒᵖ (E b)]
    [∀ b, MulAction.IsPretransitive αᵐᵒᵖ (E b)] {X : Type*} {p : X → B}
    {s : X → ManifoldTotalSpace F E} (hp : Function.Surjective p)
    (hsp : ∀ e, proj F E (s e) = p e) (x : ManifoldTotalSpace F E) :
    ∃ (e : X) (g : α), op g • s e = x := by
  obtain ⟨e, he⟩ := hp (proj F E x)
  exact ⟨e, exists_op_smul_eq_of_proj_eq α ((hsp e).trans he)⟩

/-- A family of monoid actions on the fibres of a bundle induces a fibrewise monoid action on the
charted total space. -/
instance instMulAction {α : Type*} [Monoid α] [∀ b, MulAction α (E b)] :
    MulAction α (ManifoldTotalSpace F E) where
  one_smul x := by
    obtain ⟨p, rfl⟩ := (homeomorph F E).surjective x
    simp
  mul_smul a₁ a₂ x := by
    obtain ⟨p, rfl⟩ := (homeomorph F E).surjective x
    simp [mul_smul]

/-- A fibrewise map that is equivariant along `f : α → β` on every fibre,
`φ b (a • p) = f a • φ b p`, is equivariant along `f` on the charted total space. -/
theorem fiberwiseMap_smul {F' : Type*} {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')]
    {α β : Type*} [∀ b, SMul α (E b)] [∀ b, SMul β (E' b)] {f : α → β}
    {φ : ∀ b, E b → E' b} (hφ : ∀ b (p : E b) (a : α), φ b (a • p) = f a • φ b p) (a : α)
    (x : ManifoldTotalSpace F E) :
    fiberwiseMap (F' := F') φ (a • x) = f a • fiberwiseMap φ x := by
  obtain ⟨p, rfl⟩ := (homeomorph F E).surjective x
  simp only [smul_homeomorph, fiberwiseMap_homeomorph, hφ]

end SMul

/-- The copy is charted by the trivializations of the atlas followed by the charts of the product
manifold `B × F`. -/
instance : ChartedSpace (ModelProd HB HF) (ManifoldTotalSpace F E) :=
  ChartedSpace.comp (ModelProd HB HF) (B × F) (TotalSpace F E)

/-- The fibrewise map of identity equivalences is `C^n`. -/
theorem contMDiff_fiberwiseMap_refl :
    ContMDiff (IB.prod IF) (IB.prod IF) n
      (fiberwiseMap (F := F) (F' := F) fun b ↦ Equiv.refl (E b)) := by
  simpa only [Equiv.coe_refl, fiberwiseMap_id] using
    (contMDiff_id : ContMDiff (IB.prod IF) (IB.prod IF) n
      (id : ManifoldTotalSpace F E → ManifoldTotalSpace F E))

/-- **A fibrewise map is `C^0` for the charts through the fibres exactly when it is continuous**
between the total spaces. -/
theorem contMDiff_zero_fiberwiseMap_iff {F' : Type*} {E' : B → Type*}
    {EF' : Type*} [NormedAddCommGroup EF'] [NormedSpace 𝕜 EF'] {HF' : Type*}
    [TopologicalSpace HF'] {IF' : ModelWithCorners 𝕜 EF' HF'}
    [TopologicalSpace F'] [ChartedSpace HF' F']
    [TopologicalSpace (TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E']
    {φ : ∀ b, E b → E' b} :
    ContMDiff (IB.prod IF) (IB.prod IF') 0 (fiberwiseMap (F := F) (F' := F') φ) ↔
      Continuous fun p : TotalSpace F E ↦ (⟨p.proj, φ p.proj p.snd⟩ : TotalSpace F' E') :=
  contMDiff_zero_iff.trans continuous_fiberwiseMap_iff

/-- The fibrewise map of a family of composites is `C^n` when both fibrewise maps are. -/
theorem _root_.ContMDiff.fiberwiseMap_comp {F' : Type*} {F'' : Type*}
    {E' : B → Type*} {E'' : B → Type*}
    {EF' : Type*} [NormedAddCommGroup EF'] [NormedSpace 𝕜 EF'] {HF' : Type*}
    [TopologicalSpace HF'] {IF' : ModelWithCorners 𝕜 EF' HF'}
    [TopologicalSpace F'] [ChartedSpace HF' F']
    {EF'' : Type*} [NormedAddCommGroup EF''] [NormedSpace 𝕜 EF''] {HF'' : Type*}
    [TopologicalSpace HF''] {IF'' : ModelWithCorners 𝕜 EF'' HF''}
    [TopologicalSpace F''] [ChartedSpace HF'' F'']
    [TopologicalSpace (TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E']
    [TopologicalSpace (TotalSpace F'' E'')] [∀ b, TopologicalSpace (E'' b)] [FiberBundle F'' E'']
    {ψ : ∀ b, E' b → E'' b} {φ : ∀ b, E b → E' b}
    (hψ : ContMDiff (IB.prod IF') (IB.prod IF'') n (fiberwiseMap (F := F') (F' := F'') ψ))
    (hφ : ContMDiff (IB.prod IF) (IB.prod IF') n (fiberwiseMap (F := F) (F' := F') φ)) :
    ContMDiff (IB.prod IF) (IB.prod IF'') n
      (fiberwiseMap (F := F) (F' := F'') fun b ↦ ψ b ∘ φ b) := by
  rw [ManifoldTotalSpace.fiberwiseMap_comp (F' := F')]
  exact hψ.comp hφ

/-- The preferred chart at a point is the trivialization at its base point followed by the
product of the charts of the base and of the fibre at its coordinates. -/
theorem chartAt_homeomorph (x : TotalSpace F E) :
    chartAt (ModelProd HB HF) (homeomorph F E x) =
      (homeomorph F E).symm.transOpenPartialHomeomorph
        ((trivializationAt F E x.proj).toOpenPartialHomeomorph ≫ₕ
          (chartAt HB x.proj).prod (chartAt HF (trivializationAt F E x.proj x).2)) := by
  have hx : (trivializationAt F E x.proj x).1 = x.proj :=
    (trivializationAt F E x.proj).coe_fst' (mem_baseSet_trivializationAt F E x.proj)
  -- By definition of `ChartedSpace.comp`, the chart is the trivialization at `x.proj` followed by
  -- the product chart at the point `trivializationAt F E x.proj x` of `B × F`.
  have h : chartAt (ModelProd HB HF) (homeomorph F E x) =
      (homeomorph F E).symm.transOpenPartialHomeomorph
        ((trivializationAt F E x.proj).toOpenPartialHomeomorph ≫ₕ
          (chartAt HB (trivializationAt F E x.proj x).1).prod
            (chartAt HF (trivializationAt F E x.proj x).2)) :=
    rfl
  rw [h, hx]

/-- In the preferred extended chart at `x`, a point `y` of the total space has coordinates the
extended charts of the base and of the fibre applied to its coordinates in the trivialization at
the base point of `x`. -/
theorem extChartAt_homeomorph_apply (x y : TotalSpace F E) :
    extChartAt (IB.prod IF) (homeomorph F E x) (homeomorph F E y) =
      (extChartAt IB x.proj (trivializationAt F E x.proj y).1,
        extChartAt IF (trivializationAt F E x.proj x).2 (trivializationAt F E x.proj y).2) := by
  -- Unfold the extended chart into the trivialization followed by the product model and chart.
  simp only [extChartAt_coe, Function.comp_apply, chartAt_homeomorph,
    Homeomorph.transOpenPartialHomeomorph_apply, Homeomorph.symm_apply_apply,
    OpenPartialHomeomorph.coe_trans, Trivialization.coe_coe, modelWithCorners_prod_coe]
  -- The product chart acts componentwise. Its codomain is the synonym `ModelProd HB HF`, which
  -- keeps `simp` from matching `OpenPartialHomeomorph.prod_apply`, so it is rewritten instead.
  rw [OpenPartialHomeomorph.prod_apply, Prod.map_apply]

/-- Read through the inverse of a preferred extended chart of the total space, the projection
followed by the extended chart of the base at the same base point is the first coordinate. -/
theorem extChartAt_proj_extChartAt_symm (x : TotalSpace F E) {y : EB × EF}
    (hy : y ∈ (extChartAt (IB.prod IF) (homeomorph F E x)).target) :
    extChartAt IB x.proj
        ((homeomorph F E).symm ((extChartAt (IB.prod IF) (homeomorph F E x)).symm y)).proj =
      y.1 := by
  obtain ⟨w, hw⟩ :=
    (homeomorph F E).surjective ((extChartAt (IB.prod IF) (homeomorph F E x)).symm y)
  rw [← hw, Homeomorph.symm_apply_apply]
  -- The point `w` lies in the source of the trivialization at the base point of `x`.
  have hws : w ∈ (trivializationAt F E x.proj).source := by
    have h := (extChartAt (IB.prod IF) (homeomorph F E x)).map_target hy
    rw [← hw, extChartAt_source, chartAt_homeomorph] at h
    simp only [Homeomorph.transOpenPartialHomeomorph_source, mem_preimage,
      Homeomorph.symm_apply_apply, OpenPartialHomeomorph.trans_source] at h
    exact h.1
  have hy' := (extChartAt (IB.prod IF) (homeomorph F E x)).right_inv hy
  rw [← hw, extChartAt_homeomorph_apply] at hy'
  rw [← hy', (trivializationAt F E x.proj).coe_fst'
    ((trivializationAt F E x.proj).mem_source.1 hws)]

/-- A map into the total space is `C^n` within a set at a point, for the charts through the fibre,
exactly when its projection to the base and its fibre coordinate in the trivialization at the base
point are `C^n` there. -/
protected theorem contMDiffWithinAt_iff {f : M → TotalSpace F E} {s : Set M} {x₀ : M} :
    ContMDiffWithinAt IM (IB.prod IF) n (fun x ↦ homeomorph F E (f x)) s x₀ ↔
      ContMDiffWithinAt IM IB n (fun x ↦ (f x).proj) s x₀ ∧
        ContMDiffWithinAt IM IF n (fun x ↦ (trivializationAt F E (f x₀).proj (f x)).2) s x₀ := by
  have hc : ContinuousWithinAt (fun x ↦ homeomorph F E (f x)) s x₀ ↔ ContinuousWithinAt f s x₀ :=
    (homeomorph F E).comp_continuousWithinAt_iff f s x₀
  simp +singlePass only [contMDiffWithinAt_iff_target]
  rw [and_and_and_comm, ← FiberBundle.continuousWithinAt_totalSpace, hc, and_congr_right_iff]
  intro hf
  rw [contMDiffWithinAt_prod_module_iff]
  have h1 : (fun x ↦ (f x).proj) ⁻¹' (trivializationAt F E (f x₀).proj).baseSet ∈ 𝓝[s] x₀ :=
    ((FiberBundle.continuous_proj F E).continuousWithinAt.comp hf (mapsTo_image f s))
      ((Trivialization.open_baseSet _).mem_nhds (mem_baseSet_trivializationAt F E _))
  refine and_congr (EventuallyEq.contMDiffWithinAt_iff (eventually_of_mem h1 fun x hx ↦ ?_) ?_)
    (EventuallyEq.contMDiffWithinAt_iff (Eventually.of_forall fun x ↦ ?_) ?_)
  · simp only [Function.comp_apply, extChartAt_homeomorph_apply]
    rw [Trivialization.coe_fst' _ hx]
  · simp only [Function.comp_apply, extChartAt_homeomorph_apply]
    rw [Trivialization.coe_fst' _ (mem_baseSet_trivializationAt F E (f x₀).proj)]
  · simp only [Function.comp_apply, extChartAt_homeomorph_apply]
  · simp only [Function.comp_apply, extChartAt_homeomorph_apply]

/-- A map into the total space is `C^n` at a point, for the charts through the fibre, exactly when
its projection to the base and its fibre coordinate in the trivialization at the base point are
`C^n` there. -/
protected theorem contMDiffAt_iff {f : M → TotalSpace F E} {x₀ : M} :
    ContMDiffAt IM (IB.prod IF) n (fun x ↦ homeomorph F E (f x)) x₀ ↔
      ContMDiffAt IM IB n (fun x ↦ (f x).proj) x₀ ∧
        ContMDiffAt IM IF n (fun x ↦ (trivializationAt F E (f x₀).proj (f x)).2) x₀ := by
  simp_rw [← contMDiffWithinAt_univ]
  exact ManifoldTotalSpace.contMDiffWithinAt_iff

variable (n F E IB IF) in
/-- The projection of the total space to the base is `C^n`. -/
theorem contMDiff_proj :
    ContMDiff (IB.prod IF) IB n fun x : ManifoldTotalSpace F E ↦ ((homeomorph F E).symm x).proj :=
  fun x ↦ (ManifoldTotalSpace.contMDiffAt_iff.1 (contMDiffAt_id (x := x).congr_of_eventuallyEq
    (.of_forall (homeomorph F E).apply_symm_apply))).1

/-- The projection of the total space to the base is differentiable. -/
theorem mdifferentiableAt_proj (x : ManifoldTotalSpace F E) :
    MDifferentiableAt (IB.prod IF) IB (proj F E) x :=
  (contMDiff_proj 1 F E IB IF x).mdifferentiableAt one_ne_zero

/-- **The derivative of the projection undoes the derivative of a section.** For a section `s` of
`E` differentiable at `x`, read in the charted total space, `dπ (ds v) = v`. -/
theorem mfderiv_proj_mfderiv_homeomorph_mk {s : ∀ y, E y} {x : B}
    (hs : MDifferentiableAt IB (IB.prod IF) (fun y ↦ homeomorph F E ⟨y, s y⟩) x)
    (v : TangentSpace IB x) :
    mfderiv (IB.prod IF) IB (proj F E) (homeomorph F E ⟨x, s x⟩)
        (mfderiv IB (IB.prod IF) (fun y ↦ homeomorph F E ⟨y, s y⟩) x v) = v := by
  have hcomp := mfderiv_comp x (mdifferentiableAt_proj (IB := IB) (IF := IF) _) hs
  have hid : proj F E ∘ (fun y ↦ homeomorph F E ⟨y, s y⟩) = id :=
    funext fun y ↦ proj_homeomorph F y _
  rw [hid, mfderiv_id] at hcomp
  exact (congrArg (fun T ↦ T v) hcomp).symm

/-- **The derivative of a fibrewise map commutes with the derivatives of the projections**: for a
fibrewise map `φ` differentiable at `x`, `dπ (dφ v) = dπ v`. -/
theorem mfderiv_proj_mfderiv_fiberwiseMap
    {F' EF' HF' : Type*} [NormedAddCommGroup EF'] [NormedSpace 𝕜 EF'] [TopologicalSpace HF']
    {IF' : ModelWithCorners 𝕜 EF' HF'} [TopologicalSpace F'] [ChartedSpace HF' F']
    {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)]
    [FiberBundle F' E'] {φ : ∀ b, E b → E' b} {x : ManifoldTotalSpace F E}
    (hφ : MDifferentiableAt (IB.prod IF) (IB.prod IF') (fiberwiseMap (F' := F') φ) x)
    (v : TangentSpace (IB.prod IF) x) :
    mfderiv (IB.prod IF') IB (proj F' E') (fiberwiseMap φ x)
        (mfderiv (IB.prod IF) (IB.prod IF') (fiberwiseMap (F' := F') φ) x v) =
      mfderiv (IB.prod IF) IB (proj F E) x v := by
  rw [← mfderiv_comp_apply x (mdifferentiableAt_proj _) hφ,
    proj_comp_fiberwiseMap φ]

variable (n IB IF) in
/-- Near a point `x` of the total space, the fibre coordinate in the trivialization at the base
point of `x` is `C^n`. -/
theorem contMDiffAt_trivializationAt_snd (x : ManifoldTotalSpace F E) :
    ContMDiffAt (IB.prod IF) IF n
      (fun y ↦ (trivializationAt F E ((homeomorph F E).symm x).proj ((homeomorph F E).symm y)).2)
      x :=
  (ManifoldTotalSpace.contMDiffAt_iff.1 (contMDiffAt_id (x := x).congr_of_eventuallyEq
    (.of_forall (homeomorph F E).apply_symm_apply))).2

/-- The local section of the preferred trivialization with constant fibre coordinate `v` is
`C^n` at its centre. Smoothness of the bundle's coordinate changes is not needed. -/
theorem contMDiffAt_trivializationAt_symm (b₀ : B) (v : F) :
    ContMDiffAt IB (IB.prod IF) n
      (fun b ↦ homeomorph F E ((trivializationAt F E b₀).toOpenPartialHomeomorph.symm (b, v)))
      b₀ := by
  set e := trivializationAt F E b₀
  have hx : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E b₀
  have hb : (e.toOpenPartialHomeomorph.symm (b₀, v)).proj = b₀ := e.proj_symm_apply' hx
  refine ManifoldTotalSpace.contMDiffAt_iff.2 ⟨contMDiffAt_id.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [e.open_baseSet.mem_nhds hx] with b hb
    exact e.proj_symm_apply' hb
  · rw [hb]
    refine (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx] with b hb
    exact congrArg Prod.snd (e.apply_symm_apply' hb)

/-- The fibre-valued inverse of the preferred trivialization with constant coordinate `v`
defines a `C^n` local section at its centre. -/
theorem contMDiffAt_totalSpaceMk_trivializationAt_symm [∀ b, Nonempty (E b)] (b₀ : B) (v : F) :
    ContMDiffAt IB (IB.prod IF) n
      (fun b ↦ homeomorph F E ⟨b, (trivializationAt F E b₀).symm b v⟩) b₀ := by
  refine (contMDiffAt_trivializationAt_symm b₀ v).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt F E b₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F E b₀)] with b hb
  exact congrArg (homeomorph F E) ((trivializationAt F E b₀).mk_symm hb v)

/-- Composing a `C^n` fibrewise map with the constant-coordinate local section of a preferred
trivialization along a `C^n` base map yields a `C^n` map at the point. -/
theorem contMDiffAt_section_comp [∀ b, Nonempty (E b)]
    {F' EF' HF' : Type*} [NormedAddCommGroup EF'] [NormedSpace 𝕜 EF'] [TopologicalSpace HF']
    {IF' : ModelWithCorners 𝕜 EF' HF'} [TopologicalSpace F'] [ChartedSpace HF' F']
    {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)]
    [FiberBundle F' E'] {φ : ∀ b, E b → E' b} {f : M → B} {x₀ : M} (v : F)
    (hφ : ContMDiffAt (IB.prod IF) (IB.prod IF') n
      (fun x : ManifoldTotalSpace F E ↦ homeomorph F' E'
        ⟨((homeomorph F E).symm x).proj, φ _ ((homeomorph F E).symm x).snd⟩)
      (homeomorph F E ⟨f x₀, (trivializationAt F E (f x₀)).symm (f x₀) v⟩))
    (hf : ContMDiffAt IM IB n f x₀) :
    ContMDiffAt IM (IB.prod IF') n
      (fun y ↦ homeomorph F' E' ⟨f y, φ (f y) ((trivializationAt F E (f x₀)).symm (f y) v)⟩)
      x₀ := by
  have hbase : ContMDiffAt IB (IB.prod IF') n
      (fun b ↦ homeomorph F' E' ⟨b, φ b ((trivializationAt F E (f x₀)).symm b v)⟩) (f x₀) :=
    (hφ.comp (f x₀)
      (contMDiffAt_totalSpaceMk_trivializationAt_symm (f x₀) v)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ by dsimp only [Function.comp_def]; rw [Homeomorph.symm_apply_apply])
  exact hbase.comp x₀ hf

/-- A fibrewise map between bundles with the same model fibre is `C^n` if around each base point
`b₀` it preserves fibre coordinates in `trivializationAt F _ b₀`. -/
theorem contMDiff_fiberwiseMap_of_coord {E' : B → Type*} [TopologicalSpace (TotalSpace F E')]
    [∀ b, TopologicalSpace (E' b)] [FiberBundle F E'] (e : ∀ b, E b → E' b)
    (hcoord : ∀ b₀ : B, ∀ᶠ b in 𝓝 b₀, ∀ z : E b,
      (trivializationAt F E' b₀ ⟨b, e b z⟩).2 = (trivializationAt F E b₀ ⟨b, z⟩).2) :
    ContMDiff (IB.prod IF) (IB.prod IF) n (fiberwiseMap (F := F) (F' := F) e) := by
  intro y₀
  rw [fiberwiseMap_eq, ManifoldTotalSpace.contMDiffAt_iff]
  let b₀ := ((homeomorph F E).symm y₀).proj
  have hπ := contMDiff_proj n F E IB IF y₀
  refine ⟨hπ, (contMDiffAt_trivializationAt_snd n IB IF y₀).congr_of_eventuallyEq ?_⟩
  filter_upwards [hπ.continuousAt.eventually (hcoord b₀)] with y hy
  obtain ⟨⟨b, z⟩, rfl⟩ := (homeomorph F E).surjective y
  rw [Homeomorph.symm_apply_apply]
  exact hy z

section
variable {E' : B → Type*} [TopologicalSpace (TotalSpace F E')] [∀ b, TopologicalSpace (E' b)]
  [FiberBundle F E'] (e : ∀ b, E b ≃ E' b)
  (hcoord : ∀ b₀ : B, ∀ᶠ b in 𝓝 b₀, ∀ z : E b,
    (trivializationAt F E b₀ ⟨b, z⟩).2 = (trivializationAt F E' b₀ ⟨b, e b z⟩).2)

/-- A family of fibrewise equivalences that locally preserves fibre coordinates in preferred
trivializations induces a `C^n` diffeomorphism of charted total spaces. -/
noncomputable def diffeomorphOfCoordEq :
    ManifoldTotalSpace F E ≃ₘ^n⟮IB.prod IF, IB.prod IF⟯ ManifoldTotalSpace F E' where
  toFun := fiberwiseMap fun b ↦ e b
  invFun := fiberwiseMap fun b ↦ (e b).symm
  left_inv z := by obtain ⟨z, rfl⟩ := (homeomorph F E).surjective z; simp
  right_inv z := by obtain ⟨z, rfl⟩ := (homeomorph F E').surjective z; simp
  contMDiff_toFun := contMDiff_fiberwiseMap_of_coord (fun b ↦ e b) fun b₀ ↦
    (hcoord b₀).mono fun _ hb z ↦ (hb z).symm
  contMDiff_invFun := contMDiff_fiberwiseMap_of_coord (fun b ↦ (e b).symm) fun b₀ ↦
    (hcoord b₀).mono fun b hb w ↦ by
      have h := hb ((e b).symm w); rwa [Equiv.apply_symm_apply] at h

/-- On each fibre, `diffeomorphOfCoordEq` applies the given fibre equivalence. -/
@[simp] theorem diffeomorphOfCoordEq_apply (z : TotalSpace F E) :
    diffeomorphOfCoordEq (n := n) (IB := IB) (IF := IF) e hcoord (homeomorph F E z) =
      homeomorph F E' ⟨z.proj, e z.proj z.snd⟩ :=
  fiberwiseMap_homeomorph (fun b ↦ e b) z

/-- On each fibre, the inverse of `diffeomorphOfCoordEq` applies the inverse fibre equivalence. -/
@[simp] theorem diffeomorphOfCoordEq_symm_apply (z : TotalSpace F E') :
    (diffeomorphOfCoordEq (n := n) (IB := IB) (IF := IF) e hcoord).symm (homeomorph F E' z) =
      homeomorph F E ⟨z.proj, (e z.proj).symm z.snd⟩ :=
  fiberwiseMap_homeomorph (fun b ↦ (e b).symm) z

/-- Reading `diffeomorphOfCoordEq` back in the original total space evaluates `e` on the fibre. -/
@[simp] theorem homeomorph_symm_diffeomorphOfCoordEq_apply (x : ManifoldTotalSpace F E) :
    (homeomorph F E').symm (diffeomorphOfCoordEq (n := n) (IB := IB) (IF := IF) e hcoord x) =
      ⟨((homeomorph F E).symm x).proj, e _ ((homeomorph F E).symm x).snd⟩ :=
  homeomorph_symm_fiberwiseMap (fun b ↦ e b) x

/-- Reading the inverse of `diffeomorphOfCoordEq` back in the original total space evaluates
`e.symm`. -/
@[simp] theorem homeomorph_symm_diffeomorphOfCoordEq_symm_apply (x : ManifoldTotalSpace F E') :
    (homeomorph F E).symm ((diffeomorphOfCoordEq (n := n) (IB := IB) (IF := IF) e hcoord).symm x) =
      ⟨((homeomorph F E').symm x).proj, (e _).symm ((homeomorph F E').symm x).snd⟩ :=
  homeomorph_symm_fiberwiseMap (fun b ↦ (e b).symm) x
end

/-! #### Descent along the projection -/

/-- A map `h` out of the base is `C^n` within `s` at the base point of `x` exactly when its
composite with the projection is `C^n` within the preimage of `s` at `x`. -/
@[simp]
theorem contMDiffWithinAt_comp_proj_iff {h : B → M} {s : Set B} {x : TotalSpace F E} :
    ContMDiffWithinAt (IB.prod IF) IM n (fun y ↦ h ((homeomorph F E).symm y).proj)
        ((fun y ↦ ((homeomorph F E).symm y).proj) ⁻¹' s) (homeomorph F E x) ↔
      ContMDiffWithinAt IB IM n h s x.proj := by
  refine ⟨fun hh ↦ ?_, fun hh ↦ hh.comp_of_eq (contMDiff_proj n F E IB IF _).contMDiffWithinAt
    (mapsTo_preimage _ _) (by simp)⟩
  set e := trivializationAt F E x.proj
  have hx : x.proj ∈ e.baseSet := mem_baseSet_trivializationAt F E x.proj
  have hsx : e.toOpenPartialHomeomorph.symm (x.proj, (e x).2) = x :=
    e.symm_apply_mk_proj (e.mem_source.2 hx)
  -- Near the base point of `x`, the map `h` is the composite of `h ∘ π` with the local section of
  -- `e` through `x`.
  rw [← contMDiffWithinAt_inter (e.open_baseSet.mem_nhds hx)]
  refine (hh.comp_of_eq (contMDiffAt_trivializationAt_symm x.proj (e x).2).contMDiffWithinAt
    (fun b hb ↦ ?_) (by simp [e, hsx])).congr (fun b hb ↦ ?_) (by simp [e, hsx])
  · simpa [(trivializationAt F E x.proj).proj_symm_apply' hb.2] using hb.1
  · simp [(trivializationAt F E x.proj).proj_symm_apply' hb.2]

/-- A map `h` out of the base is `C^n` at the base point of `x` exactly when its composite with the
projection is `C^n` at `x`. -/
@[simp]
theorem contMDiffAt_comp_proj_iff {h : B → M} {x : TotalSpace F E} :
    ContMDiffAt (IB.prod IF) IM n (fun y ↦ h ((homeomorph F E).symm y).proj) (homeomorph F E x) ↔
      ContMDiffAt IB IM n h x.proj := by
  simpa only [preimage_univ, contMDiffWithinAt_univ] using
    contMDiffWithinAt_comp_proj_iff (s := univ) (x := x) (h := h) (IF := IF) (n := n)

/-- For a nonempty fibre, a map `h` out of the base is `C^n` on `s` exactly when its composite with
the projection is `C^n` on the preimage of `s`. -/
@[simp]
theorem contMDiffOn_comp_proj_iff [Nonempty F] {h : B → M} {s : Set B} :
    ContMDiffOn (IB.prod IF) IM n (fun y ↦ h ((homeomorph F E).symm y).proj)
        ((fun y ↦ ((homeomorph F E).symm y).proj) ⁻¹' s) ↔ ContMDiffOn IB IM n h s := by
  refine ⟨fun hh b hb ↦ ?_, fun hh y hy ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := FiberBundle.surjective_proj F E b
    exact contMDiffWithinAt_comp_proj_iff.1 (hh _ (by simpa using hb))
  · obtain ⟨x, rfl⟩ := (homeomorph F E).surjective y
    exact contMDiffWithinAt_comp_proj_iff.2 (hh _ (by simpa using hy))

/-- For a nonempty fibre, a map out of the base is `C^n` exactly when its composite with the
projection is `C^n`. -/
@[simp]
theorem contMDiff_comp_proj_iff [Nonempty F] {h : B → M} :
    ContMDiff (IB.prod IF) IM n (fun y ↦ h ((homeomorph F E).symm y).proj) ↔
      ContMDiff IB IM n h := by
  simpa only [preimage_univ, contMDiffOn_univ] using
    contMDiffOn_comp_proj_iff (s := univ) (h := h) (IF := IF) (n := n)

/-- **Smooth descent along the projection.** For a nonempty fibre, a `C^n` map `g` on the total
space that is constant on each fibre is the composite of a unique `C^n` map of the base with the
projection. -/
theorem existsUnique_contMDiff_comp_proj_eq [Nonempty F] {g : ManifoldTotalSpace F E → M}
    (hg : ContMDiff (IB.prod IF) IM n g)
    (hfib : ∀ x y : TotalSpace F E, x.proj = y.proj → g (homeomorph F E x) = g (homeomorph F E y)) :
    ∃! h : B → M, ContMDiff IB IM n h ∧ ∀ x : TotalSpace F E, h x.proj = g (homeomorph F E x) := by
  have hπ := FiberBundle.surjective_proj F E
  have hh : ∀ x : TotalSpace F E,
      g (homeomorph F E (Function.surjInv hπ x.proj)) = g (homeomorph F E x) :=
    fun x ↦ hfib _ _ (Function.surjInv_eq hπ x.proj)
  refine ⟨fun b ↦ g (homeomorph F E (Function.surjInv hπ b)),
    ⟨(contMDiff_comp_proj_iff (F := F) (E := E) (IF := IF)).1 ?_, hh⟩, ?_⟩
  · refine hg.congr fun y ↦ ?_
    obtain ⟨x, rfl⟩ := (homeomorph F E).surjective y
    simp [hh]
  · rintro h' ⟨-, hh'⟩
    funext b
    obtain ⟨x, rfl⟩ := hπ b
    rw [hh', hh]

/-! #### Fibre coordinates in a fixed trivialization -/

variable (F E) in
/-- The **fibre coordinate** of a point `x` of the charted total space in the trivialization of the
atlas at `b₀`: the second component of `trivializationAt F E b₀` at `x`. Unlike the fibre coordinate
in the trivialization at the base point of `x`, this is one function on the whole total space. It
is `C^n` over the base set of that trivialization
(`TauCeti.ManifoldTotalSpace.contMDiffAt_fiberCoord`). -/
noncomputable def fiberCoord (b₀ : B) (x : ManifoldTotalSpace F E) : F :=
  (trivializationAt F E b₀ ((homeomorph F E).symm x)).2

/-- The fibre coordinate of a point transported from the original total space is the second
component of the trivialization at `b₀`. -/
@[simp]
theorem fiberCoord_homeomorph (b₀ : B) (p : TotalSpace F E) :
    fiberCoord F E b₀ (homeomorph F E p) = (trivializationAt F E b₀ p).2 := by
  rw [fiberCoord, Homeomorph.symm_apply_apply]

/-- If the base point of `x` lies in the base set of the trivialization at `b₀`, so do the base
points of all points near `x`. -/
theorem eventually_mem_baseSet_trivializationAt {b₀ : B} {x : ManifoldTotalSpace F E}
    (hx : ((homeomorph F E).symm x).proj ∈ (trivializationAt F E b₀).baseSet) :
    ∀ᶠ y in 𝓝 x, ((homeomorph F E).symm y).proj ∈ (trivializationAt F E b₀).baseSet :=
  ((FiberBundle.continuous_proj F E).comp (homeomorph F E).symm.continuous).continuousAt
    |>.preimage_mem_nhds ((trivializationAt F E b₀).open_baseSet.mem_nhds hx)

variable [ContMDiffFiberBundle n F E IB IF]

/-- A trivialization of the atlas of a `C^n` fibre bundle is `C^n` on its source, as a map from the
total space to the product manifold `B × F`. -/
theorem contMDiffOn_trivialization (e : Trivialization F (π F E)) [MemTrivializationAtlas e] :
    ContMDiffOn (IB.prod IF) (IB.prod IF) n (fun x ↦ e ((homeomorph F E).symm x))
      ((homeomorph F E).symm ⁻¹' e.source) := by
  intro x hx
  obtain ⟨z, rfl⟩ := (homeomorph F E).surjective x
  rw [mem_preimage, Homeomorph.symm_apply_apply, e.mem_source] at hx
  let e₀ := trivializationAt F E z.proj
  have hz : z.proj ∈ e₀.baseSet := mem_baseSet_trivializationAt F E z.proj
  -- Near `z`, the projection and the fibre coordinate in `e₀` are `C^n`.
  have hproj := contMDiff_proj n F E IB IF (homeomorph F E z)
  have hcoord := contMDiffAt_trivializationAt_snd n IB IF (homeomorph F E z)
  simp only [Homeomorph.symm_apply_apply] at hcoord
  -- The fibre coordinate in `e` is the coordinate change from `e₀` to `e` applied to it.
  have hchange : ContMDiffAt (IB.prod IF) IF n (fun p : B × F ↦ e₀.coordChange e p.1 p.2)
      (z.proj, (e₀ z).2) :=
    (ContMDiffFiberBundle.contMDiffOn_coordChange e₀ e).contMDiffAt
      (((e₀.open_baseSet.inter e.open_baseSet).prod isOpen_univ).mem_nhds ⟨⟨hz, hx⟩, mem_univ _⟩)
  have hU : (fun y ↦ ((homeomorph F E).symm y).proj) ⁻¹' (e₀.baseSet ∩ e.baseSet) ∈
      𝓝 (homeomorph F E z) :=
    ((contMDiff_proj n F E IB IF).continuous.isOpen_preimage _
      (e₀.open_baseSet.inter e.open_baseSet)).mem_nhds (by simpa using ⟨hz, hx⟩)
  refine ((hproj.prodMk (hchange.comp_of_eq (hproj.prodMk hcoord) (by simp [e₀]))
    ).congr_of_eventuallyEq (eventually_of_mem hU fun y hy ↦ ?_)).contMDiffWithinAt
  exact Prod.ext (e.coe_fst' hy.2) (e₀.coordChange_apply_snd e hy.1).symm

/-- The fibre coordinate, in a trivialization of the atlas of a `C^n` fibre bundle, of a map into
the total space is `C^n` on a set where the map is `C^n` and lies over the base set. -/
theorem contMDiffOn_trivialization_snd_comp (e : Trivialization F (π F E))
    [MemTrivializationAtlas e] {f : M → ManifoldTotalSpace F E} {s : Set M}
    (hf : ContMDiffOn IM (IB.prod IF) n f s)
    (hfe : ∀ x ∈ s, ((homeomorph F E).symm (f x)).proj ∈ e.baseSet) :
    ContMDiffOn IM IF n (fun x ↦ (e ((homeomorph F E).symm (f x))).2) s :=
  contMDiff_snd.comp_contMDiffOn
    ((contMDiffOn_trivialization e).comp hf fun x hx ↦ e.mem_source.2 (hfe x hx))

/-- Over the base set of its trivialization, the fibre coordinate of a `C^n` fibre bundle is
`C^n`. This is the analogue of `TauCeti.ManifoldTotalSpace.contMDiffAt_trivializationAt_snd` for a
trivialization at any base point whose base set contains the projection of `x`. -/
theorem contMDiffAt_fiberCoord {b₀ : B} {x : ManifoldTotalSpace F E}
    (hx : ((homeomorph F E).symm x).proj ∈ (trivializationAt F E b₀).baseSet) :
    ContMDiffAt (IB.prod IF) IF n (fiberCoord F E b₀) x :=
  (contMDiffOn_trivialization_snd_comp (trivializationAt F E b₀)
    (s := {y | ((homeomorph F E).symm y).proj ∈ (trivializationAt F E b₀).baseSet})
    contMDiffOn_id fun _ hy ↦ hy).contMDiffAt (eventually_mem_baseSet_trivializationAt hx)

/-- The fibre coordinate of a family `y ↦ s y` in the fibres over `g y`, differentiable at `x`,
read in the preferred trivialization at `g x`, is differentiable at `x`. For a section, `g` is the
identity. -/
theorem mdifferentiableAt_trivializationAt_snd [ContMDiffFiberBundle 1 F E IB IF]
    {g : M → B} {s : ∀ y, E (g y)} {x : M}
    (hs : MDifferentiableAt IM (IB.prod IF) (fun y ↦ homeomorph F E ⟨g y, s y⟩) x) :
    MDifferentiableAt IM IF (fun y ↦ (trivializationAt F E (g x) ⟨g y, s y⟩).2) x := by
  have h := (contMDiffAt_fiberCoord (n := 1) (IB := IB) (IF := IF) (b₀ := g x)
    (x := homeomorph F E ⟨g x, s x⟩)
    (by simpa using mem_baseSet_trivializationAt F E (g x))).mdifferentiableAt one_ne_zero
  exact (h.comp x hs).congr_of_eventuallyEq (.of_forall fun y ↦ by simp)

/-- The inverse of a trivialization of the atlas of a `C^n` fibre bundle is `C^n` on its target,
as a map from the product manifold `B × F` to the total space. -/
theorem contMDiffOn_trivialization_symm (e : Trivialization F (π F E))
    [MemTrivializationAtlas e] :
    ContMDiffOn (IB.prod IF) (IB.prod IF) n
      (fun p ↦ homeomorph F E (e.toOpenPartialHomeomorph.symm p)) e.target := by
  intro p hp
  have hproj : (e.toOpenPartialHomeomorph.symm p).proj = p.1 := e.proj_symm_apply hp
  let e₀ := trivializationAt F E p.1
  have hp₀ : p ∈ (e.baseSet ∩ e₀.baseSet) ×ˢ univ :=
    ⟨⟨e.mem_target.1 hp, mem_baseSet_trivializationAt F E p.1⟩, mem_univ _⟩
  refine (ManifoldTotalSpace.contMDiffAt_iff.2 ⟨?_, ?_⟩).contMDiffWithinAt
  · -- On the target of `e`, the projection of the inverse of `e` is the first coordinate.
    refine contMDiffAt_fst.congr_of_eventuallyEq
      (eventually_of_mem (e.open_target.mem_nhds hp) fun q hq ↦ e.proj_symm_apply hq)
  · rw [hproj]
    -- By definition of `coordChange`, the fibre coordinate in `e₀` of the inverse of `e` is the
    -- coordinate change from `e` to `e₀`.
    exact (ContMDiffFiberBundle.contMDiffOn_coordChange e e₀).contMDiffAt
      (((e.open_baseSet.inter e₀.open_baseSet).prod isOpen_univ).mem_nhds hp₀)

/-- Over a subset `a` of the base set of a trivialization `e` of the atlas of a `C^n` fibre
bundle, the section `y ↦ e.symm y (f y)` with fibre coordinate `f` is `C^n` on `a` when `f` is. -/
theorem contMDiffOn_totalSpaceMk_trivialization_symm [∀ b, Nonempty (E b)]
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e] {f : B → F} {a : Set B}
    (hf : ContMDiffOn IB IF n f a) (ha : a ⊆ e.baseSet) :
    ContMDiffOn IB (IB.prod IF) n (fun y ↦ homeomorph F E ⟨y, e.symm y (f y)⟩) a :=
  ((contMDiffOn_trivialization_symm e).comp (contMDiffOn_id.prodMk hf) fun y hy ↦
    e.mem_target.2 (ha hy)).congr fun y hy ↦ by rw [Function.comp_apply, id, e.mk_symm (ha hy)]

/-- **A `C^n` local section passes through every point** of a `C^n` fibre bundle: the section of the
preferred trivialization at `b` with the constant fibre coordinate of `p`. -/
theorem exists_contMDiffOn_section_apply_eq (b : B) (p : E b) :
    ∃ (U : Set B) (s : ∀ y, E y), IsOpen U ∧ b ∈ U ∧
      ContMDiffOn IB (IB.prod IF) n (fun y ↦ homeomorph F E ⟨y, s y⟩) U ∧ s b = p := by
  let e := trivializationAt F E b
  have : Nonempty F := ⟨(e ⟨b, p⟩).2⟩
  have := fun y ↦ (FiberBundle.homeomorphAt F E y).toEquiv.nonempty
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt F E b
  refine ⟨e.baseSet, fun y ↦ e.symm y (e ⟨b, p⟩).2, e.open_baseSet, hb, ?_,
    e.symm_apply_apply_mk hb p⟩
  exact contMDiffOn_totalSpaceMk_trivialization_symm e contMDiffOn_const subset_rfl

variable (n F E IB IF) in
/-- The total space of a `C^n` fibre bundle over a `C^n` manifold, with a `C^n` manifold as fibre,
is a `C^n` manifold modelled on `IB.prod IF`. -/
instance isManifold [IsManifold IB n B] [IsManifold IF n F] :
    IsManifold (IB.prod IF) n (ManifoldTotalSpace F E) :=
  isManifold_of_hasGroupoid_contMDiffGroupoid (IB.prod IF) n (TotalSpace F E)

end ManifoldTotalSpace

end ManifoldFiber

/-! ### Normed space fibres with their self model -/

section NormedFiber

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiberBundle F E]

/-- A `C^n` vector bundle is a `C^n` fibre bundle, for its fibre with its self model. -/
instance ContMDiffFiberBundle.ofContMDiffVectorBundle [∀ b, AddCommMonoid (E b)]
    [∀ b, Module 𝕜 (E b)] [VectorBundle 𝕜 F E]
    [ContMDiffVectorBundle n F E IB] : ContMDiffFiberBundle n F E IB 𝓘(𝕜, F) where
  contMDiffOn_coordChange e e' _ _ := by
    have h := contMDiff_snd.comp_contMDiffOn
      (Bundle.Trivialization.contMDiffOn_symm_trans (n := n) IB e e')
    rw [e.target_eq, e'.target_eq, prod_inter_prod, univ_inter] at h
    -- By definition, `e.coordChange e'` is the fibre component of the transition map.
    exact h.congr fun _ _ ↦ rfl

namespace ManifoldTotalSpace

variable (n F E IB) in
/-- For a normed space fibre with its self model, the identification of the total space with its
copy is `C^n` from the charts `FiberBundle.chartedSpace` to the charts through the fibre. -/
theorem contMDiff_homeomorph :
    ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n (homeomorph F E) := fun _ ↦
  ManifoldTotalSpace.contMDiffAt_iff (f := fun y ↦ y).2
    ⟨Bundle.contMDiffAt_proj E, (Bundle.contMDiffAt_totalSpace_iff.1 contMDiffAt_id).2⟩

variable (n F E IB) in
/-- For a normed space fibre with its self model, the identification of the copy of the total
space with the total space is `C^n` from the charts through the fibre to the charts
`FiberBundle.chartedSpace`. -/
theorem contMDiff_homeomorph_symm :
    ContMDiff (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n (homeomorph F E).symm := fun x ↦
  Bundle.contMDiffAt_totalSpace_iff.2 ⟨contMDiff_proj n F E IB 𝓘(𝕜, F) x,
    contMDiffAt_trivializationAt_snd n IB 𝓘(𝕜, F) x⟩

end ManifoldTotalSpace

/-- The preferred trivialization with fixed fibre coordinate gives a local section smooth at
its centre in Mathlib's total-space charts. Unlike the `ManifoldTotalSpace` version, no smooth
coordinate-change assumption is needed. Nonempty fibres are needed to define the fibre-valued
inverse `Trivialization.symm`. -/
theorem contMDiffAt_totalSpaceMk_trivializationAt_symm [∀ b, Nonempty (E b)] (b₀ : B)
    (v : F) : ContMDiffAt IB (IB.prod 𝓘(𝕜, F)) n
      (fun b ↦ TotalSpace.mk' F b ((trivializationAt F E b₀).symm b v)) b₀ :=
  (Bundle.contMDiffAt_section_iff b₀).2 <| contMDiffAt_const.congr_of_eventuallyEq <| by
    filter_upwards [(trivializationAt F E b₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F E b₀)] with b hb
    rw [Trivialization.apply_mk_symm _ hb]

/-- For a bundle with normed model fibre, a map on the base is differentiable within `s` at
`z.proj` exactly when its pullback is differentiable within the preimage of `s` at `z`. -/
@[simp] theorem mdifferentiableWithinAt_comp_proj_iff {g : B → M} {s : Set B}
    {z : TotalSpace F E} :
    MDifferentiableWithinAt (IB.prod 𝓘(𝕜, F)) IM (g ∘ TotalSpace.proj)
        (TotalSpace.proj ⁻¹' s) z ↔ MDifferentiableWithinAt IB IM g s z.proj := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.comp _ (Bundle.mdifferentiableWithinAt_proj E) Subset.rfl⟩
  let e := trivializationAt F E z.proj
  have hz : z.proj ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have := nonempty_fiber_of_nonempty F E
  -- Fixing the fibre coordinate gives a local section through `z` differentiable at `z.proj`.
  have hs := (contMDiffAt_totalSpaceMk_trivializationAt_symm
    (IB := IB) (E := E) (n := 1) z.proj (e z).2).mdifferentiableAt one_ne_zero
  exact hg.comp_of_eq z.proj hs.mdifferentiableWithinAt Subset.rfl
    (congrArg (TotalSpace.mk' F z.proj) (e.symm_proj_apply z hz))

/-- For a bundle with normed model fibre, a map on the base is differentiable at `z.proj` if and
only if its pullback by the projection is differentiable at `z`. This holds even at boundary
points of the base and requires no smoothness of the bundle's coordinate changes. -/
@[simp] theorem mdifferentiableAt_comp_proj_iff {g : B → M} {z : TotalSpace F E} :
    MDifferentiableAt (IB.prod 𝓘(𝕜, F)) IM (g ∘ TotalSpace.proj) z ↔
      MDifferentiableAt IB IM g z.proj := by
  simpa only [preimage_univ, mdifferentiableWithinAt_univ] using
    mdifferentiableWithinAt_comp_proj_iff (IB := IB) (IM := IM) (g := g) (s := univ) (z := z)

/-- The chain rule for composition with the bundle projection holds without a differentiability
assumption. At points where `g` is not differentiable, both differentials vanish by convention. -/
theorem mfderiv_comp_proj (g : B → M) (z : TotalSpace F E) :
    mfderiv (IB.prod 𝓘(𝕜, F)) IM (g ∘ TotalSpace.proj) z =
      mfderiv IB IM g z.proj ∘L mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) z := by
  by_cases hg : MDifferentiableAt IB IM g z.proj
  · exact mfderiv_comp z hg (Bundle.mdifferentiableAt_proj E)
  rw [mfderiv_zero_of_not_mdifferentiableAt (mdifferentiableAt_comp_proj_iff.not.mpr hg),
    mfderiv_zero_of_not_mdifferentiableAt hg, ContinuousLinearMap.zero_comp]

end NormedFiber

end TauCeti

/-! ### Smooth product identification for trivial bundles -/

namespace TauCeti.ManifoldTotalSpace

section Trivial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF]
  {HF : Type*} [TopologicalSpace HF]

/-- The canonical `C^n` diffeomorphism identifying the charted total space of the trivial bundle
`Bundle.Trivial B F` with the product manifold `B × F`. -/
noncomputable def diffeomorphProd (n : ℕ∞ω) (B F : Type*) [TopologicalSpace B] [ChartedSpace HB B]
    [TopologicalSpace F] [ChartedSpace HF F]
    (IB : ModelWithCorners 𝕜 EB HB) (IF : ModelWithCorners 𝕜 EF HF) :
    ManifoldTotalSpace F (Bundle.Trivial B F) ≃ₘ^n⟮IB.prod IF, IB.prod IF⟯ B × F where
  toEquiv := (homeomorph F (Bundle.Trivial B F)).symm.toEquiv.trans
    (Bundle.Trivial.homeomorphProd B F).toEquiv
  contMDiff_toFun := by
    rw [← contMDiffOn_univ]
    have h := contMDiffOn_trivialization (n := n) (IB := IB) (IF := IF)
      (Bundle.Trivial.trivialization B F)
    simpa [Function.comp_def] using h
  contMDiff_invFun := by
    rw [← contMDiffOn_univ]
    have h := contMDiffOn_trivialization_symm (n := n) (IB := IB) (IF := IF)
      (Bundle.Trivial.trivialization B F)
    exact h.congr fun p _ ↦ rfl

@[simp]
theorem diffeomorphProd_apply (n : ℕ∞ω) {B F : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    [TopologicalSpace F] [ChartedSpace HF F]
    (IB : ModelWithCorners 𝕜 EB HB) (IF : ModelWithCorners 𝕜 EF HF)
    (x : ManifoldTotalSpace F (Bundle.Trivial B F)) :
    diffeomorphProd n B F IB IF x =
      (((homeomorph F (Bundle.Trivial B F)).symm x).proj,
        ((homeomorph F (Bundle.Trivial B F)).symm x).snd) :=
  (rfl)

/-- Evaluating `diffeomorphProd` at a point transported from `TotalSpace F (Bundle.Trivial B F)`
returns its base and fibre coordinates. -/
theorem diffeomorphProd_homeomorph (n : ℕ∞ω) {B F : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    [TopologicalSpace F] [ChartedSpace HF F]
    (IB : ModelWithCorners 𝕜 EB HB) (IF : ModelWithCorners 𝕜 EF HF)
    (p : TotalSpace F (Bundle.Trivial B F)) :
    diffeomorphProd n B F IB IF (homeomorph F (Bundle.Trivial B F) p) = (p.proj, p.snd) := by
  rw [diffeomorphProd_apply, Homeomorph.symm_apply_apply]

@[simp]
theorem diffeomorphProd_symm_apply (n : ℕ∞ω) {B F : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    [TopologicalSpace F] [ChartedSpace HF F]
    (IB : ModelWithCorners 𝕜 EB HB) (IF : ModelWithCorners 𝕜 EF HF) (p : B × F) :
    (diffeomorphProd n B F IB IF).symm p = homeomorph F (Bundle.Trivial B F) ⟨p.1, p.2⟩ :=
  (rfl)

section TrivialCoords

variable {B F : Type*} [TopologicalSpace B] [TopologicalSpace F]

variable (B F) in
/-- The canonical global section `b ↦ (b, 1)` of the trivial bundle `Bundle.Trivial B F`. -/
@[expose] def unitSection [One F] (b : B) : ManifoldTotalSpace F (Bundle.Trivial B F) :=
  homeomorph F (Bundle.Trivial B F) ⟨b, 1⟩

/-- Evaluating `unitSection` gives the point `(b, 1)` of the charted total space. -/
theorem unitSection_def [One F] (b : B) :
    unitSection B F b = homeomorph F (Bundle.Trivial B F) ⟨b, 1⟩ :=
  (rfl)

/-- The base projection of `unitSection B F b` is `b`. -/
@[simp]
theorem proj_unitSection [One F] (b : B) :
    proj F (Bundle.Trivial B F) (unitSection B F b) = b :=
  proj_homeomorph F b (1 : Bundle.Trivial B F b)

/-- The fibre component of `(homeomorph F (Bundle.Trivial B F)).symm (unitSection B F b)` is
`1`. -/
@[simp]
theorem homeomorph_symm_unitSection_snd [One F] (b : B) :
    ((homeomorph F (Bundle.Trivial B F)).symm (unitSection B F b)).snd = 1 := by
  rw [unitSection_def, Homeomorph.symm_apply_apply]

variable (B F) in
/-- The fibre coordinate `(b, f) ↦ f` of the trivial bundle `Bundle.Trivial B F`. -/
def trivialFiberCoord (x : ManifoldTotalSpace F (Bundle.Trivial B F)) : F :=
  ((homeomorph F (Bundle.Trivial B F)).symm x).snd

/-- On `(b, f)`, the fibre coordinate returns `f`. -/
@[simp]
theorem trivialFiberCoord_homeomorph (b : B) (f : F) :
    trivialFiberCoord B F (homeomorph F (Bundle.Trivial B F) ⟨b, f⟩) = f := by
  rw [trivialFiberCoord, Homeomorph.symm_apply_apply]

/-- In a trivial bundle the fibre coordinate in every preferred trivialization is the fibre
coordinate `(b, f) ↦ f`. -/
@[simp]
theorem fiberCoord_trivial (b : B) :
    fiberCoord F (Bundle.Trivial B F) b = trivialFiberCoord B F := by
  funext x
  obtain ⟨⟨y, f⟩, rfl⟩ := (homeomorph F (Bundle.Trivial B F)).surjective x
  rw [fiberCoord_homeomorph, trivialFiberCoord_homeomorph,
    Bundle.Trivial.eq_trivialization B F (trivializationAt F (Bundle.Trivial B F) b),
    Bundle.Trivial.trivialization_apply]

/-- Along the unit section, the fibre coordinate is constantly `1`. -/
@[simp]
theorem trivialFiberCoord_unitSection [One F] (b : B) :
    trivialFiberCoord B F (unitSection B F b) = 1 :=
  trivialFiberCoord_homeomorph b 1

/-- Reconstructing a point of `ManifoldTotalSpace F (Bundle.Trivial B F)` from its base projection
and fibre coordinate. -/
@[simp]
theorem homeomorph_proj_trivialFiberCoord (x : ManifoldTotalSpace F (Bundle.Trivial B F)) :
    homeomorph F (Bundle.Trivial B F)
        ⟨proj F (Bundle.Trivial B F) x, trivialFiberCoord B F x⟩ = x :=
  (homeomorph F (Bundle.Trivial B F)).apply_symm_apply x

/-- Under `diffeomorphProd`, `unitSection B F b` is `(b, 1)`. -/
theorem diffeomorphProd_unitSection {n : ℕ∞ω} [ChartedSpace HB B] [ChartedSpace HF F]
    {IB : ModelWithCorners 𝕜 EB HB} {IF : ModelWithCorners 𝕜 EF HF} [One F] (b : B) :
    diffeomorphProd n B F IB IF (unitSection B F b) = (b, 1) :=
  diffeomorphProd_homeomorph n IB IF ⟨b, 1⟩

/-- The unit section `b ↦ (b, 1)` is `C^n`. -/
theorem contMDiff_unitSection {n : ℕ∞ω} [ChartedSpace HB B] [ChartedSpace HF F]
    {IB : ModelWithCorners 𝕜 EB HB} {IF : ModelWithCorners 𝕜 EF HF} [One F] :
    ContMDiff IB (IB.prod IF) n (unitSection B F) :=
  ((diffeomorphProd n B F IB IF).symm.contMDiff.comp
    (contMDiff_id.prodMk (contMDiff_const (c := (1 : F))))).congr fun b ↦ by
      simp [unitSection_def]

/-- The fibre coordinate `(b, f) ↦ f` is `C^n`. -/
theorem contMDiff_trivialFiberCoord {n : ℕ∞ω} [ChartedSpace HB B] [ChartedSpace HF F]
    {IB : ModelWithCorners 𝕜 EB HB} {IF : ModelWithCorners 𝕜 EF HF} :
    ContMDiff (IB.prod IF) IF n (trivialFiberCoord B F) :=
  (contMDiff_snd.comp (diffeomorphProd n B F IB IF).contMDiff).congr
    fun x ↦ by simp [trivialFiberCoord]

end TrivialCoords

/-- The base point of `(diffeomorphProd n B F IB IF).symm p` is `p.1`. -/
theorem proj_diffeomorphProd_symm (n : ℕ∞ω) {B F : Type*} [TopologicalSpace B]
    [ChartedSpace HB B] [TopologicalSpace F] [ChartedSpace HF F]
    (IB : ModelWithCorners 𝕜 EB HB) (IF : ModelWithCorners 𝕜 EF HF) (p : B × F) :
    proj F (Bundle.Trivial B F) ((diffeomorphProd n B F IB IF).symm p) = p.1 :=
  proj_homeomorph (E := Bundle.Trivial B F) F p.1 p.2

end Trivial

end TauCeti.ManifoldTotalSpace
