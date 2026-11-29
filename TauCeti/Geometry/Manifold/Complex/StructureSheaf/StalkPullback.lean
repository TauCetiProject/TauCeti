/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Germ
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LocalRing
public import TauCeti.Geometry.Manifold.ContMDiff.Defs
public import TauCeti.Geometry.Manifold.ContMDiff.Germ.Map
public import TauCeti.Order.Filter.Germ

/-!
# Pullback of holomorphic stalks by local analytic maps

`stalkPullback` pulls back holomorphic germs along a map between complex charted spaces analytic
near the chosen point, with `ℂ`-algebra homomorphism upgrade `stalkPullbackAlgHom`,
base-point-explicit form `stalkPullbackAt` (whose domain stalk at `y` is decoupled from `f x` via
an explicit equality `f x = y`, enabling congruence `stalkPullbackAt_congr` across locally equal
maps), and germ-level pullback `stalkPullbackGerm` along `AnalyticMapGerm`. Unlike `stalkPrecomp`
(the pullback on stalks induced by the sheaf morphism `homOfContMDiff`), this requires no globally
holomorphic extension of the map. Equality, evaluation, `ℂ`-linearity, and composition are
characterized through the injective comparison with function germs. The two pullbacks agree when
both apply.
Pullback along a map with a local analytic inverse, such as a chart, is an equivalence
(`stalkPullbackEquiv`), with evaluation and function-germ laws in both directions.
It is in particular bijective (`stalkPullback_bijective`), as is pullback along a continuous
linear equivalence (`ContinuousLinearEquiv.holomorphicStalkPullback_bijective`). For a boundaryless
model, `OpenPartialHomeomorph.holomorphicStalkEquivModelSpace` identifies a charted-space stalk
with a stalk on a continuously linearly equivalent model space using any analytic chart, and
`OpenPartialHomeomorph.holomorphicStalkEquivFin` specializes this to `Fin d → ℂ` for a `C¹` chart;
`stalkEquivModelSpace` specializes this ring equivalence to the preferred chart, which identifies
the stalk at `x` of a finite-dimensional manifold with a stalk of a model space in `Type`
(`exists_ringEquiv_stalk_modelSpace`). Together with isolated-point evaluation in dimension zero,
this gives an induction principle on the complex dimension (`stalk_induction`) for
isomorphism-invariant ring properties of holomorphic stalks on finite-dimensional boundaryless
complex manifolds.
On the complex line, `eventually_contMDiffAt_of_analyticAt` supplies the local hypothesis
from `AnalyticAt`.
-/

public noncomputable section

open Filter Topology
open scoped Manifold ContDiff

namespace TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]
  {f : X → Y} {a : X} (hf : ∀ᶠ y in 𝓝 a, ContMDiffAt I J ω f y)

private theorem exists_stalkPullback
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk (f a)) :
    ∃ t, toFilterGerm I X a (𝓝 a) le_rfl t =
      (toFilterGerm J Y (f a) (𝓝 (f a)) le_rfl s).compTendsto f
        hf.self_of_nhds.continuousAt.tendsto := by
  obtain ⟨u, hu, hus⟩ := exists_toFilterGerm_eq (f a) s
  obtain ⟨t, ht⟩ := exists_toFilterGerm_eq_of_eventually_contMDiffAt
    (eventually_contMDiffAt_comp hu hf rfl)
  exact ⟨t, by rw [ht, hus, Germ.coe_compTendsto]⟩

/-- Pullback of holomorphic germs by a map analytic near the base point. -/
def stalkPullback :
    (holomorphicStructureSheaf J Y).presheaf.stalk (f a) →+*
      (holomorphicStructureSheaf I X).presheaf.stalk a where
  toFun s := (exists_stalkPullback hf s).choose
  map_one' := by
    apply toFilterGerm_nhds_injective a
    rw [(exists_stalkPullback hf 1).choose_spec, map_one, map_one]
    simpa only [Germ.compTendstoRingHom_apply] using
      (Germ.compTendstoRingHom (R := ℂ) f hf.self_of_nhds.continuousAt.tendsto).map_one
  map_mul' s t := by
    apply toFilterGerm_nhds_injective a
    rw [(exists_stalkPullback hf (s * t)).choose_spec, map_mul, map_mul,
      (exists_stalkPullback hf s).choose_spec, (exists_stalkPullback hf t).choose_spec]
    simpa only [Germ.compTendstoRingHom_apply] using
      (Germ.compTendstoRingHom f hf.self_of_nhds.continuousAt.tendsto).map_mul
        (toFilterGerm J Y (f a) (𝓝 (f a)) le_rfl s)
        (toFilterGerm J Y (f a) (𝓝 (f a)) le_rfl t)
  map_zero' := by
    apply toFilterGerm_nhds_injective a
    rw [(exists_stalkPullback hf 0).choose_spec, map_zero, map_zero]
    simpa only [Germ.compTendstoRingHom_apply] using
      (Germ.compTendstoRingHom (R := ℂ) f hf.self_of_nhds.continuousAt.tendsto).map_zero
  map_add' s t := by
    apply toFilterGerm_nhds_injective a
    rw [(exists_stalkPullback hf (s + t)).choose_spec, map_add, map_add,
      (exists_stalkPullback hf s).choose_spec, (exists_stalkPullback hf t).choose_spec]
    simpa only [Germ.compTendstoRingHom_apply] using
      (Germ.compTendstoRingHom f hf.self_of_nhds.continuousAt.tendsto).map_add
        (toFilterGerm J Y (f a) (𝓝 (f a)) le_rfl s)
        (toFilterGerm J Y (f a) (𝓝 (f a)) le_rfl t)

/-- The function germ of a pulled-back holomorphic germ is its composition with the map. -/
@[simp]
theorem toFilterGerm_stalkPullback
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk (f a)) :
    toFilterGerm I X a (𝓝 a) le_rfl (stalkPullback hf s) =
      (toFilterGerm J Y (f a) (𝓝 (f a)) le_rfl s).compTendsto f
        hf.self_of_nhds.continuousAt.tendsto :=
  (exists_stalkPullback hf s).choose_spec

/-- Pullback is surjective if the map admits a holomorphic local left inverse near the
base point. -/
theorem stalkPullback_surjective_of_eventually_leftInverse {g : Y → X}
    (hg : ∀ᶠ y in 𝓝 (f a), ContMDiffAt J I ω g y)
    (hgf : (g ∘ f) =ᶠ[𝓝 a] id) : Function.Surjective (stalkPullback hf) := by
  intro s
  obtain ⟨u, hu, hus⟩ := exists_toFilterGerm_eq a s
  obtain ⟨t, ht⟩ := exists_toFilterGerm_eq_of_eventually_contMDiffAt
    (eventually_contMDiffAt_comp hu hg hgf.self_of_nhds)
  refine ⟨t, toFilterGerm_nhds_injective a ?_⟩
  rw [toFilterGerm_stalkPullback, ht, Germ.coe_compTendsto, hus, Germ.coe_eq]
  filter_upwards [hgf] with z hz
  exact congrArg u hz

/-- Pullback preserves the value of a holomorphic germ. -/
@[simp]
theorem eval_stalkPullback
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk (f a)) :
    eval I X a (stalkPullback hf s) = eval J Y (f a) s := by
  obtain ⟨u, _, hus⟩ := exists_toFilterGerm_eq (f a) s
  have h := toFilterGerm_stalkPullback hf s
  rw [hus, Germ.coe_compTendsto] at h
  exact (eval_eq_of_toFilterGerm_eq h).trans (eval_eq_of_toFilterGerm_eq (hus _ le_rfl)).symm

/-- Local analytic pullback is a local ring homomorphism. -/
instance isLocalHom_stalkPullback : IsLocalHom (stalkPullback hf) where
  map_nonunit s hs := (isUnit_stalk_iff J Y s).mpr (by
    simpa only [eval_stalkPullback] using ((isUnit_stalk_iff I X _).mp hs))

/-- Local analytic pullback on stalks fixes `ℂ`-scalars. -/
@[simp]
theorem stalkPullback_algebraMap (c : ℂ) :
    stalkPullback hf (algebraMap ℂ _ c) = algebraMap ℂ _ c :=
  toFilterGerm_nhds_injective a <| by
    rw [toFilterGerm_stalkPullback, toFilterGerm_algebraMap, toFilterGerm_algebraMap,
      Germ.algebraMap_self_eq, Germ.algebraMap_self_eq, Germ.const_compTendsto]

/-- Local analytic pullback on stalks, bundled as a `ℂ`-algebra homomorphism. -/
def stalkPullbackAlgHom :
    (holomorphicStructureSheaf J Y).presheaf.stalk (f a) →ₐ[ℂ]
      (holomorphicStructureSheaf I X).presheaf.stalk a where
  __ := stalkPullback hf
  commutes' := stalkPullback_algebraMap hf

/-- Coercing `stalkPullbackAlgHom` to a ring homomorphism recovers `stalkPullback`. -/
@[simp]
theorem toRingHom_stalkPullbackAlgHom :
    (stalkPullbackAlgHom hf :
      (holomorphicStructureSheaf J Y).presheaf.stalk (f a) →+*
        (holomorphicStructureSheaf I X).presheaf.stalk a) = stalkPullback hf := (rfl)

-- Pre-order so applied `stalkPullbackAlgHom` reduces to `stalkPullback` before composition splits.
/-- `stalkPullbackAlgHom` acts on germs by `stalkPullback`. -/
@[simp↓]
theorem stalkPullbackAlgHom_apply
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk (f a)) :
    stalkPullbackAlgHom hf s = stalkPullback hf s := (rfl)

/-- On globally analytic maps, local pullback is the structure-sheaf stalk map. -/
theorem stalkPullback_eq_stalkPrecomp (f : X → Y) (hf : ContMDiff I J ω f) (a : X) :
    stalkPullback (Eventually.of_forall fun _ ↦ hf.contMDiffAt) =
      stalkPrecomp I X f hf a := by
  ext s
  apply toFilterGerm_nhds_injective a
  rw [toFilterGerm_stalkPullback, toFilterGerm_stalkPrecomp]

/-- Pullback by the identity fixes every germ. -/
@[simp]
theorem stalkPullback_id (a : X) :
    stalkPullback (I := I) (Eventually.of_forall fun _ ↦ contMDiffAt_id (I := I))
      (a := a) = RingHom.id _ := by
  rw [stalkPullback_eq_stalkPrecomp id contMDiff_id a, stalkPrecomp_id]

/-- Pullback along `fun y ↦ y` is the identity `ℂ`-algebra homomorphism on the stalk. -/
@[simp]
theorem stalkPullbackAlgHom_id (x : X) :
    stalkPullbackAlgHom (Eventually.of_forall fun _ ↦ contMDiffAt_id (I := I) :
        ∀ᶠ w in 𝓝 x, ContMDiffAt I I ω (fun y : X ↦ y) w) =
      AlgHom.id ℂ ((holomorphicStructureSheaf I X).presheaf.stalk x) :=
  AlgHom.ext fun s ↦ by simp [stalkPullbackAlgHom_apply]

/-! ### Base-point-explicit local analytic pullback -/

/-- Pullback of holomorphic germs from `y` to `x` along a map `f` analytic near `x` with explicit
image hypothesis `f x = y`. Keeping `y` independent of `f x` in the domain type allows two locally
equal maps `f₁ =ᶠ[𝓝 x] f₂` to induce literally equal `ℂ`-algebra homomorphisms
(`stalkPullbackAt_congr`). -/
def stalkPullbackAt {y : Y} (hfx : f a = y) :
    (holomorphicStructureSheaf J Y).presheaf.stalk y →ₐ[ℂ]
      (holomorphicStructureSheaf I X).presheaf.stalk a :=
  hfx ▸ stalkPullbackAlgHom hf

/-- The function germ of `stalkPullbackAt hf hfx s` is composition of the function germ of `s`
with `f`. -/
@[simp]
theorem toFilterGerm_stalkPullbackAt {y : Y} (hfx : f a = y)
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk y) :
    toFilterGerm I X a (𝓝 a) le_rfl (stalkPullbackAt hf hfx s) =
      (toFilterGerm J Y y (𝓝 y) le_rfl s).compTendsto f
        (hfx ▸ hf.self_of_nhds.continuousAt.tendsto) := by
  subst hfx; exact toFilterGerm_stalkPullback hf s

/-- At `y = f x`, `stalkPullbackAt` agrees with `stalkPullbackAlgHom`. -/
@[simp]
theorem stalkPullbackAt_rfl : stalkPullbackAt hf rfl = stalkPullbackAlgHom hf := (rfl)

/-- Locally equal analytic maps induce the same `ℂ`-algebra homomorphism on stalks. -/
theorem stalkPullbackAt_congr {f₁ f₂ : X → Y} {x : X} {y : Y}
    (hf₁ : ∀ᶠ w in 𝓝 x, ContMDiffAt I J ω f₁ w) (hfx₁ : f₁ x = y)
    (hf₂ : ∀ᶠ w in 𝓝 x, ContMDiffAt I J ω f₂ w) (hfx₂ : f₂ x = y) (h : f₁ =ᶠ[𝓝 x] f₂) :
    stalkPullbackAt hf₁ hfx₁ = stalkPullbackAt hf₂ hfx₂ :=
  AlgHom.ext fun s ↦ toFilterGerm_nhds_injective x <| by
    obtain ⟨u, -, hus⟩ := exists_toFilterGerm_eq y s
    rw [toFilterGerm_stalkPullbackAt, toFilterGerm_stalkPullbackAt, hus,
      Germ.coe_compTendsto, Germ.coe_compTendsto, Germ.coe_eq]
    exact h.mono fun w hw ↦ congrArg u hw

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace H'' Z]

/-- Pullback by a composite is the composite of the pullbacks, in reverse order. -/
theorem stalkPullback_comp {g : Y → Z} (hg : ∀ᶠ y in 𝓝 (f a), ContMDiffAt J K ω g y)
    (s : (holomorphicStructureSheaf K Z).presheaf.stalk (g (f a))) :
    stalkPullback (eventually_contMDiffAt_comp hg hf rfl) s =
      stalkPullback hf (stalkPullback hg s) := by
  apply toFilterGerm_nhds_injective a
  simp only [toFilterGerm_stalkPullback]
  exact Germ.inductionOn
    (toFilterGerm K Z (g (f a)) (𝓝 (g (f a))) le_rfl s) fun _ ↦ rfl

/-- Pullback along a composite bundled analytic map `g.comp f` is the composite of the pullbacks
in reverse order, independently of the local analyticity proof term. -/
@[simp↓]
theorem stalkPullback_contMDiffMap_comp (g : C^ω⟮J, Y; K, Z⟯) (f : C^ω⟮I, X; J, Y⟯)
    (a : X) (hgf : ∀ᶠ w in 𝓝 a, ContMDiffAt I K ω (g.comp f) w)
    (s : (holomorphicStructureSheaf K Z).presheaf.stalk ((g.comp f) a)) :
    stalkPullback hgf s =
      stalkPullback (Eventually.of_forall fun _ ↦ f.contMDiff.contMDiffAt)
        (stalkPullback (Eventually.of_forall fun _ ↦ g.contMDiff.contMDiffAt) s) :=
  stalkPullback_comp (f := f) (g := g)
    (Eventually.of_forall fun _ ↦ f.contMDiff.contMDiffAt)
    (Eventually.of_forall fun _ ↦ g.contMDiff.contMDiffAt) s

/-- Pullback along a composite of locally analytic maps is the reverse composite of their
`ℂ`-algebra stalk pullbacks. -/
theorem stalkPullbackAlgHom_comp {g : Y → Z} {f : X → Y} {x : X}
    (hg : ∀ᶠ v in 𝓝 (f x), ContMDiffAt J K ω g v) (hf : ∀ᶠ w in 𝓝 x, ContMDiffAt I J ω f w) :
    stalkPullbackAlgHom (eventually_contMDiffAt_comp hg hf rfl) =
      (stalkPullbackAlgHom hf).comp (stalkPullbackAlgHom hg) :=
  AlgHom.ext (stalkPullback_comp hf hg)

/-- Pullback along a composite bundled analytic map `g.comp f` is the reverse composite of the
`ℂ`-algebra stalk pullbacks, independently of the local analyticity proof term. -/
@[simp]
theorem stalkPullbackAlgHom_contMDiffMap_comp (g : C^ω⟮J, Y; K, Z⟯) (f : C^ω⟮I, X; J, Y⟯)
    (x : X) (hgf : ∀ᶠ w in 𝓝 x, ContMDiffAt I K ω (g.comp f) w) :
    stalkPullbackAlgHom hgf =
      (stalkPullbackAlgHom (Eventually.of_forall fun _ ↦ f.contMDiff.contMDiffAt)).comp
        (stalkPullbackAlgHom (Eventually.of_forall fun _ ↦ g.contMDiff.contMDiffAt)) :=
  stalkPullbackAlgHom_comp (f := f) (g := g)
    (Eventually.of_forall fun _ ↦ g.contMDiff.contMDiffAt)
    (Eventually.of_forall fun _ ↦ f.contMDiff.contMDiffAt)

/-- Pullback along a composite of locally analytic maps with explicit base points is the reverse
composite of their `ℂ`-algebra stalk pullbacks. -/
theorem stalkPullbackAt_comp {g : Y → Z} {f : X → Y} {x : X} {y : Y} {z : Z}
    (hg : ∀ᶠ v in 𝓝 y, ContMDiffAt J K ω g v) (hgy : g y = z)
    (hf : ∀ᶠ w in 𝓝 x, ContMDiffAt I J ω f w) (hfx : f x = y) :
    stalkPullbackAt (eventually_contMDiffAt_comp hg hf hfx) ((congrArg g hfx).trans hgy) =
      (stalkPullbackAt hf hfx).comp (stalkPullbackAt hg hgy) := by
  subst hfx hgy; exact stalkPullbackAlgHom_comp hg hf

/-- Pullback along a composite bundled analytic map `g.comp f` with explicit target base point
is the reverse composite of the `ℂ`-algebra stalk pullbacks, independently of the proof terms. -/
@[simp]
theorem stalkPullbackAt_contMDiffMap_comp (g : C^ω⟮J, Y; K, Z⟯) (f : C^ω⟮I, X; J, Y⟯)
    {x : X} {z : Z} (hgf : ∀ᶠ w in 𝓝 x, ContMDiffAt I K ω (g.comp f) w)
    (hgfx : (g.comp f) x = z) :
    stalkPullbackAt hgf hgfx =
      (stalkPullbackAlgHom (Eventually.of_forall fun _ ↦ f.contMDiff.contMDiffAt)).comp
        (stalkPullbackAt (Eventually.of_forall fun _ ↦ g.contMDiff.contMDiffAt) hgfx) := by
  rw [← stalkPullbackAt_rfl]
  exact stalkPullbackAt_comp (J := J)
    (Eventually.of_forall fun _ ↦ g.contMDiff.contMDiffAt) hgfx
    (Eventually.of_forall fun _ ↦ f.contMDiff.contMDiffAt) rfl

/-! ### Pullback along analytic map germs -/

/-- Pullback of holomorphic stalks along an analytic map germ `F : AnalyticMapGerm I J x y`. -/
def stalkPullbackGerm {x : X} {y : Y} (F : AnalyticMapGerm I J x y) :
    (holomorphicStructureSheaf J Y).presheaf.stalk y →ₐ[ℂ]
      (holomorphicStructureSheaf I X).presheaf.stalk x :=
  stalkPullbackAt F.property.choose_spec.2.2 F.property.choose_spec.2.1

/-- Pullback along `AnalyticMapGerm.mk f hf hfx` agrees with `stalkPullbackAt hf hfx`. -/
@[simp]
theorem stalkPullbackGerm_mk {x : X} {y : Y} (f : X → Y)
    (hf : ∀ᶠ w in 𝓝 x, ContMDiffAt I J ω f w) (hfx : f x = y) :
    stalkPullbackGerm (AnalyticMapGerm.mk f hf hfx) = stalkPullbackAt hf hfx := by
  let F := AnalyticMapGerm.mk f hf hfx
  exact stalkPullbackAt_congr F.property.choose_spec.2.2 F.property.choose_spec.2.1 hf hfx
    (Germ.coe_eq.1 (F.property.choose_spec.1.trans (AnalyticMapGerm.val_mk f hf hfx)))

/-- The function germ of `stalkPullbackGerm F s` is composition of the function germ of `s` with
`F.val` via `Germ.compTendsto'`. -/
@[simp]
theorem toFilterGerm_stalkPullbackGerm {x : X} {y : Y} (F : AnalyticMapGerm I J x y)
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk y) :
    toFilterGerm I X x (𝓝 x) le_rfl (stalkPullbackGerm F s) =
      (toFilterGerm J Y y (𝓝 y) le_rfl s).compTendsto' F.val F.tendsto := by
  obtain ⟨f, hf, hfx, rfl⟩ := F.exists_mk
  rw [stalkPullbackGerm_mk, toFilterGerm_stalkPullbackAt, ← Germ.compTendsto'_coe]
  exact Germ.compTendsto'_congr _ (AnalyticMapGerm.val_mk f hf hfx).symm _ _

/-- Comparison with function germs intertwines `stalkPullbackGerm F` with
`Germ.compTendsto'AlgHom` along `F.val`. -/
@[simp]
theorem toFilterGermAlgHom_comp_stalkPullbackGerm {x : X} {y : Y}
    (F : AnalyticMapGerm I J x y) :
    (toFilterGermAlgHom I X x (𝓝 x) le_rfl).comp (stalkPullbackGerm F) =
      (Germ.compTendsto'AlgHom F.val F.tendsto).comp
        (toFilterGermAlgHom J Y y (𝓝 y) le_rfl) :=
  AlgHom.ext fun s ↦ by
    simpa only [AlgHom.comp_apply, toFilterGermAlgHom_apply, Germ.compTendsto'AlgHom_apply] using
      toFilterGerm_stalkPullbackGerm F s

/-- Pullback along `AnalyticMapGerm.id` is the identity `ℂ`-algebra homomorphism. -/
@[simp]
theorem stalkPullbackGerm_id (x : X) :
    stalkPullbackGerm (AnalyticMapGerm.id I x) =
      AlgHom.id ℂ ((holomorphicStructureSheaf I X).presheaf.stalk x) := by
  rw [AnalyticMapGerm.id_def, stalkPullbackGerm_mk, stalkPullbackAt_rfl, stalkPullbackAlgHom_id]

-- Pre-order so pullback composition splits before `AnalyticMapGerm.comp_mk` merges `mk` germs.
/-- Stalk pullback is contravariantly functorial under composition of analytic map germs. -/
@[simp↓]
theorem stalkPullbackGerm_comp {x : X} {y : Y} {z : Z}
    (G : AnalyticMapGerm J K y z) (F : AnalyticMapGerm I J x y) :
    stalkPullbackGerm (G.comp F) = (stalkPullbackGerm F).comp (stalkPullbackGerm G) := by
  obtain ⟨g, hg, hgy, rfl⟩ := G.exists_mk; obtain ⟨f, hf, hfx, rfl⟩ := F.exists_mk
  rw [AnalyticMapGerm.comp_mk (J := J), stalkPullbackGerm_mk, stalkPullbackGerm_mk,
    stalkPullbackGerm_mk, stalkPullbackAt_comp (J := J)]

/-- Pullback along a map with a local analytic inverse near the base point, such as a chart or a
biholomorphism, is bijective. -/
theorem stalkPullback_bijective {g : Y → X} (hg : ∀ᶠ y in 𝓝 (f a), ContMDiffAt J I ω g y)
    (hgf : ∀ᶠ x in 𝓝 a, g (f x) = x) (hfg : ∀ᶠ y in 𝓝 (f a), f (g y) = y) :
    Function.Bijective (stalkPullback hf) := by
  have hg_tendsto : Tendsto g (𝓝 (f a)) (𝓝 a) := by
    simpa only [hgf.self_of_nhds] using hg.self_of_nhds.continuousAt.tendsto
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs ↦ ?_,
    stalkPullback_surjective_of_eventually_leftInverse hf hg hgf⟩
  -- A germ whose composition with `f` vanishes near `a` vanishes near `f a = f (g (f a))`.
  obtain ⟨u, -, hu⟩ := exists_toFilterGerm_eq (f a) s
  have h0 := (eq_zero_iff_of_toFilterGerm_eq (f := u ∘ f) (by
    rw [toFilterGerm_stalkPullback, hu, Germ.coe_compTendsto])).1 hs
  refine (eq_zero_iff_of_toFilterGerm_eq (hu _ le_rfl)).2 ?_
  filter_upwards [hfg, hg_tendsto.eventually h0] with y hy hy0
  simpa [hy] using hy0

section LocalInverse

variable {g : Y → X} (hg : ∀ᶠ y in 𝓝 (f a), ContMDiffAt J I ω g y)
  (hgf : ∀ᶠ x in 𝓝 a, g (f x) = x) (hfg : ∀ᶠ y in 𝓝 (f a), f (g y) = y)

/-- Pullback along a locally invertible analytic map is an equivalence of holomorphic stalks.
Only analyticity near the base points and the local inverse laws are required. -/
def stalkPullbackEquiv :
    (holomorphicStructureSheaf J Y).presheaf.stalk (f a) ≃+*
      (holomorphicStructureSheaf I X).presheaf.stalk a :=
  RingEquiv.ofBijective _ (stalkPullback_bijective hf hg hgf hfg)

/-- The local analytic equivalence acts by pullback. -/
theorem stalkPullbackEquiv_apply
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk (f a)) :
    stalkPullbackEquiv hf hg hgf hfg s = stalkPullback hf s := (rfl)

/-- Local analytic equivalence preserves evaluation. -/
@[simp]
theorem eval_stalkPullbackEquiv
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk (f a)) :
    eval I X a (stalkPullbackEquiv hf hg hgf hfg s) = eval J Y (f a) s := by
  rw [stalkPullbackEquiv_apply, eval_stalkPullback]

/-- Inverse local analytic equivalence preserves evaluation. -/
@[simp]
theorem eval_stalkPullbackEquiv_symm
    (s : (holomorphicStructureSheaf I X).presheaf.stalk a) :
    eval J Y (f a) ((stalkPullbackEquiv hf hg hgf hfg).symm s) = eval I X a s := by
  rw [← eval_stalkPullbackEquiv hf hg hgf hfg, RingEquiv.apply_symm_apply]

/-- On function germs, local analytic equivalence is composition with the map. -/
@[simp]
theorem toFilterGerm_stalkPullbackEquiv
    (s : (holomorphicStructureSheaf J Y).presheaf.stalk (f a)) :
    toFilterGerm I X a (𝓝 a) le_rfl (stalkPullbackEquiv hf hg hgf hfg s) =
      (toFilterGerm J Y (f a) (𝓝 (f a)) le_rfl s).compTendsto f
        hf.self_of_nhds.continuousAt.tendsto := by
  rw [stalkPullbackEquiv_apply, toFilterGerm_stalkPullback]

/-- On function germs, inverse local analytic equivalence is composition with the local
inverse. -/
@[simp]
theorem toFilterGerm_stalkPullbackEquiv_symm
    (s : (holomorphicStructureSheaf I X).presheaf.stalk a) :
    toFilterGerm J Y (f a) (𝓝 (f a)) le_rfl ((stalkPullbackEquiv hf hg hgf hfg).symm s) =
      (toFilterGerm I X a (𝓝 a) le_rfl s).compTendsto g
        (by simpa only [hgf.self_of_nhds] using hg.self_of_nhds.continuousAt.tendsto) := by
  have h := toFilterGerm_stalkPullbackEquiv hf hg hgf hfg
    ((stalkPullbackEquiv hf hg hgf hfg).symm s)
  rw [RingEquiv.apply_symm_apply] at h
  rw [h]
  generalize toFilterGerm J Y _ _ _ ((stalkPullbackEquiv hf hg hgf hfg).symm s) = t
  refine Germ.inductionOn t fun u ↦ ?_
  rw [Germ.coe_compTendsto, Germ.coe_compTendsto, Germ.coe_eq]
  exact hfg.mono fun y hy ↦ congrArg u hy.symm

end LocalInverse

end TauCeti.holomorphicStructureSheaf

namespace OpenPartialHomeomorph

open TauCeti TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

omit [I.Boundaryless] in
/-- For a chart `c ∈ maximalAtlas I ω X` at `x` and a continuous linear equivalence
`e : E ≃L[ℂ] V`, the composition `e ∘ c.extend I` is `C^ω` on a neighbourhood of `x`. -/
theorem eventually_contMDiffAt_comp_extend (c : OpenPartialHomeomorph X H)
    (hc : c ∈ IsManifold.maximalAtlas I ω X) {x : X} (hx : x ∈ c.source) (e : E ≃L[ℂ] V) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℂ, V) ω (e ∘ c.extend I) y :=
  (c.open_source.eventually_mem hx).mono fun y hy ↦
    e.contDiff.contMDiff.contMDiffAt.comp y (c.contMDiffAt_extend hc hy)

omit [ChartedSpace H X] in
private theorem eventually_symm_mem_extend_target (c : OpenPartialHomeomorph X H)
    {x : X} (hx : x ∈ c.source) (e : E ≃L[ℂ] V) :
    ∀ᶠ z in 𝓝 (e (c.extend I x)), e.symm z ∈ (c.extend I).target := by
  have h := e.symm.continuous.tendsto (e (c.extend I x))
  rw [e.symm_apply_apply] at h
  exact h.eventually (c.isOpen_extend_target.mem_nhds
    ((c.extend I).map_source (by simpa only [c.extend_source] using hx)))

/-- For a boundaryless model, a chart `c ∈ maximalAtlas I ω X` at `x`, and a continuous linear
equivalence `e : E ≃L[ℂ] V`, the inverse map `(c.extend I).symm ∘ e.symm` is `C^ω` on a
neighbourhood of `e (c.extend I x)`. -/
theorem eventually_contMDiffAt_extend_symm_comp_symm (c : OpenPartialHomeomorph X H)
    (hc : c ∈ IsManifold.maximalAtlas I ω X) {x : X} (hx : x ∈ c.source) (e : E ≃L[ℂ] V) :
    ∀ᶠ z in 𝓝 (e (c.extend I x)), ContMDiffAt 𝓘(ℂ, V) I ω ((c.extend I).symm ∘ e.symm) z := by
  filter_upwards [c.eventually_symm_mem_extend_target hx e] with z hz
  exact ((contMDiffOn_extend_symm hc).contMDiffAt (by
    rw [← c.extend_target']
    exact c.isOpen_extend_target.mem_nhds hz)).comp z
      e.symm.contDiff.contMDiff.contMDiffAt

omit [ChartedSpace H X] in
/-- Near `e (c.extend I x)`, `(c.extend I).symm ∘ e.symm` is a right inverse to `e ∘ c.extend I`. -/
theorem eventually_comp_extend_symm_comp_symm (c : OpenPartialHomeomorph X H)
    {x : X} (hx : x ∈ c.source) (e : E ≃L[ℂ] V) :
    ∀ᶠ z in 𝓝 (e (c.extend I x)), (e ∘ c.extend I) (((c.extend I).symm ∘ e.symm) z) = z := by
  filter_upwards [c.eventually_symm_mem_extend_target hx e] with z hz
  simp only [Function.comp_apply, (c.extend I).right_inv hz, e.apply_symm_apply]

/-- For a boundaryless model, an analytic chart identifies a holomorphic stalk with a stalk on a
continuously linearly equivalent model space `V : Type`. No global manifold instance is required. -/
def holomorphicStalkEquivModelSpace (c : OpenPartialHomeomorph X H)
    (hc : c ∈ IsManifold.maximalAtlas I ω X) (x : X) (hx : x ∈ c.source)
    (e : E ≃L[ℂ] V) :
    (holomorphicStructureSheaf I X).presheaf.stalk x ≃+*
      (holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk (e (c.extend I x)) :=
  (stalkPullbackEquiv (c.eventually_contMDiffAt_comp_extend hc hx e)
    (g := (c.extend I).symm ∘ e.symm)
    (c.eventually_contMDiffAt_extend_symm_comp_symm hc hx e)
    (by
      filter_upwards [c.open_source.eventually_mem hx] with y hy
      simp only [Function.comp_apply, e.symm_apply_apply, c.extend_left_inv hy])
    (c.eventually_comp_extend_symm_comp_symm hx e)).symm

variable (c : OpenPartialHomeomorph X H) (hc : c ∈ IsManifold.maximalAtlas I ω X)
  (x : X) (hx : x ∈ c.source) (e : E ≃L[ℂ] V)

/-- Inverse chart comparison is pullback along the extended chart followed by `e`. -/
theorem holomorphicStalkEquivModelSpace_symm_apply
    (s : (holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk (e (c.extend I x))) :
    (c.holomorphicStalkEquivModelSpace hc x hx e).symm s =
      stalkPullback (J := 𝓘(ℂ, V)) (f := e ∘ c.extend I) (a := x)
        (c.eventually_contMDiffAt_comp_extend hc hx e) s := by
  -- Rewriting the constructor's extracted proofs requires unfolding neighborhood membership.
  erw [holomorphicStalkEquivModelSpace, RingEquiv.symm_symm, stalkPullbackEquiv_apply]

-- Unlike RingEquiv's post-order simp rules, these pre-order rules cancel before simp expands
-- the extended chart in the stalk's base point; without them, plain simp fails to cancel.
/-- Inverse chart comparison cancels chart comparison. -/
@[simp↓]
theorem holomorphicStalkEquivModelSpace_symm_apply_apply
    (s : (holomorphicStructureSheaf I X).presheaf.stalk x) :
    (c.holomorphicStalkEquivModelSpace hc x hx e).symm
      (c.holomorphicStalkEquivModelSpace hc x hx e s) = s :=
  (c.holomorphicStalkEquivModelSpace hc x hx e).symm_apply_apply s

/-- Chart comparison cancels inverse chart comparison. -/
@[simp↓]
theorem holomorphicStalkEquivModelSpace_apply_symm_apply
    (s : (holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk (e (c.extend I x))) :
    c.holomorphicStalkEquivModelSpace hc x hx e
      ((c.holomorphicStalkEquivModelSpace hc x hx e).symm s) = s :=
  (c.holomorphicStalkEquivModelSpace hc x hx e).apply_symm_apply s

-- Normalize chart comparison before simp expands the extended chart in the stalk's base point.
/-- Inverse chart comparison preserves evaluation. -/
@[simp↓]
theorem eval_holomorphicStalkEquivModelSpace_symm
    (s : (holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk (e (c.extend I x))) :
    eval I X x ((c.holomorphicStalkEquivModelSpace hc x hx e).symm s) =
      eval 𝓘(ℂ, V) V (e (c.extend I x)) s := by
  simp only [c.holomorphicStalkEquivModelSpace_symm_apply, eval_stalkPullback,
    Function.comp_apply]

/-- Chart comparison preserves evaluation. -/
@[simp↓]
theorem eval_holomorphicStalkEquivModelSpace
    (s : (holomorphicStructureSheaf I X).presheaf.stalk x) :
    eval 𝓘(ℂ, V) V (e (c.extend I x)) (c.holomorphicStalkEquivModelSpace hc x hx e s) =
      eval I X x s := by
  rw [← c.eval_holomorphicStalkEquivModelSpace_symm hc x hx e, RingEquiv.symm_apply_apply]

/-- On function germs, inverse chart comparison is composition with the chart and `e`. -/
@[simp↓]
theorem toFilterGerm_holomorphicStalkEquivModelSpace_symm
    (s : (holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk (e (c.extend I x))) :
    toFilterGerm I X x (𝓝 x) le_rfl ((c.holomorphicStalkEquivModelSpace hc x hx e).symm s) =
      (toFilterGerm 𝓘(ℂ, V) V (e (c.extend I x)) (𝓝 (e (c.extend I x))) le_rfl s).compTendsto
        (e ∘ c.extend I) (e.continuous.continuousAt.comp (c.continuousAt_extend hx)).tendsto := by
  simp only [c.holomorphicStalkEquivModelSpace_symm_apply, toFilterGerm_stalkPullback,
    Function.comp_apply]

/-- On function germs, chart comparison is composition with the inverse chart and `e.symm`. -/
@[simp↓]
theorem toFilterGerm_holomorphicStalkEquivModelSpace
    (s : (holomorphicStructureSheaf I X).presheaf.stalk x) :
    toFilterGerm 𝓘(ℂ, V) V (e (c.extend I x)) (𝓝 (e (c.extend I x))) le_rfl
        (c.holomorphicStalkEquivModelSpace hc x hx e s) =
      (toFilterGerm I X x (𝓝 x) le_rfl s).compTendsto ((c.extend I).symm ∘ e.symm)
        (by
          have he := e.symm.continuous.tendsto (e (c.extend I x))
          rw [e.symm_apply_apply] at he
          simpa only [c.extend_left_inv hx] using
            (c.continuousAt_extend_symm hx).tendsto.comp he) := by
  -- As above, unfold neighborhood membership in the constructor's extracted proofs.
  erw [holomorphicStalkEquivModelSpace,
    toFilterGerm_stalkPullbackEquiv_symm (f := e ∘ c.extend I)
      (g := (c.extend I).symm ∘ e.symm)]

section FiniteDimensional

variable [FiniteDimensional ℂ E]

/-- For a boundaryless model of finite dimension, a `C¹` chart identifies a holomorphic stalk with
a stalk on `Fin (Module.finrank ℂ E) → ℂ`. -/
def holomorphicStalkEquivFin (c : OpenPartialHomeomorph X H)
    (hc : c ∈ IsManifold.maximalAtlas I 1 X) {x : X} (hx : x ∈ c.source) :
    (holomorphicStructureSheaf I X).presheaf.stalk x ≃+*
      (holomorphicStructureSheaf 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ)
        (Fin (Module.finrank ℂ E) → ℂ)).presheaf.stalk
        ((ContinuousLinearEquiv.ofFinrankEq (by simp) :
          E ≃L[ℂ] Fin (Module.finrank ℂ E) → ℂ) (c.extend I x)) :=
  c.holomorphicStalkEquivModelSpace (V := Fin (Module.finrank ℂ E) → ℂ)
    (IsManifold.mem_maximalAtlas_of_ne_zero one_ne_zero hc) x hx
    (ContinuousLinearEquiv.ofFinrankEq (by simp))

/-- `holomorphicStalkEquivFin` is `holomorphicStalkEquivModelSpace` specialized to
`ContinuousLinearEquiv.ofFinrankEq`. -/
theorem holomorphicStalkEquivFin_eq (c : OpenPartialHomeomorph X H)
    (hc : c ∈ IsManifold.maximalAtlas I 1 X) {x : X} (hx : x ∈ c.source) :
    c.holomorphicStalkEquivFin hc hx =
      c.holomorphicStalkEquivModelSpace (IsManifold.mem_maximalAtlas_of_ne_zero one_ne_zero hc)
        x hx (ContinuousLinearEquiv.ofFinrankEq (by simp)) := by
  rfl

end FiniteDimensional

end OpenPartialHomeomorph

namespace TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ω X]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- For a boundaryless model, chart comparison identifies a holomorphic stalk with a stalk on a
chosen continuously linearly equivalent model space. The choice of `V : Type` also covers
higher-universe manifold models. -/
def stalkEquivModelSpace
    (x : X) (e : E ≃L[ℂ] V) :
    (holomorphicStructureSheaf I X).presheaf.stalk x ≃+*
      (holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk (e (extChartAt I x x)) :=
  (chartAt H x).holomorphicStalkEquivModelSpace (IsManifold.chart_mem_maximalAtlas x)
    x (mem_chart_source H x) e

/-- The inverse chart comparison is pullback along the chart followed by `e`. -/
theorem stalkEquivModelSpace_symm_apply
    (x : X) (e : E ≃L[ℂ] V)
    (s : (holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk (e (extChartAt I x x))) :
    (stalkEquivModelSpace x e).symm s =
      stalkPullback (J := 𝓘(ℂ, V)) (f := e ∘ extChartAt I x) (a := x)
        (((chartAt H x).open_source.eventually_mem (mem_chart_source H x)).mono fun _ hy ↦
          e.contDiff.contMDiff.contMDiffAt.comp _ (contMDiffAt_extChartAt' hy)) s :=
  (chartAt H x).holomorphicStalkEquivModelSpace_symm_apply
    (IsManifold.chart_mem_maximalAtlas x) x (mem_chart_source H x) e s

-- Pre-order cancellation is needed here too: post-order RingEquiv simp rules alone do not
-- cancel after simp traverses the chart-dependent stalk types.
/-- Inverse chart comparison cancels chart comparison. -/
@[simp↓]
theorem stalkEquivModelSpace_symm_apply_apply
    (x : X) (e : E ≃L[ℂ] V) (s : (holomorphicStructureSheaf I X).presheaf.stalk x) :
    (stalkEquivModelSpace x e).symm (stalkEquivModelSpace x e s) = s :=
  (stalkEquivModelSpace x e).symm_apply_apply s

/-- Chart comparison cancels inverse chart comparison. -/
@[simp↓]
theorem stalkEquivModelSpace_apply_symm_apply
    (x : X) (e : E ≃L[ℂ] V)
    (s : (holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk (e (extChartAt I x x))) :
    stalkEquivModelSpace x e ((stalkEquivModelSpace x e).symm s) = s :=
  (stalkEquivModelSpace x e).apply_symm_apply s

-- Normalize chart comparison before simp expands the extended chart in the stalk's base point.
/-- The inverse chart comparison preserves evaluation. -/
@[simp↓]
theorem eval_stalkEquivModelSpace_symm
    (x : X) (e : E ≃L[ℂ] V)
    (s : (holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk (e (extChartAt I x x))) :
    eval I X x ((stalkEquivModelSpace x e).symm s) =
      eval 𝓘(ℂ, V) V (e (extChartAt I x x)) s := by
  simp only [stalkEquivModelSpace_symm_apply, eval_stalkPullback, Function.comp_apply]

/-- Chart comparison preserves evaluation. -/
@[simp↓]
theorem eval_stalkEquivModelSpace
    (x : X) (e : E ≃L[ℂ] V) (s : (holomorphicStructureSheaf I X).presheaf.stalk x) :
    eval 𝓘(ℂ, V) V (e (extChartAt I x x)) (stalkEquivModelSpace x e s) =
      eval I X x s := by
  rw [← eval_stalkEquivModelSpace_symm, RingEquiv.symm_apply_apply]

/-- On function germs, the inverse chart comparison is composition with the chart and `e`. -/
@[simp↓]
theorem toFilterGerm_stalkEquivModelSpace_symm
    (x : X) (e : E ≃L[ℂ] V)
    (s : (holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk (e (extChartAt I x x))) :
    toFilterGerm I X x (𝓝 x) le_rfl ((stalkEquivModelSpace x e).symm s) =
      (toFilterGerm 𝓘(ℂ, V) V (e (extChartAt I x x))
        (𝓝 (e (extChartAt I x x))) le_rfl s).compTendsto (e ∘ extChartAt I x)
          (e.continuous.continuousAt.comp (continuousAt_extChartAt x)).tendsto := by
  simp only [stalkEquivModelSpace_symm_apply, toFilterGerm_stalkPullback, Function.comp_apply]

omit [I.Boundaryless] [IsManifold I ω X] in
/-- The inverse of the chart comparison map `e ∘ extChartAt I x` tends to `x` at the image of `x`.
-/
theorem tendsto_extChartAt_symm_comp_symm (x : X) (e : E ≃L[ℂ] V) :
    Tendsto ((extChartAt I x).symm ∘ e.symm) (𝓝 (e (extChartAt I x x))) (𝓝 x) := by
  have he := e.symm.continuous.tendsto (e (extChartAt I x x))
  rw [e.symm_apply_apply] at he
  simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm x).tendsto.comp he

/-- On function germs, chart comparison is composition with the inverse chart and `e.symm`. -/
@[simp↓]
theorem toFilterGerm_stalkEquivModelSpace
    (x : X) (e : E ≃L[ℂ] V) (s : (holomorphicStructureSheaf I X).presheaf.stalk x) :
    toFilterGerm 𝓘(ℂ, V) V (e (extChartAt I x x))
        (𝓝 (e (extChartAt I x x))) le_rfl (stalkEquivModelSpace x e s) =
      (toFilterGerm I X x (𝓝 x) le_rfl s).compTendsto ((extChartAt I x).symm ∘ e.symm)
        (tendsto_extChartAt_symm_comp_symm x e) := by
  exact (chartAt H x).toFilterGerm_holomorphicStalkEquivModelSpace
    (IsManifold.chart_mem_maximalAtlas x) x (mem_chart_source H x) e s

omit [IsManifold I ω X] in
/-- A chart at `x`, followed by a linear isomorphism onto a model in `Type`, identifies the
holomorphic stalk at `x` with a holomorphic stalk of a finite-dimensional complex vector space of
the same dimension. -/
theorem exists_ringEquiv_stalk_modelSpace [FiniteDimensional ℂ E] [IsManifold I 1 X] (x : X) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V) (_ : FiniteDimensional ℂ V)
      (v : V), Module.finrank ℂ V = Module.finrank ℂ E ∧
        Nonempty ((holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk v ≃+*
          (holomorphicStructureSheaf I X).presheaf.stalk x) :=
  -- The model `E` may live in any universe, while the stalks of model spaces are compared in
  -- `Type`: compose the chart at `x` with a linear isomorphism onto a space in `Type`.
  ⟨Fin (Module.finrank ℂ E) → ℂ, inferInstance, inferInstance, inferInstance,
    _, by simp, ⟨((chartAt H x).holomorphicStalkEquivFin
      (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source H x)).symm⟩⟩

end TauCeti.holomorphicStructureSheaf

namespace ContinuousLinearEquiv

open TauCeti.holomorphicStructureSheaf

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- Pullback along a continuous linear equivalence is bijective on holomorphic stalks. -/
theorem holomorphicStalkPullback_bijective (e : V ≃L[ℂ] W) (x : V) :
    Function.Bijective (stalkPullback (I := 𝓘(ℂ, V)) (J := 𝓘(ℂ, W)) (a := x)
      (Eventually.of_forall fun _ ↦ e.contDiff.contMDiff.contMDiffAt)) :=
  stalkPullback_bijective _ (Eventually.of_forall fun _ ↦ e.symm.contDiff.contMDiff.contMDiffAt)
    (Eventually.of_forall e.symm_apply_apply) (Eventually.of_forall e.apply_symm_apply)

end ContinuousLinearEquiv

namespace TauCeti.holomorphicStructureSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]

/-- An isomorphism-invariant property of commutative rings holds for every holomorphic stalk of a
finite-dimensional complex manifold without boundary as soon as it holds for `ℂ` and passes, for
every `n : ℕ`, from the holomorphic stalks of `Fin n → ℂ` to the holomorphic stalk of
`(Fin n → ℂ) × ℂ` at `(0, 0)`. -/
theorem stalk_induction (P : ∀ (R : Type) [CommRing R], Prop)
    (hequiv : ∀ {A B : Type} [CommRing A] [CommRing B], (A ≃+* B) → P A → P B)
    (h₀ : P ℂ)
    (hprod : ∀ n : ℕ,
      (∀ x : Fin n → ℂ,
        P ((holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ)).presheaf.stalk x)) →
      P ((holomorphicStructureSheaf 𝓘(ℂ, (Fin n → ℂ) × ℂ)
        ((Fin n → ℂ) × ℂ)).presheaf.stalk (0, 0)))
    (x : X) :
    P ((holomorphicStructureSheaf I X).presheaf.stalk x) := by
  have hmodel : ∀ (n : ℕ) (y : Fin n → ℂ),
      P ((holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ)).presheaf.stalk y) := by
    intro n
    induction n with
    | zero =>
      intro y
      exact hequiv
        (evalEquivOfNhdsEqPure 𝓘(ℂ, Fin 0 → ℂ) (congrFun (nhds_discrete _) y)).symm h₀
    | succ n ih =>
      intro y
      let e : (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin n → ℂ) × ℂ :=
        ContinuousLinearEquiv.ofFinrankEq (by simp)
      let f : (Fin (n + 1) → ℂ) → (Fin n → ℂ) × ℂ := fun z ↦ e (z - y)
      let g : (Fin n → ℂ) × ℂ → Fin (n + 1) → ℂ := fun w ↦ e.symm w + y
      have hf : ContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, (Fin n → ℂ) × ℂ) ω f :=
        (by fun_prop : ContDiff ℂ ω f).contMDiff
      have hg : ContMDiff 𝓘(ℂ, (Fin n → ℂ) × ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω g :=
        (by fun_prop : ContDiff ℂ ω g).contMDiff
      have hfy : f y = (0, 0) := by simp [f, Prod.mk_zero_zero]
      have hbij := stalkPullback_bijective (I := 𝓘(ℂ, Fin (n + 1) → ℂ))
        (J := 𝓘(ℂ, (Fin n → ℂ) × ℂ)) (a := y)
        (Eventually.of_forall fun _ ↦ hf.contMDiffAt)
        (Eventually.of_forall fun _ ↦ hg.contMDiffAt)
        (Eventually.of_forall fun z ↦ by simp [f, g])
        (Eventually.of_forall fun w ↦ by simp [f, g])
      exact hequiv ((RingEquiv.cast (R := fun p ↦
          (holomorphicStructureSheaf 𝓘(ℂ, (Fin n → ℂ) × ℂ) ((Fin n → ℂ) × ℂ)).presheaf.stalk p)
          hfy.symm).trans (RingEquiv.ofBijective _ hbij))
        (hprod n ih)
  exact hequiv ((chartAt H x).holomorphicStalkEquivFin
    (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source H x)).symm
    (hmodel (Module.finrank ℂ E) _)

end TauCeti.holomorphicStructureSheaf
