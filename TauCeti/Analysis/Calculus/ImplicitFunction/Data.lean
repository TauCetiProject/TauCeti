/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Implicit
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Topology.OpenPartialHomeomorph.Embedding

-- Mathlib does not export equations relating the two implicit functions to the data.
import all Mathlib.Analysis.Calculus.Implicit

/-!
# Charts on level sets from implicit-function data

Mathlib's `ImplicitFunctionData` packages two strictly differentiable maps `leftFun : E → F` and
`rightFun : E → G` at a point `pt` whose derivatives are surjective with complementary kernels,
and `ImplicitFunctionData.toOpenPartialHomeomorph` is the local homeomorphism
`x ↦ (leftFun x, rightFun x)` near `pt`. Restricting it to the level set `{x | leftFun x = c}`
through `pt` shows that `rightFun` is a chart of that level set at `pt`
(`ImplicitFunctionData.levelSetChart`).

## Main declarations

* `ImplicitFunctionData.levelSetChart`: on a level set of the left function of implicit-function
  data, the right function as an open partial homeomorphism whose source contains the base point.
* `ImplicitFunctionData.exists_openPartialHomeomorph_of_isEmbedding`: the same chart on a space
  embedded in the level set, as a neighbourhood of the base point.
* `ImplicitFunctionData.exists_mem_nhds_injOn_implicitFunction` gives local injectivity of
  the implicit function in the right coordinate at the central level.
* `HasStrictFDerivAt.exists_mem_nhds_injOn_implicitFunctionOfComplemented` and
  `HasStrictFDerivAt.exists_mem_nhds_injOn_implicitFunction` specialize this to the
  kernel of the derivative.
* `HasStrictFDerivAt.implicitFunctionDataOfProj`: the implicit-function data of a map with
  surjective derivative and a given continuous projection onto the kernel of the derivative.
* `HasStrictFDerivAt.implicitFunctionDataOfCoprod`: the implicit-function data of a map of two
  variables whose partial derivative `D` in the first is surjective with complemented kernel. Its
  right function keeps the second variable, so it gives charts of level sets with the second
  variable as a coordinate.
-/

public section

namespace ImplicitFunctionData

/-- `Prod.snd` undoes inserting a constant first coordinate. -/
private theorem leftInvOn_snd_mk {F G : Type*} (c : F) (s : Set G) :
    Set.LeftInvOn (Prod.snd : F × G → G) (fun g ↦ (c, g)) s :=
  fun _ _ ↦ rfl

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
  (φ : ImplicitFunctionData 𝕜 E F G) {c : F} (hc : φ.leftFun φ.pt = c)

/-- A point of the slice `{c} × G` of the target is the image of a point of the level set. -/
private theorem leftFun_symm_mk {g : G} (hg : (c, g) ∈ φ.toOpenPartialHomeomorph.target) :
    φ.toOpenPartialHomeomorph.symm (c, g) ∈ {x | φ.leftFun x = c} := by
  have h := congrArg Prod.fst (φ.toOpenPartialHomeomorph.right_inv hg)
  rwa [φ.toOpenPartialHomeomorph_apply] at h

/-- On the level set, reinserting the constant first coordinate recovers the value of
`ImplicitFunctionData.toOpenPartialHomeomorph`. -/
private theorem mk_snd_toOpenPartialHomeomorph {x : E} (hx : x ∈ {x | φ.leftFun x = c}) :
    (c, (φ.toOpenPartialHomeomorph x).2) = φ.toOpenPartialHomeomorph x := by
  rw [φ.toOpenPartialHomeomorph_apply, hx.out]

/-- **Implicit function theorem on a level set.** The chart of the level set
`{x | φ.leftFun x = c}` through the base point given by the right function: Mathlib's
`ImplicitFunctionData.toOpenPartialHomeomorph`, `x ↦ (leftFun x, rightFun x)`, restricted to the
level set, on which its first component is constantly `c`. -/
noncomputable def levelSetChart : OpenPartialHomeomorph {x | φ.leftFun x = c} G :=
  φ.toOpenPartialHomeomorph.subtypeCoord {x | φ.leftFun x = c} ⟨⟨φ.pt, hc⟩⟩ (fun g ↦ (c, g))
    Prod.snd φ.leftFun_symm_mk (fun _ hx ↦ φ.mk_snd_toOpenPartialHomeomorph hx)
    (leftInvOn_snd_mk c _) (continuous_const.prodMk continuous_id) continuous_snd.continuousOn

/-- The source of the level-set chart is the source of
`ImplicitFunctionData.toOpenPartialHomeomorph`, seen inside the level set. -/
theorem levelSetChart_source :
    (φ.levelSetChart hc).source = Subtype.val ⁻¹' φ.toOpenPartialHomeomorph.source := by
  unfold levelSetChart
  apply OpenPartialHomeomorph.subtypeCoord_source

/-- The target of the level-set chart is the slice `{c} × G` of the target of
`ImplicitFunctionData.toOpenPartialHomeomorph`, read in `G`. -/
theorem levelSetChart_target :
    (φ.levelSetChart hc).target = (fun g ↦ (c, g)) ⁻¹' φ.toOpenPartialHomeomorph.target := by
  unfold levelSetChart
  apply OpenPartialHomeomorph.subtypeCoord_target

/-- The level-set chart is the right function. -/
@[simp]
theorem levelSetChart_apply (x : {x | φ.leftFun x = c}) :
    φ.levelSetChart hc x = φ.rightFun x.val := by
  unfold levelSetChart
  rw [OpenPartialHomeomorph.subtypeCoord_apply, φ.toOpenPartialHomeomorph_apply]

/-- On its target, the inverse of the level-set chart is the inverse of
`ImplicitFunctionData.toOpenPartialHomeomorph`, read on the slice `{c} × G`. -/
theorem coe_levelSetChart_symm_apply {g : G} (hg : g ∈ (φ.levelSetChart hc).target) :
    ((φ.levelSetChart hc).symm g : E) = φ.toOpenPartialHomeomorph.symm (c, g) := by
  rw [levelSetChart_target] at hg
  unfold levelSetChart
  rw [OpenPartialHomeomorph.coe_subtypeCoord_symm_apply _ _ _ _ _ _ _ _ _ _ hg]

/-- The base point lies in the source of the level-set chart. -/
theorem mem_levelSetChart_source : ⟨φ.pt, hc⟩ ∈ (φ.levelSetChart hc).source := by
  rw [levelSetChart_source]
  exact φ.pt_mem_toOpenPartialHomeomorph_source

open scoped Topology

/-- With the left coordinate fixed at its base value, the implicit function is
injective near the right coordinate of the base point. -/
theorem exists_mem_nhds_injOn_implicitFunction :
    ∃ t ∈ 𝓝 (φ.rightFun φ.pt), Set.InjOn (φ.implicitFunction (φ.leftFun φ.pt)) t := by
  obtain ⟨t, ht, h⟩ := φ.rightFun_implicitFunction.curry_nhds.self_of_nhds.exists_mem
  have hinv : Set.LeftInvOn φ.rightFun (φ.implicitFunction (φ.leftFun φ.pt)) t := h
  exact ⟨t, ht, hinv.injOn⟩

open Topology in
/-- **Charts of spaces embedded as level sets.** Let `Ψ : X → E` be an embedding into the level set
`{x | φ.leftFun x = c}` whose range contains all the points of the level set near `φ.pt = Ψ x₀`.
Then the right function, composed with `Ψ`, is a chart of `X` at `x₀`. -/
theorem exists_openPartialHomeomorph_of_isEmbedding {X : Type*} [TopologicalSpace X] {Ψ : X → E}
    (hΨ : IsEmbedding Ψ) {x₀ : X} (hx₀ : Ψ x₀ = φ.pt) (hc : ∀ x, φ.leftFun (Ψ x) = c)
    (hr : ∀ᶠ z in 𝓝 φ.pt, φ.leftFun z = c → z ∈ Set.range Ψ) :
    ∃ e : OpenPartialHomeomorph X G, x₀ ∈ e.source ∧ ∀ x ∈ e.source, e x = φ.rightFun (Ψ x) := by
  have hpt : φ.leftFun φ.pt = c := hx₀ ▸ hc x₀
  have hx : Set.codRestrict Ψ {x | φ.leftFun x = c} hc x₀ = ⟨φ.pt, hpt⟩ := Subtype.ext hx₀
  obtain ⟨e, he, hev⟩ := (hΨ.codRestrict _ hc).exists_openPartialHomeomorph_of_range_mem_nhds
    (x := x₀) (by
      rw [hx]
      filter_upwards [continuous_subtypeVal.continuousAt.eventually hr] with z hz
      obtain ⟨x, h⟩ := hz z.property
      exact ⟨x, Subtype.ext h⟩)
    (φ.levelSetChart hpt) (hx ▸ φ.mem_levelSetChart_source hpt)
  exact ⟨e, he, fun x hxe ↦ (hev hxe).trans (φ.levelSetChart_apply hpt _)⟩

end ImplicitFunctionData

namespace HasStrictFDerivAt

open Set Filter
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : E → F} {D : E →L[𝕜] F} {a : E}

section Complemented

variable [CompleteSpace F] (hd : HasStrictFDerivAt f D a) (hr : D.range = ⊤)
  (hker : D.ker.ClosedComplemented)

/-- The implicit function for a complemented kernel is the implicit function of the
data obtained by projecting onto that kernel. -/
theorem implicitFunctionOfComplemented_def :
    hd.implicitFunctionOfComplemented f D hr hker =
      (hd.implicitFunctionDataOfComplemented f D hr hker).implicitFunction := by
  rfl

/-- For a surjective derivative with complemented kernel, the implicit function
at the central level is injective near zero. -/
theorem exists_mem_nhds_injOn_implicitFunctionOfComplemented :
    ∃ t ∈ 𝓝 (0 : D.ker), InjOn (hd.implicitFunctionOfComplemented f D hr hker (f a)) t := by
  rw [hd.implicitFunctionOfComplemented_def]
  simpa only [implicitFunctionDataOfComplemented, sub_self, map_zero] using
    (hd.implicitFunctionDataOfComplemented f D hr hker).exists_mem_nhds_injOn_implicitFunction

end Complemented

section Proj

variable [CompleteSpace F]

/-- The implicit-function data for a map `f` with surjective derivative `D` at `a` and a given
continuous projection `P` onto `ker D`: the map `x ↦ (f x, P x)` is a local homeomorphism near `a`.
Unlike `HasStrictFDerivAt.implicitFunctionDataOfComplemented`, the projection is chosen by the
caller. -/
noncomputable def implicitFunctionDataOfProj (hd : HasStrictFDerivAt f D a) (hr : D.range = ⊤)
    (P : E →L[𝕜] D.ker) (hP : ∀ y : D.ker, P y = y) : ImplicitFunctionData 𝕜 E F D.ker where
  leftFun := f
  leftDeriv := D
  rightFun := P
  rightDeriv := P
  pt := a
  hasStrictFDerivAt_leftFun := hd
  hasStrictFDerivAt_rightFun := P.hasStrictFDerivAt
  range_leftDeriv := hr
  range_rightDeriv := LinearMap.range_eq_of_proj hP
  isCompl_ker := LinearMap.isCompl_of_proj hP

variable (hd : HasStrictFDerivAt f D a) (hr : D.range = ⊤) (P : E →L[𝕜] D.ker)
  (hP : ∀ y : D.ker, P y = y)

/-- The base point of `HasStrictFDerivAt.implicitFunctionDataOfProj` is the point `a`. -/
@[simp]
theorem implicitFunctionDataOfProj_pt : (hd.implicitFunctionDataOfProj hr P hP).pt = a := (rfl)

/-- The left function of `HasStrictFDerivAt.implicitFunctionDataOfProj` is `f`. -/
@[simp]
theorem implicitFunctionDataOfProj_leftFun :
    (hd.implicitFunctionDataOfProj hr P hP).leftFun = f := (rfl)

/-- The left derivative of `HasStrictFDerivAt.implicitFunctionDataOfProj` is `D`. -/
@[simp]
theorem implicitFunctionDataOfProj_leftDeriv :
    (hd.implicitFunctionDataOfProj hr P hP).leftDeriv = D := (rfl)

/-- The right function of `HasStrictFDerivAt.implicitFunctionDataOfProj` is the projection. -/
@[simp]
theorem implicitFunctionDataOfProj_rightFun :
    (hd.implicitFunctionDataOfProj hr P hP).rightFun = P := (rfl)

/-- The right derivative of `HasStrictFDerivAt.implicitFunctionDataOfProj` is the projection. -/
@[simp]
theorem implicitFunctionDataOfProj_rightDeriv :
    (hd.implicitFunctionDataOfProj hr P hP).rightDeriv = P := (rfl)

end Proj

section Coprod

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G] [CompleteSpace F]
  {g : E × G → F} {T : G →L[𝕜] F} {b : E × G}

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] in
/-- The projection `(x, y) ↦ (P x, y)`, for a projection `P` onto the kernel of a surjective
operator `D`, has a kernel complementary to that of `(x, y) ↦ D x + T y`. -/
private theorem isCompl_ker_coprod_ker_prodMap (hr : D.range = ⊤) (P : E →L[𝕜] D.ker)
    (hP : ∀ y : D.ker, P y = y) :
    IsCompl (D.coprod T).ker (P.prodMap (ContinuousLinearMap.id 𝕜 G)).ker := by
  refine ⟨Submodule.disjoint_def.2 ?_, Submodule.codisjoint_iff_exists_add_eq.2 ?_⟩
  · rintro ⟨x, y⟩ h₁ h₂
    obtain ⟨hx, rfl⟩ : P x = 0 ∧ y = 0 := by simpa using h₂
    have hD : x ∈ D.ker := by simpa using h₁
    have h := hP ⟨x, hD⟩
    rw [hx] at h
    simpa using (congrArg Subtype.val h).symm
  · rintro ⟨x, y⟩
    obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 hr (D x + T y)
    replace hv : D v = D x + T y := hv
    -- Move `v` in the kernel of `D` so that it is killed by `P`.
    refine ⟨(x - (v - P v), y), (v - P v, 0), ?_, ?_, by simp⟩
    · have h : D (P v) = 0 := (P v).property
      simp [hv, h]
    · simp [hP]

/-- The implicit-function data for a map `g` of two variables whose derivative at `b` is
`(x, y) ↦ D x + T y` with `D` surjective, and a given continuous projection `P` onto `ker D`: the
map `(x, y) ↦ (g (x, y), (P x, y))` is a local homeomorphism near `b`. On a level set of `g` the
second variable `y` is thus one of the coordinates. -/
noncomputable def implicitFunctionDataOfCoprod (hg : HasStrictFDerivAt g (D.coprod T) b)
    (hr : D.range = ⊤) (P : E →L[𝕜] D.ker) (hP : ∀ y : D.ker, P y = y) :
    ImplicitFunctionData 𝕜 (E × G) F (D.ker × G) where
  leftFun := g
  leftDeriv := D.coprod T
  rightFun := P.prodMap (ContinuousLinearMap.id 𝕜 G)
  rightDeriv := P.prodMap (ContinuousLinearMap.id 𝕜 G)
  pt := b
  hasStrictFDerivAt_leftFun := hg
  hasStrictFDerivAt_rightFun := (P.prodMap (ContinuousLinearMap.id 𝕜 G)).hasStrictFDerivAt
  range_leftDeriv := LinearMap.range_eq_top.2 fun z ↦ by
    obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 hr z
    exact ⟨(v, 0), by simpa using hv⟩
  range_rightDeriv := LinearMap.range_eq_top.2 fun z ↦ ⟨(z.1, z.2), by simp [hP]⟩
  isCompl_ker := isCompl_ker_coprod_ker_prodMap hr P hP

variable (hg : HasStrictFDerivAt g (D.coprod T) b) (hr : D.range = ⊤) (P : E →L[𝕜] D.ker)
  (hP : ∀ y : D.ker, P y = y)

/-- The base point of `HasStrictFDerivAt.implicitFunctionDataOfCoprod` is the point `b`. -/
@[simp]
theorem implicitFunctionDataOfCoprod_pt : (hg.implicitFunctionDataOfCoprod hr P hP).pt = b := (rfl)

/-- The left function of `HasStrictFDerivAt.implicitFunctionDataOfCoprod` is `g`. -/
@[simp]
theorem implicitFunctionDataOfCoprod_leftFun :
    (hg.implicitFunctionDataOfCoprod hr P hP).leftFun = g := (rfl)

/-- The right function of `HasStrictFDerivAt.implicitFunctionDataOfCoprod` projects the first
variable to `ker D` and keeps the second. -/
@[simp]
theorem implicitFunctionDataOfCoprod_rightFun (x : E × G) :
    (hg.implicitFunctionDataOfCoprod hr P hP).rightFun x = (P x.1, x.2) := (rfl)

end Coprod

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

/-- The implicit function for a finite-dimensional target uses the complement
provided by finite dimensionality of the range. -/
theorem implicitFunction_eq_implicitFunctionOfComplemented (hd : HasStrictFDerivAt f D a)
    (hr : D.range = ⊤) :
    hd.implicitFunction f D hr =
      (have := FiniteDimensional.completeSpace 𝕜 F
       hd.implicitFunctionOfComplemented f D hr
         D.ker_closedComplemented_of_finiteDimensional_range) := by
  rfl

/-- For a finite-dimensional target, the implicit function at the central level
is injective near zero. -/
theorem exists_mem_nhds_injOn_implicitFunction (hd : HasStrictFDerivAt f D a)
    (hr : D.range = ⊤) :
    ∃ t ∈ 𝓝 (0 : D.ker), InjOn (hd.implicitFunction f D hr (f a)) t := by
  have := FiniteDimensional.completeSpace 𝕜 F
  rw [hd.implicitFunction_eq_implicitFunctionOfComplemented]
  exact hd.exists_mem_nhds_injOn_implicitFunctionOfComplemented hr
    D.ker_closedComplemented_of_finiteDimensional_range

end HasStrictFDerivAt
