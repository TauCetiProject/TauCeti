/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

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
* `ImplicitFunctionData.exists_mem_nhds_injOn_implicitFunction` gives local injectivity of
  the implicit function in the right coordinate at the central level.
* `HasStrictFDerivAt.exists_mem_nhds_injOn_implicitFunctionOfComplemented` and
  `HasStrictFDerivAt.exists_mem_nhds_injOn_implicitFunction` specialize this to the
  kernel of the derivative.
* `HasStrictFDerivAt.implicitFunctionDataOfProj`: the implicit-function data of a map with
  surjective derivative and a given continuous projection onto the kernel of the derivative.
* `HasStrictFDerivAt.exists_openPartialHomeomorph_eq_fst`: on a level set of a function of two
  variables whose derivative in the second variable is invertible, the first variable is a chart.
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

section FiniteDimensional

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

end FiniteDimensional

section ProdDomain

variable {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

/-- **The first variable is a chart of a level set.** If `g : E₁ × E₂ → G` is strictly
differentiable at `u` and its derivative in the second variable is invertible, then the first
projection is a homeomorphism from a neighbourhood of `u` in the level set of `g` through `u` onto
an open subset of `E₁`. -/
theorem exists_openPartialHomeomorph_eq_fst {g : E₁ × E₂ → G} {g' : E₁ × E₂ →L[𝕜] G}
    {u : E₁ × E₂} {c : G} (hg : HasStrictFDerivAt g g' u)
    (hg' : (g' ∘L .inr 𝕜 E₁ E₂).IsInvertible) (hu : g u = c) :
    ∃ φ : OpenPartialHomeomorph {x | g x = c} E₁, ⟨u, hu⟩ ∈ φ.source ∧ ∀ x, φ x = x.val.1 := by
  obtain ⟨Φ, rfl, hΦ, rfl⟩ : ∃ Φ : ImplicitFunctionData 𝕜 (E₁ × E₂) G E₁,
      Φ.leftFun = g ∧ Φ.rightFun = Prod.fst ∧ Φ.pt = u :=
    ⟨hg.implicitFunctionDataOfProdDomain hg', by simp, by simp, by simp⟩
  exact ⟨Φ.levelSetChart hu, Φ.mem_levelSetChart_source hu, fun x ↦ by
    rw [Φ.levelSetChart_apply, hΦ]⟩

end ProdDomain

end HasStrictFDerivAt
