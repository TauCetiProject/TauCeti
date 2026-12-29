/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Topology.IsLocalHomeomorph.Basic
public import TauCeti.Geometry.Manifold.Diffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Injective local diffeomorphisms on open sets

A local diffeomorphism that is injective on an open set identifies that set smoothly with
its image. The inverse is smooth because it agrees near each image point with a local
smooth inverse.

Main results:
* `IsLocalDiffeomorphAt.contMDiffAt_invFunOn`: the inverse of a map injective on an open set is
  smooth at the image of each point at which the map is a local diffeomorphism.
* `IsLocalDiffeomorphOn.contMDiffOn_invFunOn`: the inverse on an injective open set is smooth.
* `IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn`: the partial diffeomorphism onto the image,
  with simp lemmas for its source, target, forward function and inverse.
* `IsLocalDiffeomorph.diffeomorphOfInjective`: an injective local diffeomorphism as a
  diffeomorphism onto its open image.
* `IsLocalDiffeomorphOn.exists_image_setOf_le_eq`: the image of a compact sublevel contained in
  the open set is again a sublevel, of a continuous function agreeing with the original one read
  through the inverse near the image of the level.
* `IsLocalDiffeomorph.diffeomorphOfInjectiveOfRangeEq`: the same construction onto a
  specified open range, with forward and inverse computation laws.

The construction extends Mathlib's `IsLocalDiffeomorph.diffeomorphOfBijective`, using
`Set.InjOn.toPartialEquiv` for the inverse and its inverse laws. Nonemptiness of the domain
is required to define the inverse function outside the image, even when the open set is empty.

Reference: J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Proposition 4.6.
-/

public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞} {f : M → N} {s : Set M}

/-- The inverse of a map injective on an open set `s` is `C^n` at the image of every point of `s` at
which the map is a local diffeomorphism. -/
theorem IsLocalDiffeomorphAt.contMDiffAt_invFunOn [Nonempty M] {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) (hs : IsOpen s) (hx : x ∈ s) (hinj : InjOn f s) :
    ContMDiffAt J I n (invFunOn f s) (f x) := by
  have hmem : s ∈ 𝓝 (hf.localInverse (f x)) := by
    rw [hf.localInverse_left_inv hf.localInverse_mem_target]
    exact hs.mem_nhds hx
  refine hf.contMDiffAt_localInverse.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt_localInverse.eventually_mem hmem,
    hf.localInverse_open_source.mem_nhds hf.localInverse_mem_source] with y hys hy
  rw [← hinj.leftInvOn_invFunOn hys, hf.localInverse_right_inv hy]

namespace IsLocalDiffeomorphOn

variable [Nonempty M]

/-- The inverse of a local diffeomorphism injective on an open set is `C^n` on its image.
The values chosen outside the image impose no regularity requirement. -/
theorem contMDiffOn_invFunOn (hf : IsLocalDiffeomorphOn I J n f s)
    (hs : IsOpen s) (hinj : InjOn f s) :
    ContMDiffOn J I n (invFunOn f s) (f '' s) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ((hf ⟨x, hx⟩).contMDiffAt_invFunOn hs hx hinj).contMDiffWithinAt

/-- A local diffeomorphism injective on an open set, packaged as a partial diffeomorphism
with that source and its actual image as target. No global injectivity is needed. -/
def partialDiffeomorphOfInjOn (hf : IsLocalDiffeomorphOn I J n f s)
    (hs : IsOpen s) (hinj : InjOn f s) : PartialDiffeomorph I J M N n where
  toPartialEquiv := hinj.toPartialEquiv f s
  open_source := hs
  open_target := hf.isLocalHomeomorphOn.isOpen_image hs
  contMDiffOn_toFun := hf.contMDiffOn
  contMDiffOn_invFun := hf.contMDiffOn_invFunOn hs hinj

/-- The assembled partial diffeomorphism has exactly the prescribed open source. -/
@[simp] theorem partialDiffeomorphOfInjOn_source (hf : IsLocalDiffeomorphOn I J n f s)
    (hs : IsOpen s) (hinj : InjOn f s) :
    (hf.partialDiffeomorphOfInjOn hs hinj).source = s := (rfl)

/-- The target of the assembled partial diffeomorphism is the image of its source. -/
@[simp] theorem partialDiffeomorphOfInjOn_target (hf : IsLocalDiffeomorphOn I J n f s)
    (hs : IsOpen s) (hinj : InjOn f s) :
    (hf.partialDiffeomorphOfInjOn hs hinj).target = f '' s := (rfl)

/-- The assembled partial diffeomorphism retains the original forward function everywhere. -/
@[simp] theorem coe_partialDiffeomorphOfInjOn (hf : IsLocalDiffeomorphOn I J n f s)
    (hs : IsOpen s) (hinj : InjOn f s) :
    ⇑(hf.partialDiffeomorphOfInjOn hs hinj) = f := (rfl)

/-- The inverse function of the assembled partial diffeomorphism is the inverse on its source. -/
@[simp] theorem partialDiffeomorphOfInjOn_symm_apply (hf : IsLocalDiffeomorphOn I J n f s)
    (hs : IsOpen s) (hinj : InjOn f s) (y : N) :
    (hf.partialDiffeomorphOfInjOn hs hinj).toPartialEquiv.symm y = invFunOn f s y := (rfl)

end IsLocalDiffeomorphOn

section Sublevel

variable {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [Nonempty M]
  [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  {n : WithTop ℕ∞} {f : M → N} {s : Set M}

/-- **The image of a compact sublevel is a sublevel.** Let `f` be a local diffeomorphism injective
on an open set `s` containing the compact sublevel `{g ≤ c}` of a continuous function `g`. Then
`f '' {g ≤ c}` is the sublevel `{g' ≤ c}` of a continuous function `g'` on the target which takes
the value `g x` at `f x` for `g x ≤ c`, and agrees with `g` read through the inverse of `f` on `s`
near the image of each point of the level `g⁻¹(c)`. The function `g'` is `g ∘ f⁻¹` truncated at
`c + 1` and cut off to the constant `c + 1` away from the image. -/
theorem IsLocalDiffeomorphOn.exists_image_setOf_le_eq (hf : IsLocalDiffeomorphOn I J n f s)
    (hs : IsOpen s) (hinj : InjOn f s) {g : M → ℝ} {c : ℝ} (hg : Continuous g)
    (hK : IsCompact {x | g x ≤ c}) (hKs : {x | g x ≤ c} ⊆ s) :
    ∃ g' : N → ℝ, Continuous g' ∧ f '' {x | g x ≤ c} = {y | g' y ≤ c} ∧
      (∀ x, g x ≤ c → g' (f x) = g x) ∧
      ∀ x, g x = c → g' =ᶠ[𝓝 (f x)] g ∘ invFunOn f s := by
  set ψ := invFunOn f s
  have hψf : ∀ x ∈ s, ψ (f x) = x := fun x hx ↦ hinj.leftInvOn_invFunOn hx
  have hψc : ContinuousOn ψ (f '' s) := (hf.contMDiffOn_invFunOn hs hinj).continuousOn
  have hs' : IsOpen (f '' s) := hf.isLocalHomeomorphOn.isOpen_image hs
  have hfK : IsCompact (f '' {x | g x ≤ c}) :=
    hK.image_of_continuousOn (hf.contMDiffOn.continuousOn.mono hKs)
  obtain ⟨σ, hσs, hσ1, -, hσs', hσI⟩ :=
    hfK.exists_contMDiff_one_nhds_tsupport_subset J hs' (image_mono hKs)
  have hσK : ∀ x, g x ≤ c → σ (f x) = 1 := fun x hx ↦
    hσ1.self_of_nhdsSet _ (mem_image_of_mem f hx)
  set g' : N → ℝ := fun y ↦ c + 1 - σ y * (c + 1 - min (g (ψ y)) (c + 1)) with hg'
  have hg'K : ∀ x, g x ≤ c → g' (f x) = g x := fun x hx ↦ by
    simp only [hg', hσK x hx, hψf x (hKs hx), one_mul, min_eq_left (by linarith : g x ≤ c + 1)]
    ring
  -- Outside the image, either `σ = 0` or `g ∘ ψ > c`, and in both cases `g' > c`.
  have hg'le : ∀ y, g' y ≤ c → y ∈ f '' {x | g x ≤ c} := fun y hy ↦ by
    by_contra hyK
    by_cases hys : y ∈ f '' s
    · obtain ⟨x, hxs, rfl⟩ := hys
      have hmin : c < min (g x) (c + 1) :=
        lt_min (lt_of_not_ge fun h ↦ hyK (mem_image_of_mem f h)) (by linarith)
      simp only [hg', hψf x hxs] at hy
      nlinarith [(hσI (f x)).1, (hσI (f x)).2, min_le_right (g x) (c + 1)]
    · simp only [hg', image_eq_zero_of_notMem_tsupport fun h ↦ hys (hσs' h), zero_mul,
        sub_zero] at hy
      linarith
  refine ⟨g', continuous_const.sub (ContinuousOn.continuous_of_tsupport_subset ?_ hs'
      (tsupport_mul_subset_left.trans hσs')), Set.ext fun y ↦ ⟨?_, hg'le y⟩, hg'K, ?_⟩
  · exact hσs.continuous.continuousOn.mul (continuousOn_const.sub (continuous_min.comp_continuousOn
      ((hg.comp_continuousOn hψc).prodMk continuousOn_const)))
  · rintro ⟨x, hx, rfl⟩
    exact (hg'K x hx).le.trans hx
  · intro x hx
    have hxs := hKs hx.le
    have hgψ : ContinuousAt (g ∘ ψ) (f x) :=
      hg.continuousAt.comp (hψc.continuousAt (hs'.mem_nhds (mem_image_of_mem f hxs)))
    have hlt : (g ∘ ψ) (f x) < c + 1 := by simp [hψf x hxs, hx]
    filter_upwards [hσ1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem f hx.le)),
      hgψ.eventually (gt_mem_nhds hlt)] with y hσy hlt'
    rw [comp_apply] at hlt' ⊢
    simp only [hg', hσy, one_mul, min_eq_left hlt'.le]
    ring

end Sublevel

namespace IsLocalDiffeomorph

/-- An injective local diffeomorphism is a diffeomorphism onto its image, the open subset
`IsLocalDiffeomorph.image` with the charts Mathlib restricts to it. The inverse is smooth because
it agrees near each image point with a local smooth inverse. -/
def diffeomorphOfInjective (hf : IsLocalDiffeomorph I J n f) (hinj : Injective f) :
    M ≃ₘ^n⟮I, J⟯ hf.image where
  toEquiv := Equiv.ofInjective f hinj
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 hf.contMDiff
  contMDiff_invFun := by
    rintro ⟨_, x, rfl⟩
    let h := hf x
    refine (contMDiffAt_subtype_iff.2 h.contMDiffAt_localInverse).congr_of_eventuallyEq ?_
    filter_upwards [(h.localInverse_open_source.preimage continuous_subtypeVal).mem_nhds
      h.localInverse_mem_source] with y hy
    exact hinj ((Equiv.apply_ofInjective_symm hinj y).trans (h.localInverse_right_inv hy).symm)

variable (hf : IsLocalDiffeomorph I J n f) (hinj : Injective f)

/-- The diffeomorphism onto the image evaluates as the local diffeomorphism. -/
@[simp]
theorem coe_diffeomorphOfInjective_apply (x : M) : (hf.diffeomorphOfInjective hinj x : N) = f x :=
  (rfl)

/-- The local diffeomorphism undoes the inverse of the diffeomorphism onto its image.

Not `@[simp]`: its left-hand side has the variable head `f`. -/
theorem apply_diffeomorphOfInjective_symm (y : hf.image) :
    f ((hf.diffeomorphOfInjective hinj).symm y) = y :=
  Equiv.apply_ofInjective_symm hinj y

/-- The open image is a specified open subset when its carrier equals the range. -/
theorem image_eq_of_range_eq {U : TopologicalSpace.Opens N} (hrange : range f = U) :
    hf.image = U :=
  TopologicalSpace.Opens.ext (hf.image_coe.trans hrange)

/-- An injective local diffeomorphism is a diffeomorphism onto any specified open subset
equal to its range. -/
def diffeomorphOfInjectiveOfRangeEq {U : TopologicalSpace.Opens N} (hrange : range f = U) :
    M ≃ₘ^n⟮I, J⟯ U :=
  (hf.diffeomorphOfInjective hinj).trans
    ((Diffeomorph.refl J N n).subtype fun _ ↦ by
      rw [hf.image_eq_of_range_eq hrange, Diffeomorph.coe_refl, id_eq])

/-- The diffeomorphism onto a specified open range evaluates as the original map. -/
@[simp]
theorem diffeomorphOfInjectiveOfRangeEq_apply_coe
    {U : TopologicalSpace.Opens N}
    (hrange : range f = U) (x : M) :
    (hf.diffeomorphOfInjectiveOfRangeEq hinj hrange x : N) = f x := by
  simp [diffeomorphOfInjectiveOfRangeEq, Diffeomorph.subtype_apply_coe]

/-- The original map undoes the inverse of the diffeomorphism onto its specified open range.

Not `@[simp]`: its left-hand side has the variable head `f`. -/
theorem apply_diffeomorphOfInjectiveOfRangeEq_symm {U : TopologicalSpace.Opens N}
    (hrange : range f = U) (y : U) :
    f ((hf.diffeomorphOfInjectiveOfRangeEq hinj hrange).symm y) = y := by
  rw [← hf.diffeomorphOfInjectiveOfRangeEq_apply_coe hinj hrange]
  exact congrArg Subtype.val ((hf.diffeomorphOfInjectiveOfRangeEq hinj hrange).apply_symm_apply y)

end IsLocalDiffeomorph
