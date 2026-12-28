/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LinearSlice
public import TauCeti.Geometry.Manifold.Morse.Boundary.TrajectoryOrientation
public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.Orientation.Cover.Basic
import TauCeti.Geometry.Manifold.Orientation.Cover.Chart
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The orientations of the spaces of unparametrized Morse trajectories

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale
pseudo-gradient adapted to `f`, and `p ≠ q` critical points. The space of unparametrized
trajectories from `p` to `q` is the level slice `S = W^u(p) ∩ W^s(q) ∩ {f = c}` for any value `c`
between `f q` and `f p`, a manifold of dimension `ind p - ind q - 1` (in the namespace
`TauCeti.IsAdaptedPseudoGradient`,
`IsMorseSmale.exists_unstableSet_inter_stableSet_level_isManifold`).
Orientations `op` and `oq` of the unstable manifolds of `p` and `q`, given in Morse charts `φp` and
`φq` in which `X` is linear, orient its tangent space at every point `y`, by the convention
`T W^u(p) = T S ⊕ ℝ (-X) ⊕ T W^u(q)`: the kernel of the comparison map `C_y : Vp → ℝ × Vq` is
oriented by `TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`. This file shows that these
pointwise orientations form an orientation of the manifold `S`, in every index difference.

* **The kernel is the tangent space of the slice.** The unstable frame `Fp` of `W^u(p)` carries the
  kernel of `C_y` onto the tangent space of `S` at `y`
  (`TauCeti.IsAdaptedPseudoGradient.mem_span_mtangentConeAt_level_iff`).
* **The slice as a manifold.** Give `S` the manifold structure of a family `e` of smooth charts of
  `M` flattening it onto `F × {0}` (`TauCeti.linearSliceChartedSpace`), for a model `F` of dimension
  `ind p - ind q - 1`. Such charts exist under the Morse–Smale condition
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_linearSliceCharts_level`). The derivative
  `D_y` of the inclusion of `S` is then injective
  (`TauCeti.injective_mfderiv_subtypeVal_linearSliceChartedSpace`) with the tangent space of `S` as
  range, so there is a unique isomorphism `G_y` from the kernel of `C_y` onto the tangent space
  `T_y S` with `D_y (G_y v) = Fp v`
  (`TauCeti.IsAdaptedPseudoGradient.exists_linearEquiv_ker_trajectoryComparison_levelSlice`). It
  carries the orientation of the kernel to an orientation of `T_y S`
  (`TauCeti.IsAdaptedPseudoGradient.levelSliceTangentOrientation`).
* **Local constancy.** Let `A_y : Vp → F` be continuous linear maps varying continuously with the
  point `y` of `W^u(p) ∩ W^s(q)`. Where `A_y` restricts to an isomorphism of the kernel of `C_y`
  onto `F`, the orientation of the kernel carried to `F` by `A_y` is locally constant
  (`TauCeti.IsAdaptedPseudoGradient.eventually_map_trajectorySpaceOrientation_eq`): the maps
  `(A_y, C_y) : Vp → F × (ℝ × Vq)` are isomorphisms near such a point, so their inverses vary
  continuously and carry a basis of `F` to bases of the kernels converging to a basis of the
  kernel there. In the chart of the structure at `y₀`, which reads the tangential coordinate `g` of
  the ambient chart `e y₀` (`TauCeti.mfderiv_linearSliceChart`), the tangent orientation at `y`
  becomes the orientation of the kernel carried to `F` by `dg_y ∘ Fp`, which varies continuously
  (`TauCeti.IsAdaptedPseudoGradient.continuousWithinAt_mvfderiv_comp_unstableFrame`). So the
  tangent orientations form a continuous section of the orientation double cover of `S`
  (`TauCeti.IsAdaptedPseudoGradient.continuous_mk_levelSliceTangentOrientation`).
* **The orientation.** Hence `S` carries an orientation
  (`TauCeti.IsAdaptedPseudoGradient.levelSliceOrientation`) whose tangent orientation at `y` is
  characterized by its positive bases: a basis `b` of `T_y S` is positive exactly when the basis
  `b'` of the kernel of `C_y` with `Fp (b' i) = D_y (b i)` is positive for the orientation of the
  space of trajectories
  (`TauCeti.IsAdaptedPseudoGradient.orientationAt_levelSliceOrientation_eq_iff`). It reverses when
  either of `op` and `oq` does. It is indexed by `Fin (finrank ℝ F)`. This file does not turn it
  into a homological orientation: `TauCeti.Manifold.Orientation.toHomologicalOrientation` needs
  the index reindexed along `finrank ℝ F = n + 1`, so positive dimension, and the slice and its
  model `F` in one universe, which this file does not assume.

These are the orientations of the spaces of trajectories of Barraud, Damian, Humilière and Oancea
(§5.2), in every index difference. Integral representing chain systems of the trajectory spaces
take homological orientations of these spaces as input
(`TauCeti.TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `levelSliceTangentOrientation`: the orientation of the tangent space of the level slice at a
  point.
* `levelSliceOrientation`: the orientation of the level slice.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `mem_span_mtangentConeAt_level_iff`: the unstable frame carries the kernel of the comparison map
  onto the tangent space of the level slice.
* `exists_linearEquiv_ker_trajectoryComparison_levelSlice`: the kernel of the comparison map is
  identified with the tangent space of the slice, compatibly with the unstable frame.
* `continuous_mk_levelSliceTangentOrientation`: the tangent orientations of the slice vary
  continuously.
* `orientationAt_levelSliceOrientation_eq_iff`: the positive bases of the oriented slice.
* `levelSliceOrientation_neg_left`, `levelSliceOrientation_neg_right`: reversing an orientation of
  an unstable manifold reverses the orientation of the slice.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations of the
  trajectory spaces).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (orientations of the spaces of trajectories).
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {p q : M}
  {φp : MorseChart E f p} {φq : MorseChart E f q} {c : ℝ}
  (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφp hφq

/-! ### The tangent space of the level slice -/

/-- **The tangent space of the level slice is the image of the kernel of the comparison map.** At a
point `y` of the level slice `W^u(p) ∩ W^s(q) ∩ {f = c}`, a vector of the model space is tangent to
the slice exactly when it is the unstable frame `Fp v` of a vector `v` of the kernel of the
comparison map `C_y : Vp → ℝ × Vq`. -/
theorem mem_span_mtangentConeAt_level_iff (hMS : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hpq : p ≠ q) {y : M}
    (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}) (w : E) :
    w ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        (hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}) y) ↔
      ∃ v ∈ LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap,
        hX.unstableFrame φp y v = w := by
  have htr := hMS.span_mtangentConeAt_sup_eq_top hy.1
  rw [hX.span_mtangentConeAt_unstableSet_inter_stableSet_level hf hpq hy.1 htr hy.2,
    ← hX.span_mtangentConeAt_unstableSet_inter_stableSet hX hf hy.1 htr]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have h₁ : w ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet p) y) :=
      Submodule.span_mono (mtangentConeAt_mono inter_subset_left y) hw.1
    rw [← SetLike.mem_coe, ← range_unstableFrame hφp hf hy.1.1] at h₁
    obtain ⟨v, rfl⟩ := h₁
    exact ⟨v, (mem_ker_trajectoryComparison_iff hφp hφq hMS hf hy.1 v).2 hw, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (mem_ker_trajectoryComparison_iff hφp hφq hMS hf hy.1 v).1 hv

/-! ### The level slice as a manifold -/

section LinearSlice

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  {e : ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}) →
    OpenPartialHomeomorph M (F × N)}
  {he : ∀ x, IsSliceChart (e x) ((univ : Set F) ×ˢ ({0} : Set N))
    (hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c})}
  {hcover : ∀ x, (x : M) ∈ (e x).source}

omit hφp hφq [FiniteDimensional ℝ F] in
/-- On the level slice with a linear-slice structure modelled on a space of the dimension of the
slice, every tangent vector of the slice is the derivative of the inclusion of a tangent vector of
the structure. -/
theorem exists_mfderiv_subtypeVal_levelSlice_eq
    (hs : ∀ x, ∀ z ∈ (e x).source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F × N) 1 (e x) z)
    (hi : ∀ x, ∀ z ∈ (e x).target, ContMDiffAt 𝓘(ℝ, F × N) 𝓘(ℝ, E) 1 (e x).symm z)
    (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (hpq : p ≠ q)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p =
      Module.finrank ℝ F + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))
    (y : ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c})) {w : E}
    (hw : w ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      (hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}) y)) :
    letI := linearSliceChartedSpace e he hcover
    ∃ u, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Subtype.val y u = w := by
  let := linearSliceChartedSpace e he hcover
  have hval := contMDiff_subtypeVal_linearSliceChartedSpace e he hi hcover (n := 1)
  have hle :=
    ((hval y).mdifferentiableAt one_ne_zero).hasMFDerivAt.range_le_span_mtangentConeAt_range
  rw [Subtype.range_coe] at hle
  -- The derivative of the inclusion, read in the model space `E` of the tangent space of `M`.
  let D : F →ₗ[ℝ] E := (tangentSpaceCastModel 𝓘(ℝ, E) (y : M)).toLinearMap ∘ₗ
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Subtype.val y).toLinearMap
  have hDinj : Injective D := (tangentSpaceCastModel 𝓘(ℝ, E) (y : M)).injective.comp
    (injective_mfderiv_subtypeVal_linearSliceChartedSpace e he hs hi one_ne_zero hcover y)
  have hDle : LinearMap.range D ≤ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      (hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}) y) := by
    rintro _ ⟨u, rfl⟩
    exact hle ⟨u, rfl⟩
  have hdim :=
    hX.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex hf hpq
      y.property.1 (hMS.span_mtangentConeAt_sup_eq_top y.property.1) y.property.2
  have heq := Submodule.eq_of_le_of_finrank_eq hDle
    (by rw [LinearMap.finrank_range_of_inj hDinj]; omega)
  rw [← heq] at hw
  exact hw

/-- **The kernel of the comparison map is the tangent space of the level slice.** On the level
slice with a linear-slice structure modelled on a space `F` of dimension `ind p - 1 - ind q`, at a
point `y`, there is a linear isomorphism `G` from the kernel of the comparison map onto the tangent
space `T_y S = F` of the slice whose image under the derivative `D_y` of the inclusion is the
unstable frame: `D_y (G v) = Fp v`. -/
theorem exists_linearEquiv_ker_trajectoryComparison_levelSlice
    (hs : ∀ x, ∀ z ∈ (e x).source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F × N) 1 (e x) z)
    (hi : ∀ x, ∀ z ∈ (e x).target, ContMDiffAt 𝓘(ℝ, F × N) 𝓘(ℝ, E) 1 (e x).symm z)
    (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (hpq : p ≠ q)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p =
      Module.finrank ℝ F + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))
    (y : ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c})) :
    letI := linearSliceChartedSpace e he hcover
    ∃ G : LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, F) y,
      ∀ v, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Subtype.val y (G v) = hX.unstableFrame φp y v := by
  let := linearSliceChartedSpace e he hcover
  have hinj := injective_mfderiv_subtypeVal_linearSliceChartedSpace e he hs hi one_ne_zero hcover y
  have hmem : ∀ v : LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap,
      hX.unstableFrame φp y v ∈
        LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Subtype.val y).toLinearMap := fun v ↦
    exists_mfderiv_subtypeVal_levelSlice_eq (he := he) (hcover := hcover) hs hi hMS hf hpq hk y
      ((mem_span_mtangentConeAt_level_iff hφp hφq hMS hf hpq y.property _).2 ⟨v, v.property, rfl⟩)
  -- The unstable frame on the kernel, as a map into the range of the derivative of the inclusion.
  let ι := LinearMap.codRestrict _ ((hX.unstableFrame φp y).toLinearMap ∘ₗ
    (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap).subtype) hmem
  let ψ : LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, F) y :=
    (LinearEquiv.ofInjective _ hinj).symm.toLinearMap ∘ₗ ι
  have hψ : ∀ v, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Subtype.val y (ψ v) = hX.unstableFrame φp y v :=
    fun v ↦ congrArg Subtype.val ((LinearEquiv.ofInjective _ hinj).apply_symm_apply (ι v))
  have hψinj : Injective ψ := fun v w h ↦ Subtype.ext
    (injective_unstableFrame_of_mem hφp hf y.property.1.1 (by rw [← hψ, ← hψ, h]))
  have hC := surjective_trajectoryComparison hφp hφq hMS hf hpq y.property.1
  have hdim : Module.finrank ℝ (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, F) y) := finrank_ker_trajectoryComparison hC hk
  exact ⟨ψ.linearEquivOfInjective hψinj hdim, hψ⟩

variable (hs : ∀ x, ∀ z ∈ (e x).source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F × N) 1 (e x) z)
  (hi : ∀ x, ∀ z ∈ (e x).target, ContMDiffAt 𝓘(ℝ, F × N) 𝓘(ℝ, E) 1 (e x).symm z)
  (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (hpq : p ≠ q)
  (hk : manifoldMorseIndex 𝓘(ℝ, E) f p =
    Module.finrank ℝ F + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))
  (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
  (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))

variable (e he hcover) in
/-- The orientation of the tangent space `F` of the level slice at `y`: the orientation of the space
of trajectories (`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`), carried from the
kernel of the comparison map to `F` by the isomorphism whose image under the derivative of the
inclusion is the unstable frame
(`TauCeti.IsAdaptedPseudoGradient.exists_linearEquiv_ker_trajectoryComparison_levelSlice`). -/
noncomputable def levelSliceTangentOrientation
    (y : ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c})) :
    letI := linearSliceChartedSpace e he hcover
    Orientation ℝ (TangentSpace 𝓘(ℝ, F) y) (Fin (Module.finrank ℝ F)) :=
  letI := linearSliceChartedSpace e he hcover
  Orientation.map _ (exists_linearEquiv_ker_trajectoryComparison_levelSlice (he := he)
      (hcover := hcover) hφp hφq hs hi hMS hf hpq hk y).choose
    (hX.trajectorySpaceOrientation φp φq op oq hk y
      (surjective_trajectoryComparison hφp hφq hMS hf hpq y.property.1))

/-- **The tangent orientation of the level slice.** If an isomorphism `G` from the kernel of the
comparison map at `y` onto the tangent space `F` of the level slice is carried by the derivative of
the inclusion to the unstable frame, then the tangent orientation of the slice at `y` is the
orientation of the space of trajectories carried to `F` by `G`. -/
theorem levelSliceTangentOrientation_eq_map
    (y : ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}))
    (hC : Surjective (hX.trajectoryComparison φp φq y))
    (G : letI := linearSliceChartedSpace e he hcover
      LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, F) y)
    (hG : letI := linearSliceChartedSpace e he hcover
      ∀ v, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Subtype.val y (G v) = hX.unstableFrame φp y v) :
    levelSliceTangentOrientation hφp hφq e he hcover hs hi hMS hf hpq hk op oq y =
      Orientation.map _ G (hX.trajectorySpaceOrientation φp φq op oq hk y hC) := by
  let := linearSliceChartedSpace e he hcover
  have hspec := (exists_linearEquiv_ker_trajectoryComparison_levelSlice (he := he)
    (hcover := hcover) hφp hφq hs hi hMS hf hpq hk y).choose_spec
  have hGeq : (exists_linearEquiv_ker_trajectoryComparison_levelSlice (he := he)
      (hcover := hcover) hφp hφq hs hi hMS hf hpq hk y).choose = G :=
    LinearEquiv.ext fun v ↦ injective_mfderiv_subtypeVal_linearSliceChartedSpace e he hs hi
      one_ne_zero hcover y (by rw [hspec, hG])
  rw [levelSliceTangentOrientation, hGeq]

omit hφp hφq [FiniteDimensional ℝ F] in
/-- Read through the chart of the linear-slice structure at `y₀`, an isomorphism `G` of the kernel
of the comparison map onto the tangent space lifting the unstable frame becomes `dg_y ∘ Fp`, where
`g` is the tangential coordinate of the ambient chart at `y₀`. -/
private theorem trans_apply_eq_mvfderiv_comp_unstableFrame
    (hs : ∀ x, ∀ z ∈ (e x).source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F × N) 1 (e x) z)
    (hi : ∀ x, ∀ z ∈ (e x).target, ContMDiffAt 𝓘(ℝ, F × N) 𝓘(ℝ, E) 1 (e x).symm z)
    {y₀ y : ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c})}
    (hy : (y : M) ∈ (e y₀).source)
    (L : letI := linearSliceChartedSpace e he hcover; TangentSpace 𝓘(ℝ, F) y ≃L[ℝ] F)
    (hL : letI := linearSliceChartedSpace e he hcover
      (L : TangentSpace 𝓘(ℝ, F) y →L[ℝ] F) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F y₀) y)
    (G : letI := linearSliceChartedSpace e he hcover
      LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, F) y)
    (hG : letI := linearSliceChartedSpace e he hcover
      ∀ v, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Subtype.val y (G v) = hX.unstableFrame φp y v)
    (v : LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap) :
    (G.trans L.toLinearEquiv) v =
      (mvfderiv 𝓘(ℝ, E) (fun z ↦ (e y₀ z).1) y).comp (hX.unstableFrame φp y) v := by
  let := linearSliceChartedSpace e he hcover
  rw [linearSliceChartedSpace_chartAt] at hL
  have h₁ := DFunLike.congr_fun
    (hL.trans (mfderiv_linearSliceChart e he hs hi one_ne_zero hcover y₀ y hy)) (G v)
  -- `mvfderiv` into the model space `F` is `mfderiv` read through `fromTangentSpace`.
  rw [ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply]
  exact h₁.trans (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun z ↦ (e y₀ z).1) y) (hG v))

variable (e he hcover) in
/-- **The tangent orientations of the level slice vary continuously**: as a map from the slice to
its orientation double cover, `y ↦ (y, o y)` is continuous, where `o y` is
`TauCeti.IsAdaptedPseudoGradient.levelSliceTangentOrientation`. -/
theorem continuous_mk_levelSliceTangentOrientation :
    letI := linearSliceChartedSpace e he hcover
    haveI := isManifold_linearSliceChartedSpace e he hs hi hcover
    Continuous fun y : ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}) ↦
      (⟨y, levelSliceTangentOrientation hφp hφq e he hcover hs hi hMS hf hpq hk op oq y⟩ :
        Manifold.OrientationCover 𝓘(ℝ, F)
          ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c})) := by
  let := linearSliceChartedSpace e he hcover
  have := isManifold_linearSliceChartedSpace e he hs hi hcover
  refine (Manifold.OrientationCover.continuous_mk_of_forall_exists_map_mfderiv_eq
    (S := (univ : Set ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c})))
    (fun y ↦ levelSliceTangentOrientation hφp hφq e he hcover hs hi hMS hf hpq hk op oq
      y.val)
    fun y₀ ↦ ?_).comp (continuous_id.subtype_mk fun _ ↦ mem_univ _)
  obtain ⟨y₀, -⟩ := y₀
  have hy₀e : (y₀ : M) ∈ (e y₀).source := hcover y₀
  -- The tangential coordinate `g` of the ambient chart at `y₀`, read along the unstable frame.
  have hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 (fun z ↦ (e y₀ z).1) y₀ :=
    contDiff_fst.contMDiff.contMDiffAt.comp _ (hs y₀ _ hy₀e)
  have hA : ContinuousWithinAt
      (fun z ↦ (mvfderiv 𝓘(ℝ, E) (fun z ↦ (e y₀ z).1) z).comp (hX.unstableFrame φp z))
      (hX.flow.unstableSet p ∩ hX.flow.stableSet q) y₀ :=
    (continuousWithinAt_mvfderiv_comp_unstableFrame hφp hf hg y₀.property.1.1).mono
      inter_subset_left
  obtain ⟨L₀, hL₀⟩ := isInvertible_mfderiv_chart
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, F)) (n := 1) y₀) (mem_chart_source F y₀)
  obtain ⟨G₀, hG₀⟩ := exists_linearEquiv_ker_trajectoryComparison_levelSlice (he := he)
    (hcover := hcover) hφp hφq hs hi hMS hf hpq hk y₀
  have hC₀ := surjective_trajectoryComparison hφp hφq hMS hf hpq y₀.property.1
  have hev := eventually_map_trajectorySpaceOrientation_eq hφp hφq rfl op oq hk hf y₀.property.1
    hC₀ hA
    (G₀.trans L₀.toLinearEquiv) (trans_apply_eq_mvfderiv_comp_unstableFrame hs hi hy₀e
      L₀ hL₀ G₀ hG₀)
  obtain ⟨V, hV, hVP⟩ := (eventually_nhdsWithin_iff.1 hev).exists_mem
  refine ⟨Subtype.val ⁻¹' (V ∩ (e y₀).source),
    continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (inter_mem hV ((e y₀).open_source.mem_nhds hy₀e)),
    chartAt F y₀, IsManifold.chart_mem_maximalAtlas y₀, fun y hy ↦ ?_,
    Orientation.map _ (G₀.trans L₀.toLinearEquiv)
      (hX.trajectorySpaceOrientation φp φq op oq hk y₀ hC₀), fun y hyU L hL ↦ ?_⟩
  · rw [linearSliceChartedSpace_chartAt, linearSliceChart_source]
    exact hy.2.2
  · have hC := surjective_trajectoryComparison hφp hφq hMS hf hpq y.val.property.1
    obtain ⟨G, hG⟩ := exists_linearEquiv_ker_trajectoryComparison_levelSlice (he := he)
      (hcover := hcover) hφp hφq hs hi hMS hf hpq hk y.val
    rw [levelSliceTangentOrientation_eq_map hφp hφq hs hi hMS hf hpq hk op oq y.val hC G hG]
    rw [← Orientation.map_trans]
    exact hVP y.val hyU.1 y.val.property.1 hC _
      (trans_apply_eq_mvfderiv_comp_unstableFrame hs hi hyU.2 L hL G hG)

variable (e he hcover) in
/-- **The orientation of a space of unparametrized trajectories.** Given orientations `op` and
`oq` of the unstable manifolds of `p` and `q`, the level slice `W^u(p) ∩ W^s(q) ∩ {f = c}`, with
the manifold structure of a family of linear-slice charts `e`, is oriented by the convention
`T W^u(p) = T S ⊕ ℝ (-X) ⊕ T W^u(q)`: its tangent orientation at every point is
`TauCeti.IsAdaptedPseudoGradient.levelSliceTangentOrientation`
(`TauCeti.IsAdaptedPseudoGradient.orientationAt_levelSliceOrientation`), whose positive bases are
described by `TauCeti.IsAdaptedPseudoGradient.orientationAt_levelSliceOrientation_eq_iff`. -/
noncomputable def levelSliceOrientation :
    letI := linearSliceChartedSpace e he hcover
    Manifold.Orientation 𝓘(ℝ, F) ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c})
      (Fin (Module.finrank ℝ F)) :=
  letI := linearSliceChartedSpace e he hcover
  haveI := isManifold_linearSliceChartedSpace e he hs hi hcover
  Manifold.Orientation.ofVectorBundleOrientation (Module.finBasis ℝ F).orientation
    (Fintype.card_fin _) (VectorBundleOrientation.ofContinuous _
      (continuous_mk_levelSliceTangentOrientation hφp hφq e he hcover hs hi hMS hf hpq hk op oq))

/-- The tangent orientation of the oriented level slice at `y` is
`TauCeti.IsAdaptedPseudoGradient.levelSliceTangentOrientation`. -/
@[simp]
theorem orientationAt_levelSliceOrientation
    (y : ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c})) :
    letI := linearSliceChartedSpace e he hcover
    haveI := isManifold_linearSliceChartedSpace e he hs hi hcover
    (levelSliceOrientation hφp hφq e he hcover hs hi hMS hf hpq hk op oq).orientationAt y =
      levelSliceTangentOrientation hφp hφq e he hcover hs hi hMS hf hpq hk op oq y := by
  let := linearSliceChartedSpace e he hcover
  have := isManifold_linearSliceChartedSpace e he hs hi hcover
  rw [levelSliceOrientation, Manifold.Orientation.orientationAt_ofVectorBundleOrientation,
    VectorBundleOrientation.coe_ofContinuous]

/-- **The positive bases of the oriented level slice.** Let `b` be a basis of the tangent space of
the level slice at `y`, and `b'` the basis of the kernel of the comparison map whose unstable frame
is `b` read through the derivative of the inclusion. Then `b` is positive for the orientation of the
level slice exactly when `b'` is positive for the orientation of the space of trajectories. -/
theorem orientationAt_levelSliceOrientation_eq_iff
    (y : ↥(hX.flow.unstableSet p ∩ hX.flow.stableSet q ∩ {x | f x = c}))
    (hC : Surjective (hX.trajectoryComparison φp φq y))
    (b : letI := linearSliceChartedSpace e he hcover
      Module.Basis (Fin (Module.finrank ℝ F)) ℝ (TangentSpace 𝓘(ℝ, F) y))
    (b' : Module.Basis (Fin (Module.finrank ℝ F)) ℝ
      (LinearMap.ker (hX.trajectoryComparison φp φq y).toLinearMap))
    (hb : letI := linearSliceChartedSpace e he hcover
      ∀ i, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Subtype.val y (b i) = hX.unstableFrame φp y (b' i)) :
    letI := linearSliceChartedSpace e he hcover
    haveI := isManifold_linearSliceChartedSpace e he hs hi hcover
    (levelSliceOrientation hφp hφq e he hcover hs hi hMS hf hpq hk op oq).orientationAt y =
        b.orientation ↔
      hX.trajectorySpaceOrientation φp φq op oq hk y hC = b'.orientation := by
  let := linearSliceChartedSpace e he hcover
  have := isManifold_linearSliceChartedSpace e he hs hi hcover
  -- The isomorphism of the kernel onto the tangent space sending `b'` to `b`.
  let G := b'.equiv b (Equiv.refl _)
  have hG : ∀ v, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) Subtype.val y (G v) = hX.unstableFrame φp y v := by
    intro v
    rw [← b'.sum_repr v]
    simp only [map_sum, map_smul, G, Module.Basis.equiv_apply, Equiv.refl_apply, hb,
      Submodule.coe_sum, Submodule.coe_smul]
  have hb' : b.map G.symm = b' := by
    ext i
    simp [G]
  rw [orientationAt_levelSliceOrientation, levelSliceTangentOrientation_eq_map hφp hφq hs hi hMS
    hf hpq hk op oq y hC G hG, ← Equiv.eq_symm_apply, Orientation.map_symm,
    ← Module.Basis.orientation_map, hb']

/-- Reversing the orientation of the unstable manifold of `p` reverses the orientation of the level
slice. -/
@[simp]
theorem levelSliceOrientation_neg_left :
    letI := linearSliceChartedSpace e he hcover
    levelSliceOrientation hφp hφq e he hcover hs hi hMS hf hpq hk (-op) oq =
      -levelSliceOrientation hφp hφq e he hcover hs hi hMS hf hpq hk op oq := by
  let := linearSliceChartedSpace e he hcover
  have := isManifold_linearSliceChartedSpace e he hs hi hcover
  refine Manifold.Orientation.ext fun y ↦ ?_
  rw [Manifold.Orientation.orientationAt_neg, orientationAt_levelSliceOrientation,
    orientationAt_levelSliceOrientation, levelSliceTangentOrientation,
    levelSliceTangentOrientation, trajectorySpaceOrientation_neg_left, Orientation.map_neg]

/-- Reversing the orientation of the unstable manifold of `q` reverses the orientation of the level
slice. -/
@[simp]
theorem levelSliceOrientation_neg_right :
    letI := linearSliceChartedSpace e he hcover
    levelSliceOrientation hφp hφq e he hcover hs hi hMS hf hpq hk op (-oq) =
      -levelSliceOrientation hφp hφq e he hcover hs hi hMS hf hpq hk op oq := by
  let := linearSliceChartedSpace e he hcover
  have := isManifold_linearSliceChartedSpace e he hs hi hcover
  refine Manifold.Orientation.ext fun y ↦ ?_
  rw [Manifold.Orientation.orientationAt_neg, orientationAt_levelSliceOrientation,
    orientationAt_levelSliceOrientation, levelSliceTangentOrientation,
    levelSliceTangentOrientation, trajectorySpaceOrientation_neg_right, Orientation.map_neg]

end LinearSlice

end IsAdaptedPseudoGradient
end TauCeti
