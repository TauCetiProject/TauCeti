/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap.Multilinear
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The induced connection on a bundle of continuous alternating maps

Let `V` and `W` be vector bundles over a manifold `M`, with `V` of finite rank, and `ι` a finite
index type. Connections `∇` on `V` and `W` induce a connection on the bundle `⋀^ι(V, W)` with
fibres the continuous alternating maps `V x [⋀^ι]→L[𝕜] W x`
(`CovariantDerivative.continuousAlternatingMap`), by the same evaluation rule as on multilinear
maps,

`(∇_v A)(s₁, …, sₖ) = ∇_v (A(s₁, …, sₖ)) - ∑ᵢ A(s₁, …, ∇_v sᵢ, …, sₖ)`

(`CovariantDerivative.continuousAlternatingMap_apply`). These are the connections on exterior
forms: `⋀^ι(V, W)` is the bundle of `W`-valued alternating forms on `V`, so for `V = TM` and `W` the
trivial line it is the bundle of differential forms of degree `card ι`, and in top degree
`n = dim M` it is the canonical bundle of `M` (`TauCeti.CanonicalBundle`). The evaluation rule is
the pairing rule of these connections with `V` and `W`, and it determines the induced connection on
differentiable sections (`CovariantDerivative.continuousAlternatingMap_eq_of_apply`).

The connection is the restriction of the connection induced on the bundle of all continuous
multilinear maps (`CovariantDerivative.continuousMultilinearMap`): forgetting that the values are
alternating carries the one to the other
(`CovariantDerivative.toContinuousMultilinearMap_continuousAlternatingMap_apply`). Changing the
connections on `V` and `W` changes the induced connection by their difference tensors
(`CovariantDerivative.continuousAlternatingMap_apply_sub_continuousAlternatingMap_apply`). Over a
smooth real manifold, smooth connections on `V` and `W` induce a smooth connection
(`CovariantDerivative.contMDiff_continuousAlternatingMap` and the `ContMDiffCovariantDerivative`
instance).

## Main definitions

* `covV.continuousAlternatingMap ι covW`: the connection induced on the bundle of continuous
  alternating maps `(V x)^ι → W x` by connections `covV` on `V` and `covW` on `W`.

## Main results

* `CovariantDerivative.continuousAlternatingMap_apply`,
  `CovariantDerivative.continuousAlternatingMap_apply_vecCons`: the evaluation rule.
* `CovariantDerivative.covariantDerivative_continuousAlternatingMap_apply`: the Leibniz rule
  `∇_v (A(s₁, …, sₖ)) = (∇_v A)(s₁, …, sₖ) + ∑ᵢ A(s₁, …, ∇_v sᵢ, …, sₖ)`.
* `CovariantDerivative.continuousAlternatingMap_eq_of_apply`: uniqueness.
* `CovariantDerivative.toContinuousMultilinearMap_continuousAlternatingMap_apply`: comparison with
  the connection on multilinear maps.
* `CovariantDerivative.continuousAlternatingMap_apply_sub_continuousAlternatingMap_apply`:
  dependence on the connections through their difference tensors.
* `CovariantDerivative.contMDiff_continuousAlternatingMap`: the covariant derivative of a smooth
  section is a smooth section of `Hom(TM, ⋀^ι(V, W))`.
* `CovariantDerivative.continuousAlternatingMap_apply_update_apply`: if `A` intertwines parallel
  endomorphisms `J_V` of `V` and `J_W` of `W` in every slot near `x`, so does `∇_v A` at `x`.

## Implementation notes

The multilinear connection preserves alternating sections: if `sᵢ = sⱼ` for some `i ≠ j`, the first
term of the evaluation rule differentiates the zero section, the terms that keep both `sᵢ` and `sⱼ`
vanish, and the two remaining terms cancel by antisymmetry of `A x`. So the multilinear covariant
derivative of an alternating section lifts to the alternating maps
(`ContinuousAlternatingMap.liftCLM`). Smoothness is transferred through the comparison of the two
bundles in `TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap.Multilinear`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, GTM 176, Springer, 2018,
  Chapter 4 (induced connections on tensor bundles).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Chapter III
  (connections induced on tensor and exterior bundles).
-/

public section

noncomputable section

open Bundle FiberBundle Function
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  {ι : Type*} [Fintype ι]
  (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)

/-- **The multilinear connection preserves alternating sections.** For a differentiable section `A`
of the bundle of continuous alternating maps, the covariant derivative of `A` as a section of the
bundle of continuous multilinear maps vanishes on families with two equal entries. -/
private theorem continuousMultilinearMap_apply_eq_zero_of_eq
    {A : Π x : M, V x [⋀^ι]→L[𝕜] W x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x)
    (v : TangentSpace I x) (u : ι → V x) {i j : ι} (huij : u i = u j) (hij : i ≠ j) :
    covV.continuousMultilinearMap ι covW (fun y ↦ (A y).toContinuousMultilinearMap) x v u = 0 := by
  classical
  rw [continuousMultilinearMap_apply_eq_extend covV covW hA.toContinuousMultilinearMap_bundle]
  -- The extensions of `u i = u j` agree, so `A` vanishes on the extended family everywhere.
  have hzero : (fun y ↦ (A y).toContinuousMultilinearMap
      (fun k ↦ FiberBundle.extend F (u k) y)) = 0 := by
    funext y
    exact (A y).map_eq_zero_of_eq _ (by simp only [huij]) hij
  -- The terms of the sum keeping both slots `i` and `j` vanish, and the remaining two cancel.
  set w := covV (FiberBundle.extend F (u i)) x v
  have hw : covV (FiberBundle.extend F (u j)) x v = w := by rw [← huij]
  have hsum : ∑ k, (A x).toContinuousMultilinearMap
      (update u k (covV (FiberBundle.extend F (u k)) x v)) = 0 := by
    -- Swapping the slots `i` and `j` of `update u i w` gives `update u j w`, since `u i = u j`.
    have hswap : update u i w ∘ Equiv.swap i j = update u j w := by
      funext k
      rcases eq_or_ne k i with rfl | hki
      · simp [Equiv.swap_apply_left, hij.symm, update_of_ne hij, huij]
      · rcases eq_or_ne k j with rfl | hkj
        · simp [Equiv.swap_apply_right]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
    simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
    rw [Fintype.sum_eq_add i j hij fun k ⟨hki, hkj⟩ ↦ (A x).map_eq_zero_of_eq _
      (by simp only [update_of_ne hki.symm, update_of_ne hkj.symm, huij]) hij, hw,
      ← hswap, ← (A x).coe_toAlternatingMap,
      (A x).toAlternatingMap.map_swap _ hij, add_neg_cancel]
  rw [hzero, covW.zero, hsum]
  simp

open scoped Classical in
/-- The value at `x` of the induced connection on a section `A`: the covariant derivative of `A`
as a section of the bundle of continuous multilinear maps, whose values are alternating, or zero
where `A` is not differentiable. -/
private def alternatingValue (A : Π x : M, V x [⋀^ι]→L[𝕜] W x) (x : M) :
    TangentSpace I x →L[𝕜] (V x [⋀^ι]→L[𝕜] W x) :=
  if hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x then
    ContinuousAlternatingMap.liftCLM
      (covV.continuousMultilinearMap ι covW (fun y ↦ (A y).toContinuousMultilinearMap) x)
      fun v _ _ _ huij hij ↦
        continuousMultilinearMap_apply_eq_zero_of_eq covV covW hA v _ huij hij
  else 0

private theorem alternatingValue_apply_apply
    {A : Π x : M, V x [⋀^ι]→L[𝕜] W x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x)
    (v : TangentSpace I x) (u : ι → V x) :
    alternatingValue covV covW A x v u =
      covV.continuousMultilinearMap ι covW (fun y ↦ (A y).toContinuousMultilinearMap) x v u := by
  simp [alternatingValue, hA, ContinuousAlternatingMap.liftCLM_apply]

variable (ι) in
/-- **The connection induced on the bundle of continuous alternating maps** `(V x)^ι → W x` by
connections on `V` and `W`. It is characterized on differentiable inputs by the evaluation rule
`(∇_v A)(s₁, …, sₖ) = ∇_v (A(s₁, …, sₖ)) - ∑ᵢ A(s₁, …, ∇_v sᵢ, …, sₖ)`
(`CovariantDerivative.continuousAlternatingMap_apply`). -/
def continuousAlternatingMap :
    CovariantDerivative I (F [⋀^ι]→L[𝕜] G) (fun x ↦ V x [⋀^ι]→L[𝕜] W x) where
  toFun := alternatingValue covV covW
  isCovariantDerivativeOnUniv := {
    add := by
      intro A B x hA hB _
      have hAB := mdifferentiableAt_add_section hA hB
      have h := (covV.continuousMultilinearMap ι covW).isCovariantDerivativeOnUniv.add
        hA.toContinuousMultilinearMap_bundle hB.toContinuousMultilinearMap_bundle
      ext v u
      simp only [add_apply]
      rw [alternatingValue_apply_apply covV covW hAB, alternatingValue_apply_apply covV covW hA,
        alternatingValue_apply_apply covV covW hB]
      exact congr($h v u)
    leibniz := by
      intro A f x hA hf _
      have hfA := hf.smul_section hA
      have h := (covV.continuousMultilinearMap ι covW).isCovariantDerivativeOnUniv.leibniz
        hA.toContinuousMultilinearMap_bundle hf
      ext v u
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      rw [alternatingValue_apply_apply covV covW hfA, alternatingValue_apply_apply covV covW hA]
      exact congr($h v u) }

/-- **Comparison with the connection on multilinear maps.** For a differentiable section `A` of the
bundle of continuous alternating maps, forgetting that `∇_v A` is alternating gives the covariant
derivative of `A` as a section of the bundle of continuous multilinear maps. -/
theorem toContinuousMultilinearMap_continuousAlternatingMap_apply
    {A : Π x : M, V x [⋀^ι]→L[𝕜] W x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x)
    (v : TangentSpace I x) :
    (covV.continuousAlternatingMap ι covW A x v).toContinuousMultilinearMap =
      covV.continuousMultilinearMap ι covW (fun y ↦ (A y).toContinuousMultilinearMap) x v := by
  ext u
  exact alternatingValue_apply_apply covV covW hA v u

/-- The induced connection agrees, on the values of a differentiable section, with the connection
on multilinear maps. -/
private theorem continuousAlternatingMap_apply_apply_eq
    {A : Π x : M, V x [⋀^ι]→L[𝕜] W x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x)
    (v : TangentSpace I x) (u : ι → V x) :
    covV.continuousAlternatingMap ι covW A x v u =
      covV.continuousMultilinearMap ι covW (fun y ↦ (A y).toContinuousMultilinearMap) x v u :=
  alternatingValue_apply_apply covV covW hA v u

/-- **The evaluation rule of the induced connection.** For a differentiable section `A` of the
bundle of continuous alternating maps and differentiable sections `sᵢ` of `V`,
`(∇_v A)(s₁, …, sₖ) = ∇_v (A(s₁, …, sₖ)) - ∑ᵢ A(s₁, …, ∇_v sᵢ, …, sₖ)`. -/
theorem continuousAlternatingMap_apply [DecidableEq ι]
    {A : Π x : M, V x [⋀^ι]→L[𝕜] W x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x)
    {s : ι → Π x : M, V x} (hs : ∀ i, MDiffAt (T% (s i)) x)
    (v : TangentSpace I x) :
    covV.continuousAlternatingMap ι covW A x v (fun i ↦ s i x) =
      covW (fun y ↦ A y (fun i ↦ s i y)) x v -
        ∑ i, A x (update (fun j ↦ s j x) i (covV (s i) x v)) := by
  rw [continuousAlternatingMap_apply_apply_eq covV covW hA]
  exact continuousMultilinearMap_apply covV covW hA.toContinuousMultilinearMap_bundle hs v

/-- **Leibniz rule for an alternating map applied to sections.** For a differentiable section `A`
of the bundle of continuous alternating maps and differentiable sections `sᵢ` of `V`,
`∇_v (A(s₁, …, sₖ)) = (∇_v A)(s₁, …, sₖ) + ∑ᵢ A(s₁, …, ∇_v sᵢ, …, sₖ)`. -/
theorem covariantDerivative_continuousAlternatingMap_apply [DecidableEq ι]
    {A : Π x : M, V x [⋀^ι]→L[𝕜] W x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x)
    {s : ι → Π x : M, V x} (hs : ∀ i, MDiffAt (T% (s i)) x)
    (v : TangentSpace I x) :
    covW (fun y ↦ A y (fun i ↦ s i y)) x v =
      covV.continuousAlternatingMap ι covW A x v (fun i ↦ s i x) +
        ∑ i, A x (update (fun j ↦ s j x) i (covV (s i) x v)) := by
  rw [continuousAlternatingMap_apply covV covW hA hs v, sub_add_cancel]

/-- **The evaluation rule on a family `(s₀, s₁, …, sₖ)`**, written with `Matrix.vecCons`:
`(∇_v A)(s₀, s) = ∇_v (A(s₀, s)) - A(∇_v s₀, s) - ∑ᵢ A(s₀, s₁, …, ∇_v sᵢ, …, sₖ)`. -/
theorem continuousAlternatingMap_apply_vecCons {n : ℕ}
    {A : Π x : M, V x [⋀^Fin (n + 1)]→L[𝕜] W x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^Fin (n + 1)]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^Fin (n + 1)]→L[𝕜] G)
        (E := fun z ↦ V z [⋀^Fin (n + 1)]→L[𝕜] W z) y (A y)) x)
    {s₀ : Π x : M, V x} {s : Fin n → Π x : M, V x} (hs₀ : MDiffAt (T% s₀) x)
    (hs : ∀ i, MDiffAt (T% (s i)) x) (v : TangentSpace I x) :
    covV.continuousAlternatingMap (Fin (n + 1)) covW A x v
        (Matrix.vecCons (s₀ x) fun i ↦ s i x) =
      covW (fun y ↦ A y (Matrix.vecCons (s₀ y) fun i ↦ s i y)) x v -
        A x (Matrix.vecCons (covV s₀ x v) fun i ↦ s i x) -
        ∑ i, A x (Matrix.vecCons (s₀ x) (update (fun j ↦ s j x) i (covV (s i) x v))) := by
  have htuple (y : M) : (fun i ↦ Matrix.vecCons s₀ s i y) =
      Matrix.vecCons (s₀ y) fun i ↦ s i y := by
    funext i
    cases i using Fin.cases <;> simp
  have h := continuousAlternatingMap_apply covV covW hA (s := Matrix.vecCons s₀ s)
    (fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa using hs₀
      | succ i => simpa using hs i) v
  rw [htuple, Fin.sum_univ_succ] at h
  simp only [htuple, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  simp only [Matrix.vecCons, Fin.update_cons_zero, Fin.cons_update] at h ⊢
  rw [h, sub_sub]

/-- Evaluate the induced connection on fibre vectors through their local extensions. -/
theorem continuousAlternatingMap_apply_eq_extend [DecidableEq ι]
    {A : Π x : M, V x [⋀^ι]→L[𝕜] W x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x)
    (v : TangentSpace I x) (u : ι → V x) :
    covV.continuousAlternatingMap ι covW A x v u =
      covW (fun y ↦ A y (fun i ↦ FiberBundle.extend F (u i) y)) x v -
        ∑ i, A x (update u i (covV (FiberBundle.extend F (u i)) x v)) := by
  simpa using continuousAlternatingMap_apply covV covW hA
    (s := fun i ↦ FiberBundle.extend F (u i)) (fun i ↦ mdifferentiableAt_extend ..) v

/-- At a nondifferentiable section the induced connection uses the zero extension. -/
@[simp] theorem continuousAlternatingMap_eq_zero_of_not_mdifferentiableAt
    {A : Π x : M, V x [⋀^ι]→L[𝕜] W x} {x : M}
    (hA : ¬ MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x) :
    covV.continuousAlternatingMap ι covW A x = 0 := by
  simp [continuousAlternatingMap, alternatingValue, hA]

/-- The evaluation rule uniquely determines the covariant derivative of a differentiable section
of the bundle of continuous alternating maps at a point. -/
theorem continuousAlternatingMap_eq_of_apply [DecidableEq ι]
    {A : Π x : M, V x [⋀^ι]→L[𝕜] W x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x)
    (D : TangentSpace I x →L[𝕜] (V x [⋀^ι]→L[𝕜] W x))
    (hD : ∀ s : ι → Π x : M, V x, (∀ i, MDiffAt (T% (s i)) x) → ∀ v : TangentSpace I x,
      D v (fun i ↦ s i x) = covW (fun y ↦ A y (fun i ↦ s i y)) x v -
        ∑ i, A x (update (fun j ↦ s j x) i (covV (s i) x v))) :
    D = covV.continuousAlternatingMap ι covW A x := by
  ext v u
  have hs : ∀ i, MDiffAt (T% (FiberBundle.extend F (u i))) x := fun i ↦
    mdifferentiableAt_extend ..
  simpa using (hD _ hs v).trans (continuousAlternatingMap_apply covV covW hA hs v).symm

section Difference

variable [FiniteDimensional 𝕜 G] [ContMDiffVectorBundle 1 G W I]

/-- **Changing the connections changes the induced connection by the difference tensors.** For a
differentiable section `A`, replacing `covV` and `covW` by `covV'` and `covW'` changes
`(∇_v A)(u₁, …, uₖ)` by `Δ_W(A(u₁, …, uₖ), v) - ∑ᵢ A(u₁, …, Δ_V(uᵢ, v), …, uₖ)`, where `Δ_V` and
`Δ_W` are the difference tensors `CovariantDerivative.difference` of the two pairs of
connections. -/
theorem continuousAlternatingMap_apply_sub_continuousAlternatingMap_apply [DecidableEq ι]
    (covV' : CovariantDerivative I F V) (covW' : CovariantDerivative I G W)
    {A : Π x : M, V x [⋀^ι]→L[𝕜] W x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x)
    (v : TangentSpace I x) (u : ι → V x) :
    covV.continuousAlternatingMap ι covW A x v u -
        covV'.continuousAlternatingMap ι covW' A x v u =
      covW.difference covW' x (A x u) v -
        ∑ i, A x (update u i (covV.difference covV' x (u i) v)) := by
  rw [continuousAlternatingMap_apply_apply_eq covV covW hA,
    continuousAlternatingMap_apply_apply_eq covV' covW' hA]
  exact continuousMultilinearMap_apply_sub_continuousMultilinearMap_apply covV covW covV' covW'
    hA.toContinuousMultilinearMap_bundle v u

end Difference

/-- **The induced connection on alternating maps preserves intertwining sections.** Let `J_V` and
`J_W` be endomorphisms of `V` and `W` that commute with the connections at `x`, with `J_V`
differentiable at `x`. If a section `A` of the bundle of continuous alternating maps,
differentiable at `x`, satisfies `A(u₁, …, J_V uᵢ, …, uₖ) = J_W A(u₁, …, uₖ)` in every slot near
`x`, then so does its covariant derivative `∇_v A` at `x`. -/
theorem continuousAlternatingMap_apply_update_apply [DecidableEq ι]
    {JV : Π x : M, V x →L[𝕜] V x} {JW : Π x : M, W x →L[𝕜] W x}
    {A : Π x : M, V x [⋀^ι]→L[𝕜] W x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(𝕜, F [⋀^ι]→L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[𝕜] G) (E := fun z ↦ V z [⋀^ι]→L[𝕜] W z) y (A y)) x)
    (hJV : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] F)
      (E := fun z ↦ V z →L[𝕜] V z) y (JV y)) x)
    (hcovV : ∀ {s : Π x : M, V x}, MDiffAt (T% s) x → ∀ v : TangentSpace I x,
      covV (fun y ↦ JV y (s y)) x v = JV x (covV s x v))
    (hcovW : ∀ {t : Π x : M, W x}, MDiffAt (T% t) x → ∀ v : TangentSpace I x,
      covW (fun y ↦ JW y (t y)) x v = JW x (covW t x v))
    (hAJ : ∀ᶠ y in 𝓝 x, ∀ (u : ι → V y) (i : ι), A y (update u i (JV y (u i))) = JW y (A y u))
    (v : TangentSpace I x) (u : ι → V x) (i : ι) :
    covV.continuousAlternatingMap ι covW A x v (update u i (JV x (u i))) =
      JW x (covV.continuousAlternatingMap ι covW A x v u) := by
  have h := toContinuousMultilinearMap_continuousAlternatingMap_apply covV covW hA v
  have key := continuousMultilinearMap_apply_update_apply covV covW
    (A := fun y ↦ (A y).toContinuousMultilinearMap) hA.toContinuousMultilinearMap_bundle hJV
    hcovV hcovW (by simpa using hAJ) v u i
  rw [← h] at key
  simpa using key

end General

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I]
  {ι : Type*} [Fintype ι]
  (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)
  [ContMDiffCovariantDerivative covV ∞] [ContMDiffCovariantDerivative covW ∞]

/-- **The covariant derivative of a smooth section of the bundle of continuous alternating maps is
smooth**, as a section of `Hom(TM, ⋀^ι(V, W))`. Smoothness of the connections on `V` and `W`
suffices. -/
theorem contMDiff_continuousAlternatingMap
    {A : Π x : M, V x [⋀^ι]→L[ℝ] W x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F [⋀^ι]→L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F [⋀^ι]→L[ℝ] G) (E := fun z ↦ V z [⋀^ι]→L[ℝ] W z) x (A x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F [⋀^ι]→L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F [⋀^ι]→L[ℝ] G)
        (E := fun y ↦ TangentSpace I y →L[ℝ] (V y [⋀^ι]→L[ℝ] W y))
        x (covV.continuousAlternatingMap ι covW A x)) := by
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2
  intro X hX x
  -- The multilinear image of `y ↦ ∇_{X y} A` is the covariant derivative of `A` as a multilinear
  -- section, which is smooth.
  have hA' : ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : ι ↦ F) G)) ∞
      (fun y ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F) G)
        (E := fun z ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V z) (W z)) y
        (A y).toContinuousMultilinearMap) := fun y ↦ (hA y).toContinuousMultilinearMap_bundle
  have hM := (contMDiff_continuousMultilinearMap covV covW hA').clm_bundle_apply hX
  refine (TauCeti.contMDiffAt_toContinuousMultilinearMap_bundle_iff
    (by exact_mod_cast (Fintype.card ι).factorial_ne_zero)).1 ((hM x).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_))
  exact congrArg (TotalSpace.mk' _ y) (toContinuousMultilinearMap_continuousAlternatingMap_apply
    covV covW ((hA y).mdifferentiableAt (by simp)) (X y))

/-- Smooth connections induce a smooth connection on the bundle of continuous alternating maps. -/
instance : ContMDiffCovariantDerivative (covV.continuousAlternatingMap ι covW) ∞ where
  contMDiff.contMDiff {A} hA := by
    rw [contMDiffOn_univ] at hA ⊢
    exact contMDiff_continuousAlternatingMap covV covW (by simpa using hA)

end Smooth

end CovariantDerivative
