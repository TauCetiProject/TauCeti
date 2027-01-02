/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.LevelSet.Parametric.Basic
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Analysis.Fredholm.SmallPerturbation
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.NormedSpace
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Slice charts for the solution sets of a parametrized Fredholm equation

Let `f : E × Λ → F` be a `C^n` map of Banach spaces, `n ≠ 0`, whose derivative at a zero `z₀`
is `(ξ, b) ↦ D ξ + T b`, where `D` is Fredholm and `D` and `T` together are onto. Suppose that
near `z₀` the zeros of `f` are the points of a set `Z ⊆ E × Λ`, given by some other description.

* The universal solution set `Z` is flattened near `z₀` by an ambient chart onto the subspace
  `ker (D.coprod T)` (`ContinuousLinearMap.IsFredholm.exists_isSliceChart_ker_coprod`). If `Λ` is
  finite-dimensional, `Z` is near `z₀` a submanifold of dimension `index D + dim Λ`
  (`ContinuousLinearMap.IsFredholm.exists_isEmbeddedSubmanifoldAt_of_finiteDimensional`).
* For all parameters `l` outside a nowhere dense set, the solution set `{x | (x, l) ∈ Z}` of the
  equation at the parameter `l` is, near each of its points `x` with `(x, l)` close to `z₀`, a
  real `C^n` submanifold of dimension `index D`, provided `n > max (index D, 0)`
  (`ContinuousLinearMap.IsFredholm.exists_isNowhereDense_eventually_isEmbeddedSubmanifoldAt`). This
  is local parametric transversality combined with the implicit function theorem.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Appendix A.3.
-/

public section

open Filter Function Module Set
open scoped ContDiff Manifold Topology

namespace ContinuousLinearMap.IsFredholm

section RCLike

variable {𝕜 E Λ F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [CompleteSpace Λ]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {f : E × Λ → F} {D : E →L[𝕜] F} {T : Λ →L[𝕜] F} {z₀ : E × Λ} {Z : Set (E × Λ)} {n : ℕ∞ω}

/-- **The universal solution set is a submanifold.** Let `f : E × Λ → F` be `C^n`, `n ≠ 0`, near
`z₀`, with derivative `D.coprod T` there, where `D` is Fredholm and the ranges of `D` and `T` span
`F`. If near `z₀` the zeros of `f` are the points of `Z` and `Q` holds, then a `C^n` chart of
`E × Λ` around `z₀`, with `C^n` inverse and with `Q` on its source, flattens `Z` onto
`ker (D.coprod T)`. -/
theorem exists_isSliceChart_ker_coprod (hn : n ≠ 0) (hD : D.IsFredholm)
    (hf : HasFDerivAt f (D.coprod T) z₀) (hC : ∀ᶠ z in 𝓝 z₀, ContDiffAt 𝕜 n f z)
    (hDT : D.range ⊔ T.range = ⊤) {Q : E × Λ → Prop} (hQ : ∀ᶠ z in 𝓝 z₀, Q z)
    (hZ : ∀ᶠ z in 𝓝 z₀, f z = 0 ↔ z ∈ Z) :
    ∃ e : OpenPartialHomeomorph (E × Λ) (E × Λ), z₀ ∈ e.source ∧ (∀ z ∈ e.source, Q z) ∧
      ContDiffOn 𝕜 n e e.source ∧ ContDiffOn 𝕜 n e.symm e.target ∧
      TauCeti.IsSliceChart e ((D.coprod T).ker : Set (E × Λ)) Z :=
  have hsurj : Surjective (D.coprod T) := (surjective_coprod_iff _ _).2 hDT
  hf.exists_isSliceChart_ker_of_eventually hn hC (LinearMap.range_eq_top.2 hsurj)
    (hD.closedComplemented_ker_coprod hsurj) hQ hZ

omit [CompleteSpace Λ] in
/-- **The universal solution set of a finite-dimensional family.** In the setting of
`ContinuousLinearMap.IsFredholm.exists_isSliceChart_ker_coprod`, if the parameter space is
finite-dimensional then `Z` is near `z₀` a `C^n` embedded submanifold of dimension
`index D + dim Λ`. -/
theorem exists_isEmbeddedSubmanifoldAt_of_finiteDimensional [FiniteDimensional 𝕜 Λ] (hn : n ≠ 0)
    (hD : D.IsFredholm) (hf : HasFDerivAt f (D.coprod T) z₀)
    (hC : ∀ᶠ z in 𝓝 z₀, ContDiffAt 𝕜 n f z) (hDT : D.range ⊔ T.range = ⊤)
    (hZ : ∀ᶠ z in 𝓝 z₀, f z = 0 ↔ z ∈ Z) :
    ∃ k : ℕ, (k : ℤ) = D.index + finrank 𝕜 Λ ∧
      TauCeti.IsEmbeddedSubmanifoldAt 𝓘(𝕜, E × Λ) n k Z z₀ := by
  have : CompleteSpace Λ := FiniteDimensional.completeSpace 𝕜 Λ
  have hsurj : Surjective (D.coprod T) := (surjective_coprod_iff _ _).2 hDT
  have := hD.finite_ker
  have : FiniteDimensional 𝕜 (D.coprod T).ker := (hD.coprod_of_finiteDimensional T).finite_ker
  exact ⟨_, finrank_ker_coprod_eq_index_add_of_surjective D T hsurj,
    hf.isEmbeddedSubmanifoldAt_of_eventually hn hC (LinearMap.range_eq_top.2 hsurj) hZ⟩

end RCLike

variable {E Λ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : E × Λ → F} {D : E →L[ℝ] F} {T : Λ →L[ℝ] F} {z₀ : E × Λ} {Z : Set (E × Λ)} {n : ℕ∞ω}

/-- **Parametric transversality for a solution set.** Let `f : E × Λ → F` be `C^n` near `z₀`, where
`n > max (index D, 0)`, with derivative `D.coprod T` there, where `D` is Fredholm and the ranges of
`D` and `T` span `F`, and let `Z` be a set which near `z₀` consists of the zeros of `f`. Then there
is a nowhere dense set `Θ` of parameters such that for every `(x, l) ∈ Z` close enough to `z₀` with
`l ∉ Θ`, the solution set `{y | (y, l) ∈ Z}` at the parameter `l` is near `x` a `C^n` embedded
submanifold of `E` of dimension the index of `D`. -/
theorem exists_isNowhereDense_eventually_isEmbeddedSubmanifoldAt
    (hn : ((D.index.toNat + 1 : ℕ) : ℕ∞ω) ≤ n) (hD : D.IsFredholm)
    (hf : HasFDerivAt f (D.coprod T) z₀) (hC : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ n f z)
    (hDT : D.range ⊔ T.range = ⊤) (hz₀ : z₀ ∈ Z) (hZ : ∀ᶠ z in 𝓝 z₀, f z = 0 ↔ z ∈ Z) :
    ∃ Θ : Set Λ, IsNowhereDense Θ ∧ ∀ᶠ z in 𝓝 z₀, z ∈ Z → z.2 ∉ Θ →
      ∃ k : ℕ, (k : ℤ) = D.index ∧
        TauCeti.IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) n k {x | (x, z.2) ∈ Z} z.1 := by
  have hn1 : 1 ≤ n := le_trans (by exact_mod_cast Nat.le_add_left 1 _) hn
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn1).ne'
  obtain ⟨U, hU, Θ, hΘ, hreg⟩ :=
    TauCeti.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_comp_inl (c := 0)
      (n := D.index.toNat + 1) (hZ.self_of_nhds.2 hz₀) (hC.self_of_nhds.of_le hn) hf hD hDT
      (Nat.lt_succ_self _)
  -- The partial derivative in `E` at `z`, a small perturbation of `D`.
  let S (z : E × Λ) : E →L[ℝ] F := (fderiv ℝ f z).comp (.inl ℝ E Λ)
  have hS₀ : S z₀ = D := by
    ext x
    simp [S, hf.fderiv]
  have hScont : ContinuousAt S z₀ :=
    (hC.self_of_nhds.continuousAt_fderiv hn0).clm_comp continuousAt_const
  have hFred : ∀ᶠ z in 𝓝 z₀, (S z).IsFredholm ∧ (S z).index = D.index :=
    hScont.tendsto.eventually (by rw [hS₀]; exact hD.eventually_isFredholm_and_index_eq)
  refine ⟨Θ, hΘ, ?_⟩
  filter_upwards [hU, hFred, hC.eventually_nhds, hZ.eventually_nhds] with z hzU hzS hzC hzZ hz hzΘ
  obtain ⟨x, l⟩ := z
  have hsurj : Surjective (S (x, l)) := hreg x l hzU (hzZ.self_of_nhds.2 hz) hzΘ
  have hslice : Tendsto (fun y : E ↦ (y, l)) (𝓝 x) (𝓝 (x, l)) :=
    (Continuous.prodMk_left l).tendsto x
  have hd : HasFDerivAt (fun y ↦ f (y, l)) (S (x, l)) x :=
    (hzC.self_of_nhds.differentiableAt hn0).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x l)
  have := hzS.1.finite_ker
  refine ⟨_, ?_, hd.isEmbeddedSubmanifoldAt_of_eventually hn0
    ((hslice.eventually hzC).mono fun y hy ↦ hy.comp y (contDiffAt_id.prodMk contDiffAt_const))
    (LinearMap.range_eq_top.2 hsurj) (A := {y | (y, l) ∈ Z}) (hslice.eventually hzZ)⟩
  rw [← hzS.2, index_of_surjective _ hsurj]

end ContinuousLinearMap.IsFredholm
