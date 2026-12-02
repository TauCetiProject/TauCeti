/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.NormalForm
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Local frames in which a field of bilinear forms has constant coefficients

Let `V → B` be a `C^n` real vector bundle with finite-dimensional model fibre `F`, and let `Ω` be
a `C^n` field of bilinear forms on its fibres, all with the same symmetry
`Ω x u v = ε * Ω x v u`, and nondegenerate at a point `x₀`. The two cases of interest are
`ε = -1`, a symplectic vector bundle near `x₀` such as the symplectic normal bundle of a symplectic
submanifold (`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat`), and `ε = 1`, a nondegenerate
fibre metric of any signature. This file shows that `V` has a `C^n` local frame near `x₀` in
which `Ω` has constant coefficients.

Read in a trivialization `e` of the atlas of `V` whose base set contains `x₀`, the fibre forms
become the `C^n` family `β y = Ω y (e.symm y ·) (e.symm y ·)` of bilinear forms on `F`
(`Bundle.Trivialization.contMDiffOn_compl₁₂_symmₗ`). The theorem
`Bundle.Trivialization.exists_contMDiffOn_apply_symm_apply_eq` produces a `C^n` family `P y` of
invertible operators on `F`, equal to the identity at `x₀` and with `C^n` inverses, such that

`Ω y (e.symm y (P y u)) (e.symm y (P y v)) = Ω x₀ (e.symm x₀ u) (e.symm x₀ v)`

for every `y` near `x₀`. So in the local frame `u ↦ e.symm y (P y u)` the fibre form is the
constant form `β x₀` of the model fibre. For `ε = -1`, composing with a symplectic basis of
`(F, β x₀)` turns the frame into a Darboux frame of `V`: symplectic vector bundles are locally
trivial as symplectic vector bundles.

The operator `P y` is the canonical congruence `TauCeti.morseCongruence (β y) (β x₀)`, the square
root near the identity of `(β y)⁻¹ ∘ β x₀`, which is a congruence for any two nearby forms with a
common symmetry (`TauCeti.eventually_morseCongruence_apply_of_eq_mul`). It depends smoothly on the
pair of forms, so `P` is as regular as `Ω`.

In such a frame of a symplectic vector bundle, the product rule for a connection preserving `Ω`
makes its connection one-forms take values in the symplectic Lie algebra of the constant form,
which is the hypothesis under which the minimal coupling form `TauCeti.minimalCouplingForm` of a
single trivialization is computed.

## Main results

* `Bundle.Trivialization.exists_contMDiffOn_apply_symm_apply_eq`: a `C^n` field of bilinear forms
  with a common symmetry on a `C^n` vector bundle with finite-dimensional fibres, nondegenerate at
  `x₀`, has constant coefficients near `x₀` in a `C^n` local frame obtained from any
  trivialization at `x₀` by a `C^n` family of invertible operators equal to the identity at `x₀`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.6 (symplectic vector bundles are locally trivial as
  symplectic bundles).
* R. S. Palais, *Morse theory on Hilbert manifolds*, Topology **2** (1963), 299--340, Section 2
  (the operator square root).
-/

public section

noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace Bundle.Trivialization

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : WithTop ℕ∞} [ContMDiffVectorBundle n F V IB]

/-- **Local frames with constant coefficients.** Let `Ω` be a `C^n` field of bilinear forms on the
fibres of a `C^n` vector bundle `V` with finite-dimensional model fibre `F`, over the base set of
a trivialization `e` of its atlas, all with the same symmetry `Ω x u v = ε * Ω x v u` (symmetric
for `ε = 1`, skew-symmetric for `ε = -1`), and let `Ω` be nondegenerate at a point `x₀` of that
base set. Then there are an open neighbourhood `U` of `x₀` in the base set and a family `P` of
operators on `F`, equal to the identity at `x₀`, `C^n` on `U` together with its inverses,
invertible on `U`, in which `Ω` has constant coefficients:
`Ω y (e.symm y (P y u)) (e.symm y (P y v)) = Ω x₀ (e.symm x₀ u) (e.symm x₀ v)` for `y ∈ U`. -/
theorem exists_contMDiffOn_apply_symm_apply_eq {Ω : ∀ x, V x →L[ℝ] V x →L[ℝ] ℝ}
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (hΩ : ContMDiffOn IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n (fun x ↦
      TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x (Ω x))
      e.baseSet)
    (ε : ℝ) (hsymm : ∀ x ∈ e.baseSet, ∀ u v, Ω x u v = ε * Ω x v u) {x₀ : B}
    (hx₀ : x₀ ∈ e.baseSet) (hnd : Function.Injective (Ω x₀)) :
    ∃ U : Set B, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ e.baseSet ∧ ∃ P : B → F →L[ℝ] F, P x₀ = 1 ∧
      ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F) n P U ∧
      ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F) n (fun y ↦ (P y).inverse) U ∧
      (∀ y ∈ U, (P y).IsInvertible) ∧
      ∀ y ∈ U, ∀ u v, Ω y (e.symm y (P y u)) (e.symm y (P y v)) =
        Ω x₀ (e.symm x₀ u) (e.symm x₀ v) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  -- The fibre forms read in `e`: a `C^n` family of bilinear forms on `F` with the symmetry `ε`.
  set β : B → F →L[ℝ] F →L[ℝ] ℝ := fun y ↦
    ((Ω y).toLinearMap₁₂.compl₁₂ (e.symmₗ ℝ y) (e.symmₗ ℝ y)).toContinuousBilinearMap
  have hβ : ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) n β e.baseSet :=
    e.contMDiffOn_compl₁₂_symmₗ hΩ
  have hβ_apply {y : B} (hy : y ∈ e.baseSet) (u v : F) :
      β y u v = Ω y (e.symm y u) (e.symm y v) := by
    simp [β, e.symmₗ_apply hy]
  have hβsymm {y : B} (hy : y ∈ e.baseSet) (u v : F) : β y u v = ε * β y v u := by
    rw [hβ_apply hy, hβ_apply hy, hsymm y hy]
  -- At `x₀` the form read in `e` is nondegenerate, hence invertible.
  have hβ₀ : (β x₀).IsInvertible := by
    refine ContinuousLinearMap.isInvertible_of_injective fun u u' huu' ↦ ?_
    have h : e.symm x₀ u = e.symm x₀ u' := hnd (ContinuousLinearMap.ext fun w ↦ by
      rw [← e.symm_apply_apply_mk hx₀ w, ← hβ_apply hx₀, ← hβ_apply hx₀, huu'])
    simpa [e.apply_mk_symm hx₀] using congrArg (fun w ↦ (e ⟨x₀, w⟩).2) h
  -- The canonical congruences of `β y` with `β x₀` are a congruence, smooth in `y` and invertible
  -- for `y` near `x₀`.
  have hT : Tendsto (fun y ↦ (β y, β x₀)) (𝓝 x₀) (𝓝 (β x₀, β x₀)) :=
    ((hβ.continuousOn.continuousAt (e.open_baseSet.mem_nhds hx₀)).tendsto).prodMk_nhds
      tendsto_const_nhds
  have h1 : (1 : F →L[ℝ] F).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  let P : B → F →L[ℝ] F := fun y ↦ morseCongruence (β y) (β x₀)
  have hS : ∀ᶠ y in 𝓝 x₀, y ∈ e.baseSet ∧
      ContDiffAt ℝ n (fun p : (F →L[ℝ] F →L[ℝ] ℝ) × (F →L[ℝ] F →L[ℝ] ℝ) ↦
        morseCongruence p.1 p.2) (β y, β x₀) ∧ (P y).IsInvertible ∧
      ∀ u v, β y (P y u) (P y v) = β x₀ u v := by
    filter_upwards [e.open_baseSet.mem_nhds hx₀,
      hT.eventually (eventually_contDiffAt_morseCongruence hβ₀ (n := n)),
      ((tendsto_morseCongruence hβ₀).comp hT).eventually h1.eventually_nhds,
      hT.eventually (eventually_morseCongruence_apply_of_eq_mul hβ₀ ε)] with y hy hyd hyi hyc
    exact ⟨hy, hyd, hyi, hyc (hβsymm hy) (hβsymm hx₀)⟩
  set U := interior {y | y ∈ e.baseSet ∧
      ContDiffAt ℝ n (fun p : (F →L[ℝ] F →L[ℝ] ℝ) × (F →L[ℝ] F →L[ℝ] ℝ) ↦
        morseCongruence p.1 p.2) (β y, β x₀) ∧ (P y).IsInvertible ∧
      ∀ u v, β y (P y u) (P y v) = β x₀ u v}
  have hUS {y : B} (hy : y ∈ U) := interior_subset hy
  -- On `U`, `P` is `C^n` as the composite of the smooth congruence with the `C^n` forms.
  have hP {y : B} (hy : y ∈ U) : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F) n P y :=
    ContDiffAt.comp_contMDiffAt (f := fun y ↦ (β y, β x₀)) (x := y) (hUS hy).2.1
      (((hβ y (hUS hy).1).contMDiffAt (e.open_baseSet.mem_nhds (hUS hy).1)).prodMk_space
        contMDiffAt_const)
  refine ⟨U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hS,
    fun y hy ↦ (hUS hy).1, P, morseCongruence_self hβ₀, fun y hy ↦ (hP hy).contMDiffWithinAt,
    fun y hy ↦ ?_, fun y hy ↦ (hUS hy).2.2.1, fun y hy u v ↦ ?_⟩
  · exact (ContDiffAt.comp_contMDiffAt (hUS hy).2.2.1.contDiffAt_map_inverse
      (hP hy)).contMDiffWithinAt
  · rw [← hβ_apply (hUS hy).1, ← hβ_apply hx₀]
    exact (hUS hy).2.2.2 u v

end Bundle.Trivialization
