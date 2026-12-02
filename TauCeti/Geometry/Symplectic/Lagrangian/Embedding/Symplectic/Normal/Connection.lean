/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Symplectic
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Frame
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Subbundle
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Polar
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Compatible complex structures and symplectic connections on the symplectic normal bundle

Let `σ` be a nondegenerate two-form on a finite-dimensional manifold `N`, and let `f : M → N` be a
smooth embedding with symplectic tangent images, so that `f` parametrizes a symplectic
submanifold. Its symplectic normal bundle `TM^σ`, whose fibre at `x` is the symplectic complement
`df_x(T_x M)^σ` of the tangent space, is a smooth subbundle of `f *ᵖ TN`
(`TauCeti.SmoothEmbedding.symplecticNormalContMDiffVectorBundle`), complementary to the tangent
spaces of the submanifold, and the restrictions of `σ` to its fibres form a smooth nondegenerate
section `Ω` of its bundle of bilinear forms
(`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalSpaceFlat`,
`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat_injective`). So `(TM^σ, Ω)` is a smooth
symplectic vector bundle. This file equips it, over a σ-compact Hausdorff submanifold, with the
two further structures of a symplectic vector bundle used to build a closed two-form near its zero
section:

* a smooth complex structure `J` compatible on every fibre with `Ω`, read as the linear
  symplectic form `TauCeti.SmoothEmbedding.symplecticNormalSpaceForm`
  (`TauCeti.SmoothEmbedding.exists_compatible_symplecticNormalSpaceForm_contMDiff`), the polar
  normalization of `Ω` for a smooth bundle metric (`TauCeti.Bundle.exists_compatible_contMDiff`);
* a smooth **symplectic connection**, a smooth covariant derivative `∇` on `TM^σ` for which `Ω` is
  parallel, `∇Ω = 0`
  (`exists_contMDiffCovariantDerivative_derivBilinearTensor_symplecticNormalSpaceFlat_eq_zero`,
  in the namespace `TauCeti.SmoothEmbedding`): the symplectic part of any smooth connection
  (`CovariantDerivative.exists_contMDiffCovariantDerivative_derivBilinearTensor_eq_zero`). By
  `CovariantDerivative.derivBilinearTensor_eq_zero_iff`, `Ω` then satisfies the product rule
  `v (Ω(s, s')) = Ω(∇_v s, s') + Ω(s, ∇_v s')` for sections differentiable at the base point of
  `v`.

These are the data of Sternberg's minimal coupling construction on `TM^σ`: in a local frame of
`TM^σ` in which `Ω` has constant coefficients, the product rule says that the connection one-forms
of `∇` take values in the symplectic Lie algebra of `Ω`, which is the hypothesis under which the
minimal coupling form `TauCeti.minimalCouplingForm` of a connection is computed. Such frames exist
near every point
(`TauCeti.SmoothEmbedding.exists_contMDiffOn_symplecticNormalSpaceFlat_symm_apply_eq`): the
preferred trivialization of `TM^σ`, corrected by a smooth family of operators on `ℝʳ`, an instance
of `Bundle.Trivialization.exists_contMDiffOn_apply_symm_apply_eq`.

Both structures are constructed on `TM^σ` itself, inside the ambient tangent bundle. The complex
structure is the counterpart, on this complement of the tangent spaces, of the compatible complex
structure of the intrinsic normal bundle
(`TauCeti.SmoothEmbedding.exists_compatible_symplecticNormalForm_contMDiff`). No compactness of
`M` and no closedness of `σ` is used.

## Main results

* `TauCeti.SmoothEmbedding.exists_compatible_symplecticNormalSpaceForm_contMDiff`: `TM^σ` carries
  a smooth complex structure compatible with its fibre form.
* `exists_contMDiffCovariantDerivative_derivBilinearTensor_symplecticNormalSpaceFlat_eq_zero`
  (in the namespace `TauCeti.SmoothEmbedding`): `TM^σ` carries a smooth connection for which its
  fibre form is parallel.
* `TauCeti.SmoothEmbedding.exists_contMDiffOn_symplecticNormalSpaceFlat_symm_apply_eq`: near every
  point, `TM^σ` has a smooth local frame in which its fibre form has constant coefficients.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Sections 3.4 and 6.1 (symplectic connections on the symplectic normal
  bundle and the minimal coupling form).
* I. Vaisman, *Symplectic curvature tensors*, Monatsh. Math. 100 (1985), 299–327, Section 1
  (existence of symplectic connections on symplectic vector bundles).
-/

public noncomputable section

open Bundle Manifold Module Function
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

open SmoothTwoForm

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {n : ℕ∞ω} {σ : SmoothTwoForm J N} {hσ : σ.IsNondegenerate}

section Smooth

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {r : ℕ}
  (f : SmoothEmbedding I J n M N)
  (h : hσ.HasSymplecticTangentImages I f) (hn : n ≠ 0) (hn' : ∞ ≤ n)
  (hr : finrank ℝ V = finrank ℝ E + r)

/-- **The symplectic normal bundle carries a smooth compatible complex structure.** For a smooth
embedding of a σ-compact Hausdorff symplectic submanifold with `dim N = dim M + r`, the symplectic
normal bundle `TM^σ` carries a continuous complex structure `Jν`, compatible on every fibre with
the restriction of `σ`, which is a smooth section of the endomorphism bundle of `TM^σ`. -/
theorem exists_compatible_symplecticNormalSpaceForm_contMDiff :
    letI := f.symplecticNormalFiberBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    letI := f.symplecticNormalVectorBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    ∃ Jν : Bundle.ContinuousComplexStructure (Fin r → ℝ)
        (fun x ↦ f.symplecticNormalSpace hσ x hn),
      (∀ x, (f.symplecticNormalSpaceForm h x hn).Compatible (Jν.almostComplexStructureAt x)) ∧
      ContMDiff I (I.prod 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ))) ∞
        (fun x ↦ TotalSpace.mk' ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ))
          (E := fun x ↦ f.symplecticNormalSpace hσ x hn →L[ℝ] f.symplecticNormalSpace hσ x hn) x
          (Jν x)) := by
  have hm : (∞ : ℕ∞ω) + 1 ≤ n := by simpa using hn'
  let := f.symplecticNormalFiberBundle h hn hm (by simp) hr
  let := f.symplecticNormalVectorBundle h hn hm (by simp) hr
  let := f.symplecticNormalContMDiffVectorBundle h hn hm (by simp) hr
  exact Bundle.exists_compatible_contMDiff
    (f.contMDiff_symplecticNormalSpaceFlat h hn hm _ hr)
    (f.symplecticNormalSpaceForm h · hn)
    fun x u v ↦ by simp

/-- **The symplectic normal bundle carries a smooth symplectic connection.** For a smooth
embedding of a σ-compact Hausdorff symplectic submanifold with `dim N = dim M + r`, the symplectic
normal bundle `TM^σ` carries a smooth covariant derivative `∇` for which the restriction `Ω` of
`σ` to its fibres is parallel, `∇Ω = 0`. -/
theorem exists_contMDiffCovariantDerivative_derivBilinearTensor_symplecticNormalSpaceFlat_eq_zero :
    letI := f.symplecticNormalFiberBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    letI := f.symplecticNormalVectorBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    haveI := f.symplecticNormalContMDiffVectorBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    ∃ cov : CovariantDerivative I (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn),
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
        ∀ x, cov.derivBilinearTensor (f.symplecticNormalSpaceFlat hσ · hn) x = 0 := by
  have hm : (∞ : ℕ∞ω) + 1 ≤ n := by simpa using hn'
  let := f.symplecticNormalFiberBundle h hn hm (by simp) hr
  let := f.symplecticNormalVectorBundle h hn hm (by simp) hr
  let := f.symplecticNormalContMDiffVectorBundle h hn hm (by simp) hr
  refine CovariantDerivative.exists_contMDiffCovariantDerivative_derivBilinearTensor_eq_zero
    (f.contMDiff_symplecticNormalSpaceFlat h hn hm _ hr) (fun x v w ↦ ?_)
    (fun x ↦ ContinuousLinearMap.isInvertible_of_injective
      (f.symplecticNormalSpaceFlat_injective h x hn))
  simpa using ((f.symplecticNormalSpaceForm h x hn).neg_eq w v).symm

omit [T2Space M] [SigmaCompactSpace M] in
/-- **Local symplectic frames of the symplectic normal bundle.** For a smooth embedding of a
symplectic submanifold with `dim N = dim M + r`, every point `x₀` has an open neighbourhood `U`
in the base set of the preferred trivialization `e` of the symplectic normal bundle `TM^σ` at
`x₀`, and a smooth family `P` of invertible operators on `ℝʳ`, equal to the identity at `x₀` and
with smooth inverses, in whose frame `u ↦ e.symm y (P y u)` the restriction of `σ` to the fibres
of `TM^σ` has the constant coefficients it has at `x₀` in `e`. -/
theorem exists_contMDiffOn_symplecticNormalSpaceFlat_symm_apply_eq (x₀ : M) :
    letI := f.symplecticNormalFiberBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    letI := f.symplecticNormalVectorBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      U ⊆ (trivializationAt (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) x₀).baseSet ∧
      ∃ P : M → (Fin r → ℝ) →L[ℝ] (Fin r → ℝ), P x₀ = 1 ∧
        ContMDiffOn I 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) ∞ P U ∧
        ContMDiffOn I 𝓘(ℝ, (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) ∞ (fun y ↦ (P y).inverse) U ∧
        (∀ y ∈ U, (P y).IsInvertible) ∧
        ∀ y ∈ U, ∀ u v, f.symplecticNormalSpaceFlat hσ y hn
            ((trivializationAt (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) x₀).symm y
              (P y u))
            ((trivializationAt (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) x₀).symm y
              (P y v)) =
          f.symplecticNormalSpaceFlat hσ x₀ hn
            ((trivializationAt (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) x₀).symm x₀ u)
            ((trivializationAt (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) x₀).symm x₀
              v) := by
  have hm : (∞ : ℕ∞ω) + 1 ≤ n := by simpa using hn'
  let := f.symplecticNormalFiberBundle h hn hm (by simp) hr
  let := f.symplecticNormalVectorBundle h hn hm (by simp) hr
  let := f.symplecticNormalContMDiffVectorBundle h hn hm (by simp) hr
  exact Bundle.Trivialization.exists_contMDiffOn_apply_symm_apply_eq
    (trivializationAt (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) x₀)
    (f.contMDiff_symplecticNormalSpaceFlat h hn hm _ hr).contMDiffOn (-1)
    (fun x _ u v ↦ by simpa using ((f.symplecticNormalSpaceForm h x hn).neg_eq v u).symm)
    (mem_baseSet_trivializationAt _ _ x₀) (f.symplecticNormalSpaceFlat_injective h x₀ hn)

end Smooth

end TauCeti.SmoothEmbedding
