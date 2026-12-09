/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MeanZeroPrimitive.Estimate
public import TauCeti.Geometry.Manifold.DeRham.MeanZeroPrimitive.Parametric
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Mixed
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Parameter derivatives of mean-zero primitives

Let `M` be a compact manifold with a finite measure `μ` charging every nonempty open set, such as
the Liouville measure of a symplectic form, and let `S = TauCeti.meanZeroPrimitive I μ` send an
exact one-form on `M` to its primitive with mean zero on every connected component. Let `α_z`,
for `z` in a normed space `G` of parameters, be a smooth family of exact one-forms on `M`: the
slices `v ↦ B_(x, z)(v, 0)` of a smooth one-form `B` on `M × G`. Its mean-zero primitives form a
smooth function `(x, z) ↦ (S α_z)(x)` (`TauCeti.contMDiff_meanZeroPrimitive`). This file shows
that `S` commutes with every parameter derivative: for directions `b₁, …, bₙ ∈ G`, the parameter
derivatives `∂_b^n α_z` are again exact, and

`∂_b^n (S α_z) = S (∂_b^n α_z)`

(`TauCeti.exists_meanZeroPrimitive_eq_iteratedFDeriv`), where `∂_b^n` is the `n`-th derivative in
the parameter, `iteratedFDeriv ℝ n · z b`, taken pointwise on `M`.

Hence every estimate for `S` holds after each parameter derivative. With the finite-atlas estimate
`‖S α‖_(C^(k+1)) ≤ C ‖α‖_(C^k)`
(`TauCeti.exists_forall_finiteAtlasSeminorm_meanZeroPrimitive_le_mul`), one constant `C` serves
for every parameter derivative of every smooth family:

`‖∂_b^n (S α_z)‖_(C^(k+1)) ≤ C ‖∂_b^n α_z‖_(C^k)`

(`TauCeti.exists_forall_finiteAtlasSeminorm_iteratedFDeriv_meanZeroPrimitive_le_mul`). So the
parameter derivatives of the normalized Hamiltonians of a smooth family of exact symplectic
vector fields are controlled by those of the family.

The proof checks the two properties characterizing `S (∂_b^n α_z)`
(`TauCeti.eq_meanZeroPrimitive_iff`) for the function `x ↦ ∂_b^n (S α_z)(x)`, which is smooth.

* **It is a primitive of `∂_b^n α_z`.** Parameter derivatives of a jointly smooth function on
  `G × M` commute with its differential on `M`
  (`TauCeti.Manifold.iteratedFDeriv_mvfderiv_apply`), and the differential of `S α_z` is `α_z`.
* **It has integral zero over every connected component.** The integral of `S α_z` over a
  connected component vanishes for every `z`, and since the parameter derivatives of the jointly
  smooth function `(z, x) ↦ (S α_z)(x)` are jointly continuous, the integral of a parameter
  derivative over the compact manifold is the parameter derivative of the integral
  (`TauCeti.iteratedFDeriv_integral_of_continuous_jets`).

## Main results

* `TauCeti.exists_meanZeroPrimitive_eq_iteratedFDeriv`: the parameter derivatives of a smooth
  family of exact one-forms are exact, and their mean-zero primitives are the parameter
  derivatives of the mean-zero primitives of the family.
* `TauCeti.exists_forall_finiteAtlasSeminorm_iteratedFDeriv_meanZeroPrimitive_le_mul`: in a
  covering finite atlas, `‖∂_b^n (S α_z)‖_(C^(k+1)) ≤ C ‖∂_b^n α_z‖_(C^k)` with one constant `C`
  for every family, every order of parameter derivative and every `k`.

## References

* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Section 3.1.
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 10.2 (Hamiltonian
  functions normalized to have mean zero).
-/

public section

open MeasureTheory Set Function
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
  [T2Space M] {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The parameter derivatives of the mean-zero primitives of a smooth family of exact one-forms
have integral zero over every connected component. -/
private theorem setIntegral_connectedComponent_iteratedFDeriv_meanZeroPrimitive
    {B : RoughForm (I.prod 𝓘(ℝ, G)) (M × G) ℝ 1} (hB : IsSmoothForm (I.prod 𝓘(ℝ, G)) ∞ B)
    {α : G → exactForms I M 1}
    (hα : ∀ (z : G) (x : M) (v : E),
      ((α z : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v] = B (x, z) ![(v, (0 : G))])
    (n : ℕ) (z : G) (b : Fin n → G) (x : M) :
    ∫ y in connectedComponent x,
      iteratedFDeriv ℝ n (fun z ↦ meanZeroPrimitive I μ (α z) y) z b ∂μ = 0 := by
  let g : G → M → ℝ := fun z x ↦ meanZeroPrimitive I μ (α z) x
  have hg : ContMDiff (I.prod 𝓘(ℝ, G)) 𝓘(ℝ) ∞ (uncurry fun y z ↦ g z y) :=
    contMDiff_meanZeroPrimitive (μ := μ) hB hα
  -- The parameter derivatives of `g` of every order are jointly continuous, so they commute
  -- with integration over the compact manifold.
  have hgy (y : M) : ContDiff ℝ ∞ fun z ↦ g z y :=
    contMDiff_iff_contDiff.1 (hg.comp (contMDiff_const.prodMk contMDiff_id))
  have hjets (k : ℕ) : Continuous fun p : M × G ↦ iteratedFDeriv ℝ k (fun z ↦ g z p.1) p.2 := by
    have h : ContMDiff (I.prod 𝓘(ℝ, G)) 𝓘(ℝ, G [×k]→L[ℝ] ℝ) 0
        fun p : M × G ↦ iteratedFDeriv ℝ k (fun z ↦ g z p.1) p.2 := fun q ↦
      (hg q).iteratedFDeriv_right (by simp)
    exact h.continuous
  have hD := iteratedFDeriv_integral_of_continuous_jets (μ := μ.restrict (connectedComponent x))
    (f := fun y z ↦ g z y) isOpen_univ (fun y ↦ (hgy y).contDiffOn)
    (fun k ↦ (hjets k).continuousOn) n (mem_univ z)
  have hJ : Integrable (fun y ↦ iteratedFDeriv ℝ n (fun z ↦ g z y) z)
      (μ.restrict (connectedComponent x)) :=
    ((hjets n).comp (continuous_id.prodMk continuous_const)).integrable_of_compactSpace
  refine (ContinuousMultilinearMap.integral_apply hJ b).symm.trans ?_
  -- The integral of `g z` over the component vanishes for every `z`.
  rw [← hD, show (fun z ↦ ∫ y in connectedComponent x, g z y ∂μ) = (0 : G → ℝ) from
    funext fun z ↦ setIntegral_connectedComponent_meanZeroPrimitive (α z) x,
    iteratedFDeriv_zero]
  rfl

/-- **Mean-zero primitives commute with parameter derivatives.** Let `α_z`, for `z` in a normed
space `G`, be exact one-forms on a compact manifold `M` which are the slices
`v ↦ B_(x, z)(v, 0)` of a smooth one-form `B` on `M × G`. For directions `b₁, …, bₙ ∈ G`, the
`n`-th parameter derivative `∂_b^n α_z`, taken pointwise, is an exact one-form `β`, and its
primitive with mean zero on every connected component is the `n`-th parameter derivative of the
mean-zero primitives: `S β = ∂_b^n (S α_z)`. -/
theorem exists_meanZeroPrimitive_eq_iteratedFDeriv
    {B : RoughForm (I.prod 𝓘(ℝ, G)) (M × G) ℝ 1} (hB : IsSmoothForm (I.prod 𝓘(ℝ, G)) ∞ B)
    {α : G → exactForms I M 1}
    (hα : ∀ (z : G) (x : M) (v : E),
      ((α z : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v] = B (x, z) ![(v, (0 : G))])
    (n : ℕ) (z : G) (b : Fin n → G) :
    ∃ β : exactForms I M 1,
      (∀ (x : M) (v : E), ((β : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v] =
        iteratedFDeriv ℝ n
          (fun z ↦ ((α z : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v]) z b) ∧
      ∀ x : M, meanZeroPrimitive I μ β x =
        iteratedFDeriv ℝ n (fun z ↦ meanZeroPrimitive I μ (α z) x) z b := by
  -- The mean-zero primitives form a jointly smooth family, and so do their parameter
  -- derivatives in the directions `b`.
  let g : G → M → ℝ := fun z x ↦ meanZeroPrimitive I μ (α z) x
  have hg : ContMDiff (𝓘(ℝ, G).prod I) 𝓘(ℝ) ∞ (uncurry g) :=
    (contMDiff_meanZeroPrimitive (μ := μ) hB hα).comp (contMDiff_snd.prodMk contMDiff_fst)
  let f : C^∞⟮I, M; ℝ⟯ := ⟨fun y ↦ iteratedFDeriv ℝ n (fun z ↦ g z y) z b,
    (hg.iteratedFDeriv_left_apply (by simp) b).comp (contMDiff_const.prodMk contMDiff_id)⟩
  -- The candidate `β` is the differential of `f`.
  let β : exactForms I M 1 :=
    ⟨mextDerivₗ I 0 (SmoothForm.ofFunction f), by
      rw [exactForms_succ]
      exact LinearMap.mem_range_self _ _⟩
  have hβ : ((β : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) =
      mextDeriv (RoughForm.ofFunction I f) := by
    rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction]
  refine ⟨β, fun x v ↦ ?_, fun x ↦ ?_⟩
  · -- The differential of `S α_z` is `α_z`, and parameter derivatives commute with it.
    have hdS (r : G) : mvfderiv I (g r) x v =
        ((α r : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v] := by
      rw [← mextDeriv_ofFunction_meanZeroPrimitive (μ := μ) (α r)]
      exact (mvfderiv_apply_eq_mfderiv_apply _ _ _).trans (mextDeriv_ofFunction_apply _ x v).symm
    rw [hβ]
    refine (mextDeriv_ofFunction_apply _ x v).trans
      ((mvfderiv_apply_eq_mfderiv_apply _ _ _).symm.trans ?_)
    exact (Manifold.iteratedFDeriv_mvfderiv_apply (hg.of_le (by simp)) v b).symm.trans
      (congrArg (fun A : G → ℝ ↦ iteratedFDeriv ℝ n A z b) (funext hdS))
  · -- `f` is a primitive of `β` with integral zero over every connected component.
    have hint (x : M) : ∫ y in connectedComponent x, f y ∂μ = 0 :=
      setIntegral_connectedComponent_iteratedFDeriv_meanZeroPrimitive hB hα n z b x
    have hf : ⇑f = meanZeroPrimitive I μ β :=
      (eq_meanZeroPrimitive_iff (f.contMDiff.mdifferentiable (by simp))).2 ⟨hβ.symm, hint⟩
    exact (congrFun hf x).symm

section FiniteAtlas

variable {ι : Type*} [Fintype ι] (c : ι → M)
  (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target)

variable (I μ G) in
/-- **The `C^k → C^(k+1)` estimate after parameter derivatives.** On a compact Hausdorff manifold
modelled on a finite-dimensional space, fix a finite chart atlas whose compact coordinate pieces
`K i` cover `M`. There is a constant `C` with the following property. Let `α_z` be the slices of
a smooth one-form on `M × G`, all exact, and let `β = ∂_b^n α_z` be one of their parameter
derivatives. If the coordinate expressions of `β` have derivatives of order at most `k` bounded
by `r` on the pieces, then the parameter derivative `∂_b^n (S α_z)` of the mean-zero primitives
is a smooth function of `C^(k+1)` atlas seminorm at most `C r`. One constant serves for every
family, every order `n` of parameter derivative and every `k`. -/
theorem exists_forall_finiteAtlasSeminorm_iteratedFDeriv_meanZeroPrimitive_le_mul
    [FiniteDimensional ℝ E]
    (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ K i) :
    ∃ C : ℝ≥0, ∀ (B : RoughForm (I.prod 𝓘(ℝ, G)) (M × G) ℝ 1),
      IsSmoothForm (I.prod 𝓘(ℝ, G)) ∞ B → ∀ (α : G → exactForms I M 1),
      (∀ (z : G) (x : M) (v : E),
        ((α z : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v] = B (x, z) ![(v, (0 : G))]) →
      ∀ (n : ℕ) (z : G) (b : Fin n → G) (β : exactForms I M 1),
      (∀ (x : M) (v : E), ((β : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v] =
        iteratedFDeriv ℝ n
          (fun z ↦ ((α z : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) x ![v]) z b) →
      ∀ (r : ℝ≥0) (k : ℕ), (∀ i, ∀ m ≤ k, ∀ y ∈ K i,
        ‖iteratedFDerivWithin ℝ m
          (RoughForm.inChartAt ((β : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) (c i))
          (extChartAt I (c i)).target y‖ ≤ r) →
      ∀ hk : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞), ∃ f : C^∞⟮I, M; ℝ⟯,
        (∀ x : M, f x = iteratedFDeriv ℝ n (fun z ↦ meanZeroPrimitive I μ (α z) x) z b) ∧
        ContMDiffMap.finiteAtlasSeminorm c K (k + 1) hk f ≤ C * r := by
  obtain ⟨C, hC⟩ := exists_forall_finiteAtlasSeminorm_meanZeroPrimitive_le_mul I μ c K hK
  refine ⟨C, fun B hB α hα n z b β hβ r k hr hk ↦ ?_⟩
  -- `β` is the parameter derivative of the family, whose mean-zero primitive is the parameter
  -- derivative of the mean-zero primitives.
  obtain ⟨β', hβ', hS⟩ := exists_meanZeroPrimitive_eq_iteratedFDeriv (μ := μ) hB hα n z b
  -- One-forms are determined by their values on single tangent vectors.
  obtain rfl : β' = β := Subtype.ext <| Subtype.ext <| funext fun x ↦
    ContinuousAlternatingMap.ext fun m ↦ by
      rw [← FinVec.etaExpand_eq m]
      exact (hβ' x (m 0)).trans (hβ x (m 0)).symm
  exact ⟨meanZeroPrimitive I μ β', hS, hC β' r k hr hk⟩

end FiniteAtlas

end TauCeti
