/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.LipschitzDomain
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Topology.MetricSpace.Holder

/-!
# Extending quasilinear coefficients from `Ω` to `closure Ω`

The global Hölder and Schauder theorems for quasilinear divergence-form equations
`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` take their coefficients on `closure Ω`: uniform ellipticity
there, and on each bounded range `s ∈ [-M, M]` a bound in `x` uniform in `s` and a Lipschitz bound
in `s` uniform in `x`. This file derives these hypotheses from hypotheses on `Ω` alone.

Let `Ω` be a bounded Lipschitz domain and let `A(x, s)` be uniformly elliptic on `Ω` for every
`s`, with entries differentiable in `(x, s)` on `Ω × ℝ` and derivatives bounded on each
`Ω × [-M, M]`. The entries of `A(·, s)` are bounded by `Λ`, so on the Lipschitz domain `Ω` they
are Lipschitz uniformly in `s ∈ [-M, M]`
(`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le`), and by the mean value
inequality they are Lipschitz in `s ∈ [-M, M]` uniformly in `x ∈ Ω`.
Extending each entry to `closure Ω` by its limit along `Ω` (`HolderOnWith.extendFrom_closure`)
gives a field `A'` that agrees with `A` on `Ω`, is uniformly elliptic on `closure Ω`, since
ellipticity is a closed condition, and keeps both Lipschitz bounds there.

## Main results

* `TauCeti.PDE.exists_eq_and_uniformlyEllipticOn_closure_and_lipschitzOnWith_of_differentiableOn`:
  the extension `A'` and its properties on `closure Ω`.
-/

public section

noncomputable section

open Set
open scoped NNReal

namespace TauCeti

namespace PDE

section CoefficientExtension

variable {E E' ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Fintype ι] [DecidableEq ι] {Ω : Set E}
  {A : E → ℝ → Matrix ι ι ℝ}

/-- **The entries on `Ω`.** Under the hypotheses of
`TauCeti.PDE.exists_eq_and_uniformlyEllipticOn_closure_and_lipschitzOnWith_of_differentiableOn`,
for every `M` each entry of `A` is Lipschitz in `x ∈ Ω`, with a constant independent of
`s ∈ [-M, M]`, and Lipschitz in `s ∈ [-M, M]`, with a constant independent of `x ∈ Ω`. -/
private theorem exists_lipschitzOnWith_apply_apply_of_differentiableOn [ProperSpace E]
    (hb : Bornology.IsBounded Ω) (hLip : Ω.IsLipschitzDomain E') {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn Ω (fun x => A x s) lam Lam)
    (hAd : ∀ i j, DifferentiableOn ℝ (fun p : E × ℝ => A p.1 p.2 i j) (Ω ×ˢ univ))
    (hdA : ∀ (M : ℝ) (i j : ι), ∃ L : ℝ, ∀ p ∈ Ω ×ˢ Icc (-M) M,
      ‖fderiv ℝ (fun p : E × ℝ => A p.1 p.2 i j) p‖ ≤ L) (M : ℝ) (i j : ι) :
    (∃ K : ℝ≥0, ∀ s ∈ Icc (-M) M, LipschitzOnWith K (fun x => A x s i j) Ω) ∧
      ∃ L : ℝ≥0, ∀ x ∈ Ω, LipschitzOnWith L (fun s => A x s i j) (Icc (-M) M) := by
  have hd : ∀ x ∈ Ω, ∀ s, DifferentiableAt ℝ (fun p : E × ℝ => A p.1 p.2 i j) (x, s) :=
    fun x hx s =>
      (hAd i j _ ⟨hx, trivial⟩).differentiableAt
        ((hLip.isOpen.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)
  obtain ⟨L, hL⟩ := hdA M i j
  constructor
  · -- **In `x`**: on the Lipschitz domain `Ω`, the entries are bounded by `Λ` and have bounded
    -- derivatives, so they are Lipschitz on `Ω`.
    obtain ⟨C, hC⟩ := hLip.exists_holderOnWith_of_norm_fderiv_le hb (α := 1) le_rfl
    have hslice : ∀ x ∈ Ω, ∀ s, HasFDerivAt (fun y => A y s i j)
        ((fderiv ℝ (fun p : E × ℝ => A p.1 p.2 i j) (x, s)).comp (.inl ℝ E ℝ)) x :=
      fun x hx s => HasFDerivAt.comp (g := fun p : E × ℝ => A p.1 p.2 i j) x
        (hd x hx s).hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
    refine ⟨_, fun s hs => holderOnWith_one.1 <| hC (M := Lam.toNNReal) (L := L.toNNReal)
      (fun x hx => (hslice x hx s).differentiableAt) (fun x hx => ?_) fun x hx => ?_⟩
    · rw [Real.norm_eq_abs]
      exact ((hA s).abs_apply_le hx i j).trans (Real.le_coe_toNNReal _)
    · rw [(hslice x hx s).fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ)).trans
          ((hL _ ⟨hx, hs⟩).trans (Real.le_coe_toNNReal _)))
  · -- **In `s`**: by the mean value inequality on `[-M, M]`.
    have hslice : ∀ x ∈ Ω, ∀ s, HasFDerivAt (fun t => A x t i j)
        ((fderiv ℝ (fun p : E × ℝ => A p.1 p.2 i j) (x, s)).comp (.inr ℝ E ℝ)) s :=
      fun x hx s => HasFDerivAt.comp (g := fun p : E × ℝ => A p.1 p.2 i j) s
        (hd x hx s).hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) x s)
    exact ⟨L.toNNReal, fun x hx => (convex_Icc (-M) M).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun s _ => (hslice x hx s).hasFDerivWithinAt) fun s hs => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ E ℝ)).trans
            ((hL _ ⟨hx, hs⟩).trans (Real.le_coe_toNNReal _))⟩

/-- **Coefficients of class `C¹` on `Ω × ℝ` extend to `closure Ω`.** Let `Ω` be a bounded
Lipschitz domain and let `A(x, s)` be a field of matrices which, for every `s`, is uniformly
elliptic on `Ω` with constants `λ, Λ`, whose entries are differentiable in `(x, s)` on `Ω × ℝ`, with
derivatives bounded on `Ω × [-M, M]` for every `M`. Then `A` agrees on `Ω` with a field `A'` which,
on `closure Ω`, is uniformly elliptic with the same constants and, for every `M`, Lipschitz in `x`
with a constant independent of `s ∈ [-M, M]` and Lipschitz in `s ∈ [-M, M]` with a constant
independent of `x`. Nothing is assumed of `A` outside `Ω`, and only the values of `A` on `Ω`
enter a weak formulation on `Ω`, so this supplies the coefficient hypotheses on `closure Ω` of the
global Hölder and Schauder theorems for quasilinear equations from hypotheses on `Ω` alone. -/
theorem exists_eq_and_uniformlyEllipticOn_closure_and_lipschitzOnWith_of_differentiableOn
    [ProperSpace E] (hb : Bornology.IsBounded Ω) (hLip : Ω.IsLipschitzDomain E') {lam Lam : ℝ}
    (hA : ∀ s, UniformlyEllipticOn Ω (fun x => A x s) lam Lam)
    (hAd : ∀ i j, DifferentiableOn ℝ (fun p : E × ℝ => A p.1 p.2 i j) (Ω ×ˢ univ))
    (hdA : ∀ (M : ℝ) (i j : ι), ∃ L : ℝ, ∀ p ∈ Ω ×ˢ Icc (-M) M,
      ‖fderiv ℝ (fun p : E × ℝ => A p.1 p.2 i j) p‖ ≤ L) :
    ∃ A' : E → ℝ → Matrix ι ι ℝ, (∀ x ∈ Ω, A' x = A x) ∧
      (∀ s, UniformlyEllipticOn (closure Ω) (fun x => A' x s) lam Lam) ∧
      (∀ M : ℝ, ∃ K : ℝ≥0, ∀ s ∈ Icc (-M) M,
        LipschitzOnWith K (fun x => matrixBilinearForm (A' x s)) (closure Ω)) ∧
      ∀ M : ℝ, ∃ L : ℝ≥0, ∀ x ∈ closure Ω,
        LipschitzOnWith L (fun s => matrixBilinearForm (A' x s)) (Icc (-M) M) := by
  have h := exists_lipschitzOnWith_apply_apply_of_differentiableOn hb hLip hA hAd hdA
  choose Kx hKx using fun M i j => (h M i j).1
  choose Ls hLs using fun M i j => (h M i j).2
  -- **The extension**: each entry is extended to `closure Ω` by its limit along `Ω`.
  have hext : ∀ (M s : ℝ), s ∈ Icc (-M) M → ∀ i j,
      EqOn (extendFrom Ω fun y => A y s i j) (fun y => A y s i j) Ω ∧
        HolderOnWith (Kx M i j) 1 (extendFrom Ω fun y => A y s i j) (closure Ω) :=
    fun M s hs i j => (hKx M i j s hs).holderOnWith.extendFrom_closure one_pos
  have habs : ∀ s : ℝ, s ∈ Icc (-|s|) |s| := fun s => abs_le.1 le_rfl
  refine ⟨fun x s => Matrix.of fun i j => extendFrom Ω (fun y => A y s i j) x,
    fun x hx => funext fun s => Matrix.ext fun i j => (hext _ s (habs s) i j).1 hx, fun s => ?_,
    fun M => ⟨∑ i, ∑ j, Kx M i j, fun s hs => holderOnWith_one.1
      (holderOnWith_matrixBilinearForm_of_forall fun i j => (hext M s hs i j).2)⟩,
    fun M => ⟨∑ i, ∑ j, Ls M i j, fun x hx => holderOnWith_one.1
      (holderOnWith_matrixBilinearForm_of_forall fun i j => ?_)⟩⟩
  · -- Ellipticity is a closed condition, and the extension is continuous on `closure Ω`.
    refine ((hA s).congr fun x hx => Matrix.ext fun i j => (hext _ s (habs s) i j).1 hx)
      |>.closure_of_continuousOn ?_
    exact (holderOnWith_matrixBilinearForm_of_forall fun i j =>
      (hext _ s (habs s) i j).2).continuousOn one_pos
  · -- The Lipschitz bound in `s` passes to the limit along `Ω`.
    have := mem_closure_iff_nhdsWithin_neBot.1 hx
    refine holderOnWith_one.2 (LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_)
    exact le_of_tendsto (((hKx _ i j s (habs s)).holderOnWith.tendsto_extendFrom one_pos hx).dist
      ((hKx _ i j t (habs t)).holderOnWith.tendsto_extendFrom one_pos hx))
      (eventually_nhdsWithin_of_forall fun y hy => (hLs M i j y hy).dist_le_mul s hs t ht)

end CoefficientExtension

end PDE

end TauCeti
