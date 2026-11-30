/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.InteriorRegularity
import TauCeti.Analysis.PDE.EnergyForm.Antisymmetric
import TauCeti.Topology.Instances.Matrix

/-!
# Improved regularity for parabolic equations with nonsymmetric principal coefficients

Let `Ω ⊆ ℝⁿ` be open and let `L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` have coefficients independent of
time, with `a` uniformly elliptic on `Ω` but not necessarily symmetric, and `b`, `c` bounded and
measurable. Let `u` be a weak solution of

`∂ₜu + L u = F` in `(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, `u(t₀) = u₀`,

with `F ∈ L²(t₀, t₁; L²(Ω))` and `u₀ ∈ H¹₀(Ω)`. Write `aₛ = (a + aᵀ) / 2` for the symmetric part of
`a` (`TauCeti.PDE.coefficientSymmetricPart`), so that `a - aₛ = (a - aᵀ) / 2` is its antisymmetric
part. This file proves the improved regularity of Evans, §7.1.3, Theorem 5, without assuming `a`
symmetric, when `a - aₛ` is Lipschitz on `Ω`:

* `∂ₜu ∈ L²(t₀, t₁; L²(Ω))`, and `u` has a representative continuous on `[t₀, t₁]` with values in
  `H¹₀(Ω)` starting at `u₀`, so `u ∈ L^∞(t₀, t₁; H¹₀(Ω))`
  (`TauCeti.PDE.exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_lipschitzOnWith`);
* if moreover `aₛ` is locally Lipschitz on `Ω`, then `u ∈ L²(t₀, t₁; H²_loc(Ω))`: on every open
  `V` whose closure is compact and contained in `Ω`, `u ∈ L²(t₀, t₁; H²(V))`
  (`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_of_lipschitzOnWith`).

Both hypotheses hold for `a` Lipschitz on `Ω`. For `a` symmetric on `Ω` the first is trivial
(`a - aₛ = 0`), and the statements reduce to
`TauCeti.PDE.exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm` and
`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_of_isSymm`, the `H²` one still requiring `a`
locally Lipschitz. As there, no regularity of `∂Ω`, no boundedness of `Ω` and no sign condition
on `c` is needed.

## The argument

The second energy estimate, which gives `∂ₜu ∈ L²(t₀, t₁; L²(Ω))`, tests the equation against
`∂ₜu`, and it needs the symmetry of the principal part: `∫ a ∇u · ∇∂ₜu` is
`(1/2) d/dt ∫ a ∇u · ∇u` only for symmetric `a`. The antisymmetric part `K = a - aₛ` is a drift:
for `K` with Lipschitz entries and bounded row divergence `gᵢ = ∑ⱼ ∂ⱼ Kᵢⱼ`,
`∫ K ∇u · ∇v = ∫ ⟪g, ∇u⟫ v` on `H¹(Ω) × H¹₀(Ω)` (`TauCeti.PDE.energyFormH1_eq_of_transpose_eq_neg`).
Rademacher's theorem gives `g` almost everywhere, and the Lipschitz constant `L` of `K` bounds it
by `n² L`. So `u` is a weak solution of the equation with the symmetric principal coefficient
`aₛ`, which is uniformly elliptic with the same constants, the bounded drift `b + g` and the same
`c` (`TauCeti.PDE.exists_energyFormH1_eq_coefficientSymmetricPart`), and the theorems for
symmetric coefficients apply to it.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §7.1.3, Theorem 5, stated there for
  smooth, time-independent, symmetric coefficients and a smooth boundary; this file removes the
  symmetry assumption.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace NNReal Topology ENNReal Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)} {t₀ t₁ lam Lam beta gamma : ℝ}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- **Time regularity for the parabolic Dirichlet problem with a nonsymmetric principal
coefficient** (Evans, §7.1.3, Theorem 5). Let the coefficients of
`L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` be independent of time, with `a` measurable and uniformly
elliptic on `Ω`, its antisymmetric part `a - aₛ = (a - aᵀ) / 2` Lipschitz on `Ω` in the operator
norm of the bilinear forms, and `b`, `c` bounded and measurable. Let `u` be a weak solution of
`∂ₜu + L u = F` in `(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, with forcing
`F ∈ L²(t₀, t₁; L²(Ω))`, whose continuous `L²(Ω)`-valued representative starts at `u₀ ∈ H¹₀(Ω)`.
Then `∂ₜu ∈ L²(t₀, t₁; L²(Ω))`: the `L²(Ω)`-valued map `t ↦ u(t)` has a weak time derivative
`d ∈ L²(t₀, t₁; L²(Ω))`, which represents `u'` through the `L²(Ω)` pairing, and `u` has a
representative continuous on `[t₀, t₁]` with values in `H¹₀(Ω)` that starts at `u₀`; in particular
`u ∈ L^∞(t₀, t₁; H¹₀(Ω))`. No regularity of `∂Ω`, no continuity of the symmetric part of `a`, no
boundedness of `Ω` and no sign condition on `c` is needed. -/
theorem exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_lipschitzOnWith
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {L : ℝ≥0}
    (hL : LipschitzOnWith L (fun x => matrixBilinearForm (a x - coefficientSymmetricPart (a x)))
      Omega)
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 a b c (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀) :
    ∃ d : ℝ → Lp ℝ 2 (mu.restrict Omega), MemLp d 2 (volume.restrict (Ioo t₀ t₁)) ∧
      HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ (fun t => W1p0.valueL (u t)) d 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
        u' t v = ⟪d t, W1p0.valueL v⟫_ℝ) ∧
      ∃ v : ℝ → W1p0 mu Omega 2, ContinuousOn v (Icc t₀ t₁) ∧
        u =ᵐ[volume.restrict (Ioo t₀ t₁)] v ∧ v t₀ = u₀ := by
  have hS : AEStronglyMeasurable (fun x => coefficientSymmetricPart (a x)) (mu.restrict Omega) := by
    simp_rw [coefficientSymmetricPart_def]
    exact ((continuous_id.add continuous_id.matrix_transpose).const_smul
      (1 / 2 : ℝ)).comp_aestronglyMeasurable ha
  obtain ⟨g, hgm, hgb, -, hform⟩ :=
    exists_energyFormH1_eq_coefficientSymmetricPart hS hell hL hb hc hb_bound hc_bound
  exact exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm hS (hb.add hgm) hc
    hell.coefficientSymmetricPart (ae_of_all _ fun x => coefficientSymmetricPart_isSymm (a x))
    (fun x hx => (norm_add_le (b x) (g x)).trans (add_le_add (hb_bound x hx) (hgb x hx)))
    hc_bound hF h hu hu' (heq.mono fun t ht v => hform (u t) v ▸ ht v) hw hae h₀

/-- **Interior `H²` regularity in space for the parabolic Dirichlet problem with a nonsymmetric
principal coefficient** (Evans, §7.1.3, Theorem 5, in its interior form). Let the coefficients of
`L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` be independent of time, with `a` uniformly elliptic on `Ω`, its
symmetric part `aₛ = (a + aᵀ) / 2` locally Lipschitz on `Ω` and its antisymmetric part `a - aₛ`
Lipschitz on `Ω`, both in the operator norm of the bilinear forms, as when `a` is Lipschitz on `Ω`,
and `b`, `c` bounded and measurable. Let `u` be a weak solution of
`∂ₜu + L u = F` in `(t₀, t₁) × Ω`, `u = 0` on `(t₀, t₁) × ∂Ω`, with forcing
`F ∈ L²(t₀, t₁; L²(Ω))`, whose continuous `L²(Ω)`-valued representative starts at `u₀ ∈ H¹₀(Ω)`.
Then `u ∈ L²(t₀, t₁; H²_loc(Ω))`: on every open `V` whose closure is compact and contained in `Ω`
there is a family `t ↦ U(t) ∈ W^{2,2}(V)` in `L²(t₀, t₁)` whose first-order part is the
restriction of `u(t)` to `V` for almost every `t`. No regularity of `∂Ω`, no boundedness of `Ω`
and no sign condition on `c` is needed. -/
theorem exists_memLp_lowerOrder_eq_restrictL_of_lipschitzOnWith
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LocallyLipschitzOn (Omega : Set (EuclideanSpace ℝ ι))
      fun x => matrixBilinearForm (coefficientSymmetricPart (a x)))
    {L : ℝ≥0}
    (hL : LipschitzOnWith L (fun x => matrixBilinearForm (a x - coefficientSymmetricPart (a x)))
      Omega)
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    {F : ℝ → Lp ℝ 2 (mu.restrict Omega)} (hF : MemLp F 2 (volume.restrict (Ioo t₀ t₁)))
    {u₀ : W1p0 mu Omega 2} {u : ℝ → W1p0 mu Omega 2} {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)}
    {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 a b c (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ⟪F t, W1p0.valueL v⟫_ℝ)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL u₀)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : ℝ → Wkp mu V 2 2, MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), Wkp.lowerOrder 1 (U t) =
        W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ))
          (u t : W1p mu Omega 2) := by
  obtain ⟨g, hgm, hgb, -, hform⟩ := exists_energyFormH1_eq_coefficientSymmetricPart
    ((continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn).aestronglyMeasurable
      Omega.isOpen.measurableSet) hell hL hb hc hb_bound hc_bound
  exact exists_memLp_lowerOrder_eq_restrictL_of_isSymm hell.coefficientSymmetricPart hK
    (ae_of_all _ fun x => coefficientSymmetricPart_isSymm (a x)) (hb.add hgm) hc
    (fun x hx => (norm_add_le (b x) (g x)).trans (add_le_add (hb_bound x hx) (hgb x hx)))
    hc_bound hF h hu hu' (heq.mono fun t ht v => hform (u t) v ▸ ht v) hw hae h₀ hV hVΩ

end PDE

end TauCeti
