/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.InteriorRegularity
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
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

Both hypotheses hold for `a` Lipschitz on `Ω`, the setting of the roadmap, and for `a` symmetric,
when `a - aₛ = 0`; in the symmetric case these are the statements
`TauCeti.PDE.exists_memLp_hasWeakLineDerivOn_valueL_energyFormH1_of_isSymm` and
`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_of_isSymm`. As there, no regularity of `∂Ω`, no
boundedness of `Ω` and no sign condition on `c` is needed.

## The argument

The second energy estimate, which gives `∂ₜu ∈ L²(t₀, t₁; L²(Ω))`, tests the equation against
`∂ₜu`, and it needs the symmetry of the principal part: `∫ a ∇u · ∇∂ₜu` is
`(1/2) d/dt ∫ a ∇u · ∇u` only for symmetric `a`. The antisymmetric part `K = a - aₛ` is a drift:
for `K` with Lipschitz entries and bounded row divergence `gᵢ = ∑ⱼ ∂ⱼ Kᵢⱼ`,
`∫ K ∇u · ∇v = ∫ ⟪g, ∇u⟫ v` on `H¹(Ω) × H¹₀(Ω)` (`TauCeti.PDE.energyFormH1_eq_of_transpose_eq_neg`).
Rademacher's theorem gives `g` almost everywhere, and the Lipschitz constant `L` of `K` bounds it
by `n² L`. So `u` is a weak solution of the equation with the symmetric principal coefficient `aₛ`,
which is uniformly elliptic with the same constants, the bounded drift `b + g` and the same `c`,
and the theorems for symmetric coefficients apply to it.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §7.1.3, Theorem 5, stated there for
  smooth time-independent coefficients, symmetric or not, and a smooth boundary.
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

omit [mu.IsAddHaarMeasure] in
/-- The row divergence `gᵢ = ∑ⱼ ∂ⱼ Kᵢⱼ` of a matrix field whose entries are `L`-Lipschitz on `Ω` is
measurable and bounded on `Ω` by `n² L`. -/
private theorem exists_rowDivergence {K : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {L : ℝ≥0}
    (hK : ∀ i j, LipschitzOnWith L (fun x => K x i j) Omega) :
    ∃ g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, AEStronglyMeasurable g (mu.restrict Omega) ∧
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖g x‖ ≤ Fintype.card ι ^ 2 * L) ∧
      ∀ x i, g x i = ∑ j, fderiv ℝ (fun y => K y i j) x (EuclideanSpace.single j 1) := by
  refine ⟨fun x => (EuclideanSpace.equiv ι ℝ).symm fun i =>
      ∑ j, fderiv ℝ (fun y => K y i j) x (EuclideanSpace.single j 1),
    ((EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.2 fun i => Finset.measurable_fun_sum _ fun j _ =>
        measurable_fderiv_apply_const ℝ _ _)).aestronglyMeasurable, fun x hx => ?_,
    fun x i => by simp⟩
  -- Each partial derivative is bounded by the Lipschitz constant.
  have hentry : ∀ i j, ‖fderiv ℝ (fun y => K y i j) x (EuclideanSpace.single j 1)‖ ≤ L :=
    fun i j => ((fderiv ℝ (fun y => K y i j) x).le_opNorm _).trans <| by
      simpa using norm_fderiv_le_of_lipschitzOn ℝ (Omega.isOpen.mem_nhds hx) (hK i j)
  refine (PiLp.norm_le_sum_norm _).trans ?_
  calc ∑ i, ‖((EuclideanSpace.equiv ι ℝ).symm fun i =>
        ∑ j, fderiv ℝ (fun y => K y i j) x (EuclideanSpace.single j 1)) i‖
      ≤ ∑ _i : ι, ∑ _j : ι, (L : ℝ) := Finset.sum_le_sum fun i _ => by
        calc _ = ‖∑ j, fderiv ℝ (fun y => K y i j) x (EuclideanSpace.single j 1)‖ := by simp
          _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hentry i j)
    _ = Fintype.card ι ^ 2 * L := by
        simp [Finset.sum_const, Finset.card_univ, sq, mul_assoc]

/-- **The antisymmetric part of the principal coefficient is a bounded drift.** If the
antisymmetric part `a - aₛ` of `a` is Lipschitz on `Ω`, there is a measurable field `g`, bounded on
`Ω`, such that on `H¹(Ω) × H¹₀(Ω)` the energy form of `(a, b, c)` is that of `(aₛ, b + g, c)`, with
`aₛ = (a + aᵀ) / 2` the symmetric part of `a`. The field `g` is the row divergence of `a - aₛ`. -/
private theorem exists_energyFormH1_eq_coefficientSymmetricPart
    (hS : AEStronglyMeasurable (fun x => coefficientSymmetricPart (a x)) (mu.restrict Omega))
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {L : ℝ≥0}
    (hL : LipschitzOnWith L (fun x => matrixBilinearForm (a x - coefficientSymmetricPart (a x)))
      Omega)
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) :
    ∃ g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, AEStronglyMeasurable g (mu.restrict Omega) ∧
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖g x‖ ≤ Fintype.card ι ^ 2 * L) ∧
      ∀ (u : W1p mu Omega 2) (v : W1p0 mu Omega 2),
        energyFormH1 a b c u (v : W1p mu Omega 2) =
          energyFormH1 (fun x => coefficientSymmetricPart (a x)) (b + g) c u
            (v : W1p mu Omega 2) := by
  set S : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun x => coefficientSymmetricPart (a x)
  set K : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun x => a x - S x
  -- The entries of `K = a - aₛ` are `L`-Lipschitz on `Ω`, since an entry of a matrix is bounded by
  -- the norm of its bilinear form.
  have hKij : ∀ i j, LipschitzOnWith L (fun x => K x i j) Omega := fun i j => by
    have hentry : ∀ M : Matrix ι ι ℝ, |M i j| ≤ ‖matrixBilinearForm M‖ := fun M => by
      have h := (matrixBilinearForm M).le_opNorm₂ (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)
      rw [matrixBilinearForm_apply] at h
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hxy := hL.dist_le_mul x hx y hy
    rw [dist_eq_norm, ← matrixBilinearForm_sub] at hxy
    rw [Real.dist_eq, ← Matrix.sub_apply]
    exact (hentry (K x - K y)).trans hxy
  obtain ⟨g, hgm, hgb, hgi⟩ := exists_rowDivergence (mu := mu) hKij
  have hKb : ∀ x ∈ Omega, ‖matrixBilinearForm (K x)‖ ≤ Lam + Lam := fun x hx => by
    rw [matrixBilinearForm_sub]
    exact (norm_sub_le (matrixBilinearForm (a x)) (matrixBilinearForm (S x))).trans
      (add_le_add (hell.opNorm_matrixBilinearForm_le hx)
        (hell.coefficientSymmetricPart.opNorm_matrixBilinearForm_le hx))
  have hcoeff : MemLp (fun x => energyIntegrand (S x) (b x) (c x)) ⊤ (mu.restrict Omega) :=
    memLp_energyIntegrand_of_bounds hell.upper_nonneg hS hb hc
      (fun x hx => hell.coefficientSymmetricPart.upper_bound hx) hb_bound hc_bound
  refine ⟨g, hgm, hgb, fun u v => ?_⟩
  have haSK : a = S + K := funext fun x => by simp [K]
  rw [haSK]
  exact energyFormH1_add_eq_of_transpose_eq_neg hcoeff
    (fun i j _ _ => ⟨L, Omega, self_mem_nhdsWithin, hKij i j⟩)
    (fun x _ => transpose_sub_coefficientSymmetricPart_eq_neg (a x))
    (ae_of_all _ fun x i => hgi x i) hKb
    (ae_restrict_of_forall_mem Omega.isOpen.measurableSet hgb) u v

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
  obtain ⟨g, hgm, hgb, hform⟩ :=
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
  obtain ⟨g, hgm, hgb, hform⟩ := exists_energyFormH1_eq_coefficientSymmetricPart
    ((continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn).aestronglyMeasurable
      Omega.isOpen.measurableSet) hell hL hb hc hb_bound hc_bound
  exact exists_memLp_lowerOrder_eq_restrictL_of_isSymm hell.coefficientSymmetricPart hK
    (ae_of_all _ fun x => coefficientSymmetricPart_isSymm (a x)) (hb.add hgm) hc
    (fun x hx => (norm_add_le (b x) (g x)).trans (add_le_add (hb_bound x hx) (hgb x hx)))
    hc_bound hF h hu hu' (heq.mono fun t ht v => hform (u t) v ▸ ht v) hw hae h₀ hV hVΩ

end PDE

end TauCeti
