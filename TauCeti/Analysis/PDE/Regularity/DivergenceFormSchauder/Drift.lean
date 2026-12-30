/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.DataEstimate
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.LowerOrder
import TauCeti.Analysis.PDE.EnergyForm.SmallDrift
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.ZeroBoundary
import TauCeti.Analysis.PDE.MaximumPrinciple.InverseCoercive
import TauCeti.Analysis.PDE.Regularity.FrozenCoefficient
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global `C^{1,β}` well-posedness for divergence-form equations with a drift of any size

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,α}` boundary, given by rigid graph charts at its
frontier points, and consider the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f - div G` in `Ω`, `u = g` on `∂Ω`,

with `a` uniformly elliptic and `α`-Hölder on `closure Ω`, `b` and `c` bounded and measurable, `G`
and the gradient of `g` `α`-Hölder on `closure Ω`, and `f ∈ L^q(Ω)`. This file extends the global
`C^{1,β}` theory of `TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.DataEstimate` from
`b = 0` to a bounded drift `b`. The drift may be arbitrarily large compared with the ellipticity
constant `λ`, so the energy form need not be coercive on `H¹₀(Ω)`.

* **Well-posedness** (Gilbarg–Trudinger, Theorem 8.34, with the estimate of Theorem 8.33). For
  `c ≥ 0`, `0 < β < 1`, `β ≤ α` and `β ≤ 1 - (n + 1) / q` there is exactly one weak solution
  `u ∈ H¹(Ω)`. It is essentially bounded, and `|u - g|`, `‖u - g‖_{H¹(Ω)}`, the supremum of `∇u` and
  its `β`-Hölder constant on `closure Ω` are all at most

  `C ((K_G + ‖f‖_{L^q(Ω)}) / λ + K_g + M_g + Γ ‖g‖_{L^∞(Ω)})`.

  Here `K_G` and `K_g` are Hölder constants of `G` and `∇g`, `M_g` bounds `|∇g|`, `0 ≤ c ≤ Γ λ`, and
  `C` depends on the drift only through a number `B` with `|b| ≤ B λ`
  (`TauCeti.PDE.existsUnique_energyFormH1_eq_and_holderOnWith_gradient_closure_of_drift`).
* **Inverse-coercive coefficients.** The same with the almost-everywhere inverse-coercive hypothesis
  `TauCeti.PDE.IsUniformlyEllipticAE` on `Ω`: this is the theorem above with the suffix
  `_of_isUniformlyEllipticAE`.
* **The estimate without a sign condition on `c`** (Gilbarg–Trudinger, Theorem 8.33). For
  `|c| ≤ Γ λ` every essentially bounded weak solution satisfies the same bounds with
  `‖u‖_{L^∞(Ω)}` in place of `‖g‖_{L^∞(Ω)}`
  (`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_drift`).

## The argument

Let `u₀` be the solution of the problem without drift, whose gradient is bounded by the data. Then
`u = u₀ + w`, where `w ∈ H¹₀(Ω)` solves the equation with drift and the bounded datum
`-⟪b, ∇u₀⟫`. So it is enough to solve

`-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw + c w = h`, `w ∈ H¹₀(Ω)`, for `h ∈ L^∞(Ω)`,

with bounds by `‖h‖_∞ / λ`.

* *The a priori bound.* Suppose that `∇w` is bounded. Since `w` solves the equation without drift
  with the datum `h - ⟪b, ∇w⟫`, the theory without drift at the finite exponent `r = 2 (n + 1)`
  gives `‖∇w‖_∞ ≤ C (‖h‖_{L^r} / λ + B ‖∇w‖_{L^r})`. Interpolation between `L²` and `L^∞`
  (`MeasureTheory.eLpNorm_le_two_mul_add_of_eLpNorm_le_add_mul`) absorbs the last term, whatever the
  size of `B`, and leaves `‖∇w‖_{L²}`. The `H¹` bound for zero boundary values
  (`TauCeti.PDE.exists_ae_abs_value_le_and_norm_le_of_mem_w1p0Submodule`), which holds for a drift
  of any size, controls it by the datum.
* *Existence.* Let `S` be the Lax–Milgram solution operator without drift. Then `S h` solves the
  equation with the drift `t b` and the datum `h + t ⟪b, ∇(S h)⟫`. The a priori bound, uniform in
  `0 ≤ t ≤ 1`, and the method of continuity
  (`ContinuousLinearMap.surjective_id_add_of_forall_norm_le`) show that
  `h ↦ h + ⟪b, ∇(S h)⟫` maps `L^∞(Ω)` onto itself.
* *The Hölder bound.* With `∇w` bounded, the datum `h - ⟪b, ∇w⟫` is bounded, and the theory without
  drift applies to `w` once more, now with the exponent `β`.

Uniqueness is the weak maximum principle
(`TauCeti.PDE.IsUniformlyEllipticAE.eq_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`).

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer 2001, Theorems 5.2, 8.3, 8.16, 8.33 and 8.34.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0}
  {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {ratio M : ℝ} {Γ B : ℝ≥0}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {c h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka : ℝ≥0} {lam Lam : ℝ}

/-! ### The coefficients and the drift term -/

/-- The hypotheses on the coefficients `a`, `b`, `c` in this file, collected for the private lemmas
below. The constants are normalized by `λ`: `Λ ≤ ratio · λ`, `K_a ≤ M λ`, `‖b‖ ≤ B λ` and
`0 ≤ c ≤ Γ λ`. -/
private structure IsDriftCoefficient (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (α : ℝ≥0)
    (ratio M : ℝ) (B Γ : ℝ≥0)
    (a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (Ka : ℝ≥0) (lam Lam : ℝ) : Prop where
  ell : UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) a lam Lam
  le_ratio : Lam ≤ ratio * lam
  holder_a : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _))
  Ka_le : (Ka : ℝ) ≤ M * lam
  meas_b : AEStronglyMeasurable b (volume.restrict (Ω : Set _))
  norm_b_le : ∀ x ∈ (Ω : Set _), ‖b x‖ ≤ B * lam
  meas_c : AEStronglyMeasurable c (volume.restrict (Ω : Set _))
  c_nonneg : ∀ x ∈ (Ω : Set _), 0 ≤ c x
  c_le : ∀ x ∈ (Ω : Set _), c x ≤ Γ * lam

namespace IsDriftCoefficient

private theorem ell_on (H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam) :
    UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam :=
  H.ell.mono_set subset_closure

private theorem norm_c_le (H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam) :
    ∀ x ∈ (Ω : Set _), ‖c x‖ ≤ Γ * lam := fun x hx => by
  rw [Real.norm_of_nonneg (H.c_nonneg x hx)]
  exact H.c_le x hx

private theorem memLp_b (H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam) :
    MemLp b ⊤ (volume.restrict (Ω : Set _)) :=
  memLp_top_of_bound H.meas_b _ ((ae_restrict_mem Ω.isOpen.measurableSet).mono H.norm_b_le)

private theorem memLp_c (H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam) :
    MemLp c ⊤ (volume.restrict (Ω : Set _)) :=
  memLp_top_of_bound H.meas_c _ ((ae_restrict_mem Ω.isOpen.measurableSet).mono H.norm_c_le)

private theorem meas_a (H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam) (hα : 0 < α) :
    AEStronglyMeasurable a (volume.restrict (Ω : Set _)) :=
  aestronglyMeasurable_of_holderOnWith_matrixBilinearForm Ω.isOpen.measurableSet subset_closure
    hα H.holder_a

/-- Shrinking the drift by a factor `t ∈ [0, 1]` preserves the hypotheses. -/
private theorem smul_drift (H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsDriftCoefficient Ω α ratio M B Γ a (t • b) c Ka lam Lam :=
  { H with
    meas_b := H.meas_b.const_smul t
    norm_b_le := fun x hx => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (H.norm_b_le x hx) }

/-- The drift term `⟪b, V⟫` of a field `V ∈ Lᵖ(Ω)` lies in `Lᵖ(Ω)`, with norm at most
`B λ ‖V‖_{Lᵖ}`. -/
private theorem memLp_inner_and_toReal_eLpNorm_le
    (H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam) {p : ℝ≥0∞}
    {V : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hV : MemLp V p (volume.restrict (Ω : Set _))) :
    MemLp (fun x => ⟪b x, V x⟫_ℝ) p (volume.restrict (Ω : Set _)) ∧
      (eLpNorm (fun x => ⟪b x, V x⟫_ℝ) p (volume.restrict (Ω : Set _))).toReal ≤
        B * lam * (eLpNorm V p (volume.restrict (Ω : Set _))).toReal := by
  have hlam := H.ell.pos
  have hm := H.meas_b.inner (𝕜 := ℝ) hV.aestronglyMeasurable
  have hle : ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖⟪b x, V x⟫_ℝ‖ ≤ B * lam * ‖V x‖ :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx =>
      (norm_inner_le_norm _ _).trans (by gcongr; exact H.norm_b_le x hx)
  refine ⟨hV.of_le_mul hm hle, ?_⟩
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hle p)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this

/-- The datum `h - ⟪b, V⟫` of the equation without drift, with its norm. -/
private theorem memLp_sub_inner_and_toReal_eLpNorm_le
    (H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {V : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hh : MemLp h p (volume.restrict (Ω : Set _)))
    (hV : MemLp V p (volume.restrict (Ω : Set _))) :
    MemLp (fun x => h x - ⟪b x, V x⟫_ℝ) p (volume.restrict (Ω : Set _)) ∧
      (eLpNorm (fun x => h x - ⟪b x, V x⟫_ℝ) p (volume.restrict (Ω : Set _))).toReal ≤
        (eLpNorm h p (volume.restrict (Ω : Set _))).toReal +
          B * lam * (eLpNorm V p (volume.restrict (Ω : Set _))).toReal := by
  obtain ⟨hbV, hle⟩ := H.memLp_inner_and_toReal_eLpNorm_le hV
  refine ⟨hh.sub hbV, ?_⟩
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hh.eLpNorm_ne_top, hbV.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (f := h) (g := fun x => ⟪b x, V x⟫_ℝ) hp)
  rw [ENNReal.toReal_add hh.eLpNorm_ne_top hbV.eLpNorm_ne_top] at this
  exact this.trans (by gcongr)

/-- **The drift term as a datum.** A function `w ∈ H¹(Ω)` is a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw + c w = h` if and only if it is one of
`-∂ᵢ(aⁱʲ ∂ⱼw) + c w = h - bⁱ ∂ᵢw`. -/
private theorem forall_energyFormH1_eq_iff
    (H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam) (hα : 0 < α)
    (hh : MemLp h 2 (volume.restrict (Ω : Set _))) (w : W1p volume Ω 2) :
    (∀ v : W1p0 volume Ω 2, energyFormH1 a b c w (v : W1p volume Ω 2) =
        ∫ x in Ω, h x * W1p.value (v : W1p volume Ω 2) x) ↔
      ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 c w (v : W1p volume Ω 2) =
        ∫ x in Ω, (h x - ⟪b x, W1p.gradient w x⟫_ℝ) * W1p.value (v : W1p volume Ω 2) x := by
  refine forall_congr' fun v => ?_
  have hv := Lp.memLp (W1p.value (v : W1p volume Ω 2))
  have hhv : Integrable (fun x => h x * W1p.value (v : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set _)) := hh.integrable_mul hv
  have hbv : Integrable (fun x => ⟪b x, W1p.gradient w x⟫_ℝ * W1p.value (v : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set _)) := (memLp_inner_gradient H.memLp_b w).integrable_mul hv
  simp_rw [sub_mul]
  rw [integral_sub hhv hbv, energyFormH1_eq_energyFormH1_zero_add_setIntegral_inner
      (memLp_energyIntegrand_of_holderOnWith subset_closure H.ell_on hα H.holder_a) H.memLp_b
      H.memLp_c, eq_sub_iff_add_eq]

end IsDriftCoefficient

/-! ### Zero boundary values, without drift -/

/-- The estimates for a function `w ∈ H¹₀(Ω)` with the bound `R`: `|w| ≤ R` almost everywhere,
`‖w‖_{H¹(Ω)} ≤ R`, and `∇w` agrees almost everywhere on `Ω` with a function that is `β`-Hölder with
constant `R` and bounded by `R` on `closure Ω`. -/
private def IsBoundedBy (β : ℝ≥0) (w : W1p volume Ω 2) (R : ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value w x| ≤ R) ∧ ‖w‖ ≤ R ∧
    ∃ k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      ⇑(W1p.gradient w) =ᵐ[volume.restrict Ω] k ∧
      HolderOnWith R.toNNReal β k (closure (Ω : Set _)) ∧
      ∀ y ∈ closure (Ω : Set _), ‖k y‖ ≤ R

private theorem IsBoundedBy.mono {w : W1p volume Ω 2} {R R' : ℝ} (hw : IsBoundedBy β w R)
    (hR : R ≤ R') : IsBoundedBy β w R' := by
  obtain ⟨hval, hnorm, k, hk, hK, hM⟩ := hw
  exact ⟨hval.mono fun x hx => hx.trans hR, hnorm.trans hR, k, hk,
    hK.mono_const (Real.toNNReal_le_toNNReal hR), fun y hy => (hM y hy).trans hR⟩

/-- A field that agrees almost everywhere on `Ω` with a function bounded by `R ≥ 0` on `closure Ω`
is essentially bounded, by `R`. -/
private theorem memLp_top_and_toReal_eLpNorm_le_of_ae_eq
    {V k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 ≤ R)
    (hV : AEStronglyMeasurable V (volume.restrict (Ω : Set _)))
    (hk : V =ᵐ[volume.restrict Ω] k) (hkR : ∀ y ∈ closure (Ω : Set _), ‖k y‖ ≤ R) :
    MemLp V ⊤ (volume.restrict (Ω : Set _)) ∧
      (eLpNorm V ⊤ (volume.restrict (Ω : Set _))).toReal ≤ R := by
  have hle : ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖V x‖ ≤ R := by
    filter_upwards [hk, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx]
    exact hkR x (subset_closure hxΩ)
  exact ⟨memLp_top_of_bound hV R hle,
    (toReal_eLpNorm_top_le_max_of_ae_bound hV hle).trans_eq (max_eq_left hR)⟩

/-- `C` bounds the weak solutions `w ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼw) + c w = h` by
`C ‖h‖_{L^q(Ω)} / λ`, uniformly over the coefficients of this file. -/
private def IsDriftFreeBound (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (α β : ℝ≥0)
    (q : ℝ≥0∞) (ratio M : ℝ) (B Γ : ℝ≥0) (C : ℝ) : Prop :=
  ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {c h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka : ℝ≥0} {lam Lam : ℝ} {w : W1p volume Ω 2},
    IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam →
    MemLp h q (volume.restrict (Ω : Set _)) → w ∈ w1p0Submodule volume Ω 2 →
    (∀ v : W1p0 volume Ω 2, energyFormH1 a 0 c w (v : W1p volume Ω 2) =
      ∫ x in Ω, h x * W1p.value (v : W1p volume Ω 2) x) →
    IsBoundedBy β w (C * ((eLpNorm h q (volume.restrict (Ω : Set _))).toReal / lam))

/-- The bound for zero boundary values without drift: the case `g = 0`, `G = 0` of
`TauCeti.PDE.existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure`. -/
private theorem exists_isDriftFreeBound (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞}
    (hq : q ≠ 0) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) (B Γ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ IsDriftFreeBound Ω α β q ratio M B Γ C := by
  obtain ⟨C, hC, H⟩ := existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure
    hβ hβ1 hβα hq hβq hΩ hchart ratio M Γ
  refine ⟨C, hC, fun {a b c h Ka lam Lam w} hco hh hw0 hw => ?_⟩
  have hz : ⇑(W1p.value (0 : W1p volume Ω 2)) =ᵐ[volume.restrict Ω] 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  obtain ⟨-, hval, hnorm, k, hk⟩ := (H (g := 0) (G := 0) (Dg := 0) (KG := 0) (Kg := 0) (Mg := 0)
    hco.ell hco.le_ratio hco.holder_a hco.Ka_le hco.meas_c hco.c_nonneg hco.c_le
    (HolderWith.zero.holderOnWith _) hh (by rw [map_zero]; exact Lp.coeFn_zero _ _ _)
    (HolderWith.zero.holderOnWith _) (fun _ _ => by simp)).2 w (by rwa [sub_zero])
    fun v => by simpa using hw v
  simp only [NNReal.coe_zero, zero_add, add_zero, eLpNorm_congr_ae hz, eLpNorm_zero,
    ENNReal.toReal_zero, mul_zero, sub_zero] at hval hnorm hk
  refine ⟨?_, hnorm, k, hk⟩
  filter_upwards [hval, hz] with x hx hx0
  rwa [hx0, Pi.zero_apply, sub_zero] at hx

/-! ### The a priori bound with drift -/

/-- **Absorbing the drift term.** If a field `V ∈ L^∞` on a finite measure space satisfies
`‖V‖_∞ ≤ A + K ‖V‖_{L^r}` with `r = 2 (m + 1)`, then `‖V‖_∞ ≤ 2 A + (2 K)^{m + 1} ‖V‖_{L²}`: this
is `MeasureTheory.eLpNorm_le_two_mul_add_of_eLpNorm_le_add_mul` at the exponents `2 ≤ r < ∞`, for
real-valued norms. -/
private theorem toReal_eLpNorm_top_le_of_le_add_mul {X F : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [NormedAddCommGroup F] {V : X → F} {m : ℕ} {A K : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hV : MemLp V ⊤ μ)
    (h : (eLpNorm V ⊤ μ).toReal ≤ A + K * (eLpNorm V ((2 * (m + 1) : ℕ) : ℝ≥0∞) μ).toReal) :
    (eLpNorm V ⊤ μ).toReal ≤ 2 * A + (2 * K) ^ (m + 1) * (eLpNorm V 2 μ).toReal := by
  have hr := (hV.mono_exponent (p := ((2 * (m + 1) : ℕ) : ℝ≥0∞)) le_top).eLpNorm_ne_top
  have h2 := (hV.mono_exponent (p := 2) le_top).eLpNorm_ne_top
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_toReal hV.eLpNorm_ne_top,
    ENNReal.ofReal_add hA (by positivity), ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal hr] at h
  have key := eLpNorm_le_two_mul_add_of_eLpNorm_le_add_mul two_ne_zero (by norm_cast; omega)
    (ENNReal.natCast_lt_top _) hV.eLpNorm_ne_top h
  have hexp : ((2 : ℝ≥0∞)⁻¹.toReal - (⊤ : ℝ≥0∞)⁻¹.toReal) /
      ((((2 * (m + 1) : ℕ) : ℝ≥0∞))⁻¹.toReal - (⊤ : ℝ≥0∞)⁻¹.toReal) = (m + 1 : ℕ) := by
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    push_cast
    field_simp
  rw [hexp, ENNReal.rpow_natCast] at key
  refine (ENNReal.toReal_mono (by finiteness) key).trans_eq ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hA,
    ENNReal.toReal_ofReal hK, ENNReal.toReal_ofNat]

/-- **The energy bound with drift.** A weak solution `w ∈ H¹₀(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw + c w = h` satisfies `‖∇w‖_{L²} ≤ C ‖h‖_{L^∞} / λ`. -/
private theorem exists_toReal_eLpNorm_gradient_two_le (hα : 0 < α)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (ratio M : ℝ) (B Γ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {c h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka : ℝ≥0} {lam Lam : ℝ} {w : W1p volume Ω 2},
      IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam →
      MemLp h ⊤ (volume.restrict (Ω : Set _)) → w ∈ w1p0Submodule volume Ω 2 →
      (∀ v : W1p0 volume Ω 2, energyFormH1 a b c w (v : W1p volume Ω 2) =
        ∫ x in Ω, h x * W1p.value (v : W1p volume Ω 2) x) →
      (eLpNorm (W1p.gradient w) 2 (volume.restrict (Ω : Set _))).toReal ≤
        C * ((eLpNorm h ⊤ (volume.restrict (Ω : Set _))).toReal / lam) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨C, hC, H⟩ := exists_ae_abs_value_le_and_norm_le_of_mem_w1p0Submodule (mu := volume)
    (ι := Fin (n + 1)) (Ω := Ω) (r := 2 * n + 3) (by push_cast; linarith [n.cast_nonneg (α := ℝ)])
    (by push_cast; simp; linarith [n.cast_nonneg (α := ℝ)]) hΩ.measure_lt_top.ne B
  obtain ⟨k, hk⟩ := exists_memLp_and_toReal_eLpNorm_le (E := ℝ)
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (le_top (a := (((2 * n + 3) / 2 : ℝ≥0) : ℝ≥0∞)))
  refine ⟨C * k, by positivity, fun {a b c h Ka lam Lam w} hco hh hw0 hw => ?_⟩
  have hlam := hco.ell.pos
  have hnorm := (H (F := 0) hco.ell_on (hco.meas_a hα) hco.meas_b hco.meas_c hco.norm_b_le
    hco.norm_c_le hco.c_nonneg (hk hh).1 MemLp.zero hw0 fun v => by simpa using hw v).2
  rw [eLpNorm_zero, ENNReal.toReal_zero, add_zero] at hnorm
  rw [← Lp.norm_def]
  refine ((W1p.norm_gradient_le w).trans hnorm).trans ?_
  rw [mul_assoc, ← mul_div_assoc (k : ℝ)]
  gcongr
  exact (hk hh).2

/-- **The a priori bound.** A weak solution `w ∈ H¹₀(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw + c w = h` whose gradient is known to be bounded satisfies
`‖∇w‖_{L^∞} ≤ C ‖h‖_{L^∞} / λ`, with `C` depending on the drift only through `B`. -/
private theorem exists_toReal_eLpNorm_gradient_top_le (hα : 0 < α)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) (B Γ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {c h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka : ℝ≥0} {lam Lam : ℝ} {w : W1p volume Ω 2},
      IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam →
      MemLp h ⊤ (volume.restrict (Ω : Set _)) →
      MemLp (W1p.gradient w) ⊤ (volume.restrict (Ω : Set _)) → w ∈ w1p0Submodule volume Ω 2 →
      (∀ v : W1p0 volume Ω 2, energyFormH1 a b c w (v : W1p volume Ω 2) =
        ∫ x in Ω, h x * W1p.value (v : W1p volume Ω 2) x) →
      (eLpNorm (W1p.gradient w) ⊤ (volume.restrict (Ω : Set _))).toReal ≤
        C * ((eLpNorm h ⊤ (volume.restrict (Ω : Set _))).toReal / lam) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  -- The estimate without drift at the finite exponent `2 (n + 1)`, with a small Hölder exponent.
  obtain ⟨Cr, hCr, Hr⟩ := exists_isDriftFreeBound (β := min α 2⁻¹)
    (q := ((2 * (n + 1) : ℕ) : ℝ≥0∞)) (lt_min hα (by positivity))
    ((min_le_right _ _).trans_lt (by exact_mod_cast (by norm_num : (2⁻¹ : ℝ) < 1)))
    (min_le_left _ _) (by simp) (by
      have h2 : ((min α 2⁻¹ : ℝ≥0) : ℝ) ≤ 2⁻¹ := by exact_mod_cast min_le_right α 2⁻¹
      refine h2.trans_eq ?_
      rw [ENNReal.toReal_natCast]
      push_cast
      field_simp
      norm_num) hΩ hchart ratio M B Γ
  obtain ⟨C₁, hC₁, H₁⟩ := exists_toReal_eLpNorm_gradient_two_le hα hΩ ratio M B Γ
  obtain ⟨k, hk⟩ := exists_memLp_and_toReal_eLpNorm_le (E := ℝ)
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (le_top (a := ((2 * (n + 1) : ℕ) : ℝ≥0∞)))
  refine ⟨2 * (Cr * k) + (2 * (Cr * B)) ^ (n + 1) * C₁, by positivity,
    fun {a b c h Ka lam Lam w} hco hh hgrad hw0 hw => ?_⟩
  have hlam := hco.ell.pos
  set N := (eLpNorm h ⊤ (volume.restrict (Ω : Set _))).toReal
  obtain ⟨hd, hdle⟩ := hco.memLp_sub_inner_and_toReal_eLpNorm_le (by norm_cast; omega)
    (hk hh).1 (hgrad.mono_exponent le_top)
  obtain ⟨-, -, l, hl, -, hlR⟩ := Hr hco hd hw0
    ((hco.forall_energyFormH1_eq_iff hα (hh.mono_exponent le_top) w).1 hw)
  have htop := (memLp_top_and_toReal_eLpNorm_le_of_ae_eq (by positivity)
    (Lp.aestronglyMeasurable _) hl hlR).2
  refine (toReal_eLpNorm_top_le_of_le_add_mul (m := n) (A := Cr * k * (N / lam)) (K := Cr * B)
    (by positivity) (by positivity) hgrad (htop.trans ?_)).trans ?_
  · calc _ ≤ Cr * ((k * N + B * lam * (eLpNorm (W1p.gradient w) ((2 * (n + 1) : ℕ) : ℝ≥0∞)
          (volume.restrict (Ω : Set _))).toReal) / lam) := by
          gcongr
          exact hdle.trans (by gcongr; exact (hk hh).2)
      _ = _ := by field_simp
  · calc _ ≤ 2 * (Cr * k * (N / lam)) + (2 * (Cr * B)) ^ (n + 1) * (C₁ * (N / lam)) := by
          gcongr
          exact H₁ hco hh hw0 hw
      _ = _ := by ring

/-! ### Existence with a bounded gradient -/

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace in
/-- **The solution operator without drift on bounded data.** The Lax–Milgram solution map assigns
to `h ∈ L^∞(Ω)` the weak solution `w ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼw) + c w = h`. -/
private theorem IsDriftCoefficient.exists_linearMap_forall_energyFormH1_eq
    (H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam) (hα : 0 < α)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ S : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) →ₗ[ℝ]
        W1p0 volume Ω 2, ∀ (h) (v : W1p0 volume Ω 2),
      energyFormH1 a 0 c (S h : W1p volume Ω 2) (v : W1p volume Ω 2) =
        ∫ x in Ω, h x * W1p.value (v : W1p volume Ω 2) x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hcoeff := H.ell_on.memLp_energyIntegrand_zero_drift (H.meas_a hα) H.meas_c H.norm_c_le
  have hcoercive := H.ell_on.isCoercive_energyFormH1L0_of_measure_ne_top (b := 0) (H.meas_a hα)
    H.meas_c (fun _ _ => rfl) H.norm_c_le H.c_nonneg hΩ.measure_lt_top.ne hcoeff
  refine ⟨((hcoercive.formSolutionMap (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))).comp
    (Lp.ofExponentLEL ℝ ℝ (le_top : (2 : ℝ≥0∞) ≤ ⊤))).toLinearMap, fun h v => ?_⟩
  have hw : IsWeakSolutionDirichlet a 0 c (Lp.ofExponentLEL ℝ ℝ le_top h)
      (hcoercive.formSolutionMap W1p0.valueL (Lp.ofExponentLEL ℝ ℝ le_top h)) :=
    (isWeakSolutionDirichlet_iff_inner _ _).2 fun v => by
      rw [← energyFormH1L0_apply (b := 0) hcoeff, hcoercive.apply_formSolutionMap,
        W1p0.valueL_apply]
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    (isWeakSolutionDirichlet_iff _ _).1 hw v, Lp.coeFn_ofExponentLEL]

/-- **The drift term of a solution operator.** Let `S` be a linear map from `L^∞(Ω)` to `H¹₀(Ω)`
with `‖∇(S h)‖_∞ ≤ K ‖h‖_∞`. Then `h ↦ ⟪b, ∇(S h)⟫` is a bounded operator on `L^∞(Ω)`. -/
private theorem IsDriftCoefficient.exists_continuousLinearMap_inner_gradient
    (H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam) {K : ℝ}
    (S : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) →ₗ[ℝ] W1p0 volume Ω 2)
    (hS : ∀ h, MemLp (W1p.gradient (S h : W1p volume Ω 2)) ⊤ (volume.restrict (Ω : Set _)) ∧
      (eLpNorm (W1p.gradient (S h : W1p volume Ω 2)) ⊤
        (volume.restrict (Ω : Set _))).toReal ≤ K * ‖h‖) :
    ∃ P : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))), ∀ h,
      P h =ᵐ[volume.restrict Ω] (fun x => ⟪b x, W1p.gradient (S h : W1p volume Ω 2) x⟫_ℝ) := by
  have hlam := H.ell.pos
  have hP (h) := H.memLp_inner_and_toReal_eLpNorm_le (hS h).1
  let P : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) →ₗ[ℝ]
      Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    { toFun := fun h => (hP h).1.toLp _
      map_add' := fun h k => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        rw [map_add, Submodule.coe_add]
        filter_upwards [W1p.gradient_add_ae (S h : W1p volume Ω 2) (S k)] with x hx
        rw [hx, Pi.add_apply, inner_add_right, Pi.add_apply]
      map_smul' := fun r h => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        rw [map_smul, Submodule.coe_smul]
        filter_upwards [W1p.gradient_smul_ae r (S h : W1p volume Ω 2)] with x hx
        rw [hx, Pi.smul_apply, real_inner_smul_right, Pi.smul_apply, smul_eq_mul] }
  have hPapp (h) : P h = (hP h).1.toLp _ := by simp only [P, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨P.mkContinuous (B * lam * K) fun h => ?_, fun h => ?_⟩
  · rw [hPapp, Lp.norm_toLp, mul_assoc _ K]
    exact (hP h).2.trans (by gcongr; exact (hS h).2)
  · rw [LinearMap.mkContinuous_apply, hPapp]
    exact (hP h).1.coeFn_toLp

/-- **Solvability with a bounded gradient, for a drift of any size.** For `h₀ ∈ L^∞(Ω)` there is a
weak solution `w ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw + c w = h₀` with `∇w ∈ L^∞(Ω)`. If `S` is the
solution operator without drift, `S h` solves the equation with drift `t b` and datum
`h + t ⟪b, ∇(S h)⟫`. The a priori bound, uniform in `0 ≤ t ≤ 1`, and the method of continuity show
that `h ↦ h + ⟪b, ∇(S h)⟫` maps `L^∞(Ω)` onto itself. -/
private theorem IsDriftCoefficient.exists_memLp_gradient_top_and_forall_energyFormH1_eq
    (H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam) (hβ : 0 < β) (hβ1 : β < 1)
    (hβα : β ≤ α)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    {h₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hh₀ : MemLp h₀ ⊤ (volume.restrict (Ω : Set _))) :
    ∃ w ∈ w1p0Submodule volume Ω 2,
      MemLp (W1p.gradient w) ⊤ (volume.restrict (Ω : Set _)) ∧
      ∀ v : W1p0 volume Ω 2, energyFormH1 a b c w (v : W1p volume Ω 2) =
        ∫ x in Ω, h₀ x * W1p.value (v : W1p volume Ω 2) x := by
  have hα := hβ.trans_le hβα
  have hlam := H.ell.pos
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨S, hS⟩ := H.exists_linearMap_forall_energyFormH1_eq hα hΩ
  obtain ⟨C₀, hC₀, H₀⟩ := exists_isDriftFreeBound hβ hβ1 hβα ENNReal.top_ne_zero
    (by simpa using hβ1.le) hΩ hchart ratio M B Γ
  obtain ⟨C, -, HC⟩ := exists_toReal_eLpNorm_gradient_top_le hα hΩ hchart ratio M B Γ
  have hgrad (h) : MemLp (W1p.gradient (S h : W1p volume Ω 2)) ⊤ (volume.restrict (Ω : Set _)) ∧
      (eLpNorm (W1p.gradient (S h : W1p volume Ω 2)) ⊤ (volume.restrict (Ω : Set _))).toReal ≤
        C₀ / lam * ‖h‖ := by
    obtain ⟨-, -, k, hk, -, hkR⟩ := H₀ H (Lp.memLp h) (S h).property (hS h)
    rw [div_mul_eq_mul_div, mul_div_assoc, Lp.norm_def]
    exact memLp_top_and_toReal_eLpNorm_le_of_ae_eq (by positivity) (Lp.aestronglyMeasurable _) hk
      hkR
  obtain ⟨P, hP⟩ := H.exists_continuousLinearMap_inner_gradient S hgrad
  -- `S h` solves the equation with drift `t b` and datum `h + t P h`.
  have hSt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h) :
      ∀ v : W1p0 volume Ω 2, energyFormH1 a (t • b) c (S h : W1p volume Ω 2) (v : W1p volume Ω 2) =
        ∫ x in Ω, (h + t • P h) x * W1p.value (v : W1p volume Ω 2) x := by
    refine ((H.smul_drift ht).forall_energyFormH1_eq_iff hα
      ((Lp.memLp _).mono_exponent le_top) _).2 fun v => (hS h v).trans (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_add h (t • P h), Lp.coeFn_smul t (P h), hP h] with x h₁ h₂ h₃
    simp only [h₁, h₂, h₃, Pi.add_apply, Pi.smul_apply, real_inner_smul_left, smul_eq_mul,
      add_sub_cancel_right]
  have hPn (h) : ‖P h‖ ≤ B * lam *
      (eLpNorm (W1p.gradient (S h : W1p volume Ω 2)) ⊤ (volume.restrict (Ω : Set _))).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hP h)]
    exact (H.memLp_inner_and_toReal_eLpNorm_le (hgrad h).1).2
  obtain ⟨h, hh⟩ := P.surjective_id_add_of_forall_norm_le (C := B * C) (fun t ht h => by
    have hap := HC (H.smul_drift ht) (Lp.memLp (h + t • P h)) (hgrad h).1 (S h).property (hSt ht h)
    rw [← Lp.norm_def] at hap
    calc ‖P h‖ ≤ B * lam * (C * (‖h + t • P h‖ / lam)) := (hPn h).trans (by gcongr)
      _ = _ := by field_simp) (hh₀.toLp h₀)
  refine ⟨S h, (S h).property, (hgrad h).1, fun v => ?_⟩
  have h₁ := hSt (right_mem_Icc.2 zero_le_one) h v
  rw [add_apply, ContinuousLinearMap.id_apply] at hh
  rw [one_smul, one_smul, hh] at h₁
  exact h₁.trans (integral_congr_ae (hh₀.coeFn_toLp.mono fun x hx => by simp only [hx]))

/-- **Zero boundary values, with drift.** For `h ∈ L^∞(Ω)` the equation
`-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw + c w = h` has a weak solution `w ∈ H¹₀(Ω)` bounded by
`C ‖h‖_{L^∞(Ω)} / λ`. -/
private theorem exists_mem_w1p0Submodule_and_isBoundedBy (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) (B Γ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {c h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka : ℝ≥0} {lam Lam : ℝ},
      IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam →
      MemLp h ⊤ (volume.restrict (Ω : Set _)) →
      ∃ w ∈ w1p0Submodule volume Ω 2,
        (∀ v : W1p0 volume Ω 2, energyFormH1 a b c w (v : W1p volume Ω 2) =
          ∫ x in Ω, h x * W1p.value (v : W1p volume Ω 2) x) ∧
        IsBoundedBy β w (C * ((eLpNorm h ⊤ (volume.restrict (Ω : Set _))).toReal / lam)) := by
  have hα := hβ.trans_le hβα
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨C₀, hC₀, H₀⟩ := exists_isDriftFreeBound hβ hβ1 hβα ENNReal.top_ne_zero
    (by simpa using hβ1.le) hΩ hchart ratio M B Γ
  obtain ⟨C, hC, HC⟩ := exists_toReal_eLpNorm_gradient_top_le hα hΩ hchart ratio M B Γ
  refine ⟨C₀ * (1 + B * C), by positivity, fun {a b c h Ka lam Lam} H hh => ?_⟩
  have hlam := H.ell.pos
  obtain ⟨w, hw0, hgrad, hw⟩ :=
    H.exists_memLp_gradient_top_and_forall_energyFormH1_eq hβ hβ1 hβα hΩ hchart hh
  obtain ⟨hd, hdle⟩ := H.memLp_sub_inner_and_toReal_eLpNorm_le le_top hh hgrad
  refine ⟨w, hw0, hw, (H₀ H hd hw0 ((H.forall_energyFormH1_eq_iff hα
    (hh.mono_exponent le_top) w).1 hw)).mono ?_⟩
  set N := (eLpNorm h ⊤ (volume.restrict (Ω : Set _))).toReal
  calc _ ≤ C₀ * ((N + B * lam * (C * (N / lam))) / lam) := by
        gcongr
        exact hdle.trans (by gcongr; exact HC H hh hgrad hw0 hw)
    _ = _ := by field_simp

/-! ### General boundary values -/

namespace IsBoundedBy

variable {w : W1p volume Ω 2} {R : ℝ}

/-- A correction that is bounded by `R` keeps an essentially bounded function essentially
bounded. -/
private theorem memLp_value_add_top (hw : IsBoundedBy β w R) {u : W1p volume Ω 2}
    (hu : MemLp (W1p.value u) ⊤ (volume.restrict (Ω : Set _))) :
    MemLp (W1p.value (u + w)) ⊤ (volume.restrict (Ω : Set _)) :=
  (hu.add (memLp_top_of_bound (Lp.aestronglyMeasurable _) R hw.1)).ae_eq (W1p.value_add_ae u w).symm

/-- The estimates for `u` with boundary values `g` and for a correction `w ∈ H¹₀(Ω)` add up to
estimates for `u + w`. -/
private theorem add (hw : IsBoundedBy β w R) {u g : W1p volume Ω 2} {S : ℝ}
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hval : ∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value u x - W1p.value g x| ≤ S)
    (hnorm : ‖u - g‖ ≤ S) (hk : ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] k)
    (hK : HolderOnWith S.toNNReal β k (closure (Ω : Set _)))
    (hM : ∀ y ∈ closure (Ω : Set _), ‖k y‖ ≤ S) (hS : 0 ≤ S) :
    (∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value (u + w) x - W1p.value g x| ≤ S + R) ∧
      ‖u + w - g‖ ≤ S + R ∧
      ∃ k' : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient (u + w)) =ᵐ[volume.restrict Ω] k' ∧
        HolderOnWith (S + R).toNNReal β k' (closure (Ω : Set _)) ∧
        ∀ y ∈ closure (Ω : Set _), ‖k' y‖ ≤ S + R := by
  obtain ⟨hwval, hwnorm, l, hl, hL, hN⟩ := hw
  refine ⟨?_, ?_, k + l, (W1p.gradient_add_ae u w).trans (hk.add hl), ?_, fun y hy =>
    (norm_add_le _ _).trans (add_le_add (hM y hy) (hN y hy))⟩
  · filter_upwards [hval, hwval, W1p.value_add_ae u w] with x h₁ h₂ h₃
    rw [h₃, Pi.add_apply, add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  · rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add hnorm hwnorm)
  · rw [Real.toNNReal_add hS ((norm_nonneg w).trans hwnorm)]
    exact hK.add hL

end IsBoundedBy

namespace IsDriftCoefficient

/-- Uniqueness with drift: two weak solutions with the same boundary values agree. -/
private theorem eq_of_forall_energyFormH1_eq
    (H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam) (hα : 0 < α)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {u u' : W1p volume Ω 2} (hsub : u - u' ∈ w1p0Submodule volume Ω 2)
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 a b c u (v : W1p volume Ω 2) = energyFormH1 a b c u' (v : W1p volume Ω 2)) :
    u = u' :=
  have hmem := ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet
  (H.ell_on.isUniformlyEllipticAE Ω.isOpen.measurableSet.nullMeasurableSet)
    |>.eq_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq (H.meas_a hα) H.meas_b H.meas_c
      (hmem.mono H.norm_b_le) (hmem.mono H.norm_c_le) (hmem.mono H.c_nonneg) hΩ.measure_lt_top.ne
      hsub hu

/-- If `u` solves the equation without drift with the right-hand side `ℓ`, and `w` solves the
equation with drift with the datum `-⟪b, ∇u⟫`, then `u + w` solves the equation with drift with the
right-hand side `ℓ`. -/
private theorem forall_energyFormH1_add_eq
    (H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam) (hα : 0 < α)
    {u w : W1p volume Ω 2} {ℓ : W1p0 volume Ω 2 → ℝ}
    (hu : ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 c u (v : W1p volume Ω 2) = ℓ v)
    (hw : ∀ v : W1p0 volume Ω 2, energyFormH1 a b c w (v : W1p volume Ω 2) =
      ∫ x in Ω, -⟪b x, W1p.gradient u x⟫_ℝ * W1p.value (v : W1p volume Ω 2) x)
    (v : W1p0 volume Ω 2) : energyFormH1 a b c (u + w) (v : W1p volume Ω 2) = ℓ v := by
  rw [energyFormH1_add_left (memLp_energyIntegrand_of_bounds H.ell.upper_nonneg (H.meas_a hα)
      H.meas_b H.meas_c (fun _ hx => H.ell_on.upper_bound hx) H.norm_b_le H.norm_c_le), hw v,
    energyFormH1_eq_energyFormH1_zero_add_setIntegral_inner
      (memLp_energyIntegrand_of_holderOnWith subset_closure H.ell_on hα H.holder_a) H.memLp_b
      H.memLp_c, hu v]
  simp only [neg_mul, integral_neg, add_neg_cancel_right]

/-- Moving a zero-order term `d u` to the right-hand side. -/
private theorem forall_energyFormH1_zero_eq_of_mass
    (H : IsDriftCoefficient Ω α ratio M B Γ a b 0 Ka lam Lam) (hα : 0 < α)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {d f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {q : ℝ≥0∞} {u : W1p volume Ω 2}
    {ℓ : W1p0 volume Ω 2 → ℝ}
    (hd : MemLp d ⊤ (volume.restrict (Ω : Set _))) (hnq : (n : ℝ≥0∞) + 1 < q)
    (hf : MemLp f q (volume.restrict (Ω : Set _)))
    (hu : ∀ v : W1p0 volume Ω 2, energyFormH1 a b d u (v : W1p volume Ω 2) =
      ℓ v + ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x)
    (v : W1p0 volume Ω 2) : energyFormH1 a b 0 u (v : W1p volume Ω 2) =
      ℓ v + ∫ x in Ω, (f x - d x * W1p.value u x) * W1p.value (v : W1p volume Ω 2) x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hfv := W1p0.integrable_mul_value_of_memLp hΩ.measure_lt_top.ne (r := n + 1) (by simp) (by
    rw [finrank_euclideanSpace_fin]; push_cast; nlinarith [n.cast_nonneg (α := ℝ)])
    (hf.mono_exponent (by push_cast; exact hnq.le)) v
  have hdv : Integrable (fun x => d x * W1p.value u x * W1p.value (v : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set _)) :=
    (hd.fun_mul (Lp.memLp _) : MemLp (fun x => d x * W1p.value u x) 2 _).integrable_mul (Lp.memLp _)
  have h := hu v
  rw [energyFormH1_eq_energyFormH1_zero_add_setIntegral (memLp_energyIntegrand_of_bounds
    H.ell.upper_nonneg (H.meas_a hα) H.meas_b H.meas_c (fun _ hx => H.ell_on.upper_bound hx)
    H.norm_b_le H.norm_c_le) hd] at h
  simp_rw [sub_mul]
  rw [integral_sub hfv hdv]
  linarith

end IsDriftCoefficient

/-- The size of the data after a zero-order term has been moved to the right-hand side. -/
private theorem add_div_add_le_one_add_mul {K N N' V U G P lam : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hlam : 0 < lam) (hV : 0 ≤ V) (hP : 0 ≤ P) (hU : 0 ≤ G * U)
    (h : N' ≤ N + G * lam * V * U) :
    (K + N') / lam + P ≤ (1 + V) * ((K + N) / lam + P + G * U) := by
  have h₁ : (K + N') / lam ≤ (K + N) / lam + V * (G * U) :=
    calc (K + N') / lam ≤ (K + (N + G * lam * V * U)) / lam := by gcongr
      _ = _ := by field_simp; ring
  have : 0 ≤ V * ((K + N) / lam + P) + G * U := by positivity
  linarith

/-- **The Dirichlet problem with a drift of any size and `c ≥ 0` on a `C^{1,α}` domain is well posed
in `C^{1,β}`, with bounds by the data** (Gilbarg–Trudinger, Theorems 8.33 and 8.34). Let
`Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,α}` boundary: for every frontier point `x` there are
rigid coordinates `e` with `e x = 0` and a `C¹` function `γ` with `γ 0 = 0` and `α`-Hölder
derivative such that, inside a normal cylinder, `Ω` is the region above the graph of `γ`. Let
`0 < β < 1` with `β ≤ α`, let `q > 0` with `β ≤ 1 - (n + 1) / q`, where `(n + 1) / ∞ = 0`, and fix
`ratio`, `M` and `B, Γ ≥ 0`. Then there is a constant `C ≥ 0`, depending only on these data, with
the following property.

Let `a` be uniformly elliptic with constants `λ ≤ Λ ≤ ratio · λ` and `α`-Hölder with constant
`K_a ≤ M λ` on `closure Ω`, let `b` and `c` be measurable with `|b| ≤ B λ` and `0 ≤ c ≤ Γ λ` on `Ω`,
let `G` be `α`-Hölder with constant `K_G` on `closure Ω`, and let `f ∈ L^q(Ω)`. Let `g ∈ H¹(Ω)` have
a gradient that agrees almost everywhere on `Ω` with a function `Dg` that is `α`-Hölder with
constant `K_g` and bounded by `M_g` on `closure Ω`. Then there is exactly one `u ∈ H¹(Ω)` with
`u - g ∈ H¹₀(Ω)` and

`∫_Ω ⟨a ∇u, ∇v⟩ + ∫_Ω ⟨b, ∇u⟩ v + ∫_Ω c u v = ∫_Ω ⟨G, ∇v⟩ + ∫_Ω f v` for every `v ∈ H¹₀(Ω)`,

the weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f - div G` in `Ω`, `u = g` on `∂Ω`. With

`Q = (K_G + ‖f‖_{L^q(Ω)}) / λ + K_g + M_g + Γ ‖g‖_{L^∞(Ω)}`

it is essentially bounded, it satisfies `|u - g| ≤ C Q` almost everywhere in `Ω` and
`‖u - g‖_{H¹(Ω)} ≤ C Q`, and `∇u` agrees almost everywhere on `Ω` with a function that is
`β`-Hölder on `closure Ω`, with Hölder constant and supremum at most `C Q`.

The number `B` may be arbitrarily large. The case `b = 0` is
`TauCeti.PDE.existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure`. -/
theorem existsUnique_energyFormH1_eq_and_holderOnWith_gradient_closure_of_drift
    (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α)
    {q : ℝ≥0∞} (hq : q ≠ 0) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) (B Γ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {b G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → AEStronglyMeasurable b (volume.restrict (Ω : Set _)) →
      (∀ x ∈ (Ω : Set _), ‖b x‖ ≤ B * lam) → AEStronglyMeasurable c (volume.restrict (Ω : Set _)) →
      (∀ x ∈ (Ω : Set _), 0 ≤ c x) → (∀ x ∈ (Ω : Set _), c x ≤ Γ * lam) →
      HolderOnWith KG α G (closure (Ω : Set _)) → MemLp f q (volume.restrict (Ω : Set _)) →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set _)) → (∀ y ∈ closure (Ω : Set _), ‖Dg y‖ ≤ Mg) →
      (∃! u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 ∧
        ∀ v : W1p0 volume Ω 2, energyFormH1 a b c u (v : W1p volume Ω 2) =
          (∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
            ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) ∧
      ∀ u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 →
        (∀ v : W1p0 volume Ω 2, energyFormH1 a b c u (v : W1p volume Ω 2) =
          (∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
            ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) →
        MemLp (W1p.value u) ⊤ (volume.restrict (Ω : Set _)) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value u x - W1p.value g x| ≤
          C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
            Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal)) ∧
        ‖u - g‖ ≤ C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal) ∧
        ∃ k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
          ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] k ∧
          HolderOnWith
            (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
              Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal)).toNNReal
            β k (closure (Ω : Set _)) ∧
          ∀ y ∈ closure (Ω : Set _), ‖k y‖ ≤
            C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
              Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal) := by
  have hα := hβ.trans_le hβα
  obtain ⟨C, hC, HC⟩ := existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure
    hβ hβ1 hβα hq hβq hΩ hchart ratio M Γ
  obtain ⟨C₁, hC₁, H₁⟩ := exists_mem_w1p0Submodule_and_isBoundedBy hβ hβ1 hβα hΩ hchart ratio M B Γ
  refine ⟨C + C₁ * (B * C), by positivity, fun {g a c f b G Dg Ka KG Kg Mg lam Lam} hell hratio hKa
    hKaM hb hbB hc hc0 hcΓ hG hf hgD hDg hMg => ?_⟩
  have H : IsDriftCoefficient Ω α ratio M B Γ a b c Ka lam Lam :=
    ⟨hell, hratio, hKa, hKaM, hb, hbB, hc, hc0, hcΓ⟩
  have hlam := hell.pos
  -- The solution `u₀` without drift.
  obtain ⟨⟨u₀, ⟨hu₀g, hu₀⟩, -⟩, HC⟩ := HC hell hratio hKa hKaM hc hc0 hcΓ hG hf hgD hDg hMg
  obtain ⟨hu₀top, hval₀, hnorm₀, k₀, hk₀, hK₀, hM₀⟩ := HC u₀ hu₀g hu₀
  set Q := (KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
    Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal
  have hQ : 0 ≤ Q := by positivity
  -- The correction `w`, with the datum `-⟪b, ∇u₀⟫`.
  obtain ⟨hgrad₀, hgradle₀⟩ := memLp_top_and_toReal_eLpNorm_le_of_ae_eq (mul_nonneg hC hQ)
    (Lp.aestronglyMeasurable _) hk₀ hM₀
  obtain ⟨hd, hdle⟩ := H.memLp_inner_and_toReal_eLpNorm_le hgrad₀
  obtain ⟨w, hw0, hw, hwb⟩ := H₁ H hd.neg
  replace hwb := hwb.mono (R' := C₁ * (B * C) * Q) (by
    rw [eLpNorm_neg, mul_assoc C₁]
    gcongr
    rw [div_le_iff₀ hlam]
    exact (hdle.trans (mul_le_mul_of_nonneg_left hgradle₀ (by positivity))).trans_eq (by ring))
  have hu := H.forall_energyFormH1_add_eq hα hu₀ hw
  have hug : u₀ + w - g ∈ w1p0Submodule volume Ω 2 := by
    rw [add_sub_right_comm]
    exact (w1p0Submodule volume Ω 2).toSubmodule.add_mem hu₀g hw0
  have huniq (u : W1p volume Ω 2) (hu' : u - g ∈ w1p0Submodule volume Ω 2)
      (hue : ∀ v : W1p0 volume Ω 2, energyFormH1 a b c u (v : W1p volume Ω 2) =
          (∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
            ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) :
      u = u₀ + w :=
    H.eq_of_forall_energyFormH1_eq hα hΩ
      (by simpa using (w1p0Submodule volume Ω 2).toSubmodule.sub_mem hu' hug)
      fun v => (hue v).trans (hu v).symm
  refine ⟨⟨u₀ + w, ⟨hug, hu⟩, fun u hu' => huniq u hu'.1 hu'.2⟩, fun u hu' hue => ?_⟩
  rw [huniq u hu' hue]
  exact ⟨hwb.memLp_value_add_top hu₀top, by
    simpa only [add_mul] using hwb.add hval₀ hnorm₀ hk₀ hK₀ hM₀ (mul_nonneg hC hQ)⟩

/-- **Well-posedness in `C^{1,β}` with a drift, for inverse-coercive coefficients.** This is
`TauCeti.PDE.existsUnique_energyFormH1_eq_and_holderOnWith_gradient_closure_of_drift`
with the ellipticity hypothesis of the divergence-form theory: `a` satisfies
`λ|ξ|² ≤ ⟨a(x)ξ, ξ⟩` and `Λ⁻¹|ξ|² ≤ ⟨a(x)⁻¹ξ, ξ⟩` for almost every `x ∈ Ω`. The constant `C` depends
only on `Ω`, `n`, `α`, `β`, `q`, `B`, `Γ`, a bound `M` for `K_a / λ`, and a bound `ratio` for
`Λ / λ`. -/
theorem
existsUnique_energyFormH1_eq_and_holderOnWith_gradient_closure_of_drift_of_isUniformlyEllipticAE
    (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α)
    {q : ℝ≥0∞} (hq : q ≠ 0) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) (B Γ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {b G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ},
      IsUniformlyEllipticAE volume (Ω : Set _) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → AEStronglyMeasurable b (volume.restrict (Ω : Set _)) →
      (∀ x ∈ (Ω : Set _), ‖b x‖ ≤ B * lam) → AEStronglyMeasurable c (volume.restrict (Ω : Set _)) →
      (∀ x ∈ (Ω : Set _), 0 ≤ c x) → (∀ x ∈ (Ω : Set _), c x ≤ Γ * lam) →
      HolderOnWith KG α G (closure (Ω : Set _)) → MemLp f q (volume.restrict (Ω : Set _)) →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set _)) → (∀ y ∈ closure (Ω : Set _), ‖Dg y‖ ≤ Mg) →
      (∃! u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 ∧
        ∀ v : W1p0 volume Ω 2, energyFormH1 a b c u (v : W1p volume Ω 2) =
          (∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
            ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) ∧
      ∀ u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 →
        (∀ v : W1p0 volume Ω 2, energyFormH1 a b c u (v : W1p volume Ω 2) =
          (∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
            ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) →
        MemLp (W1p.value u) ⊤ (volume.restrict (Ω : Set _)) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value u x - W1p.value g x| ≤
          C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
            Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal)) ∧
        ‖u - g‖ ≤ C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal) ∧
        ∃ k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
          ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] k ∧
          HolderOnWith
            (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
              Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal)).toNNReal
            β k (closure (Ω : Set _)) ∧
          ∀ y ∈ closure (Ω : Set _), ‖k y‖ ≤
            C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
              Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal) := by
  obtain ⟨C, hC, H⟩ :=
    existsUnique_energyFormH1_eq_and_holderOnWith_gradient_closure_of_drift
      hβ hβ1 hβα hq hβq hΩ hchart ratio M B Γ
  exact ⟨C, hC, fun {g a c f b G Dg Ka KG Kg Mg lam Lam} hell hratio hKa =>
    H (hell.uniformlyEllipticOn_of_continuousOn Ω.isOpen subset_closure subset_rfl
      (hKa.continuousOn (hβ.trans_le hβα))) hratio hKa⟩

/-- **The global `C^{1,β}` estimate with a drift and a zero-order term of any sign**
(Gilbarg–Trudinger, Theorem 8.33). Let `Ω`, `α`, `β`, `q`, `ratio`, `M`, `B`, `Γ` and the data `a`,
`b`, `f`, `G`, `g` be as in
`TauCeti.PDE.existsUnique_energyFormH1_eq_and_holderOnWith_gradient_closure_of_drift`,
and let `c` be measurable with `|c| ≤ Γ λ` on `Ω`. If `u ∈ H¹(Ω)` is an essentially bounded weak
solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f - div G` in `Ω`, `u = g` on `∂Ω`, then, with

`Q = (K_G + ‖f‖_{L^q(Ω)}) / λ + K_g + M_g + Γ ‖u‖_{L^∞(Ω)}`,

`|u - g| ≤ C Q` almost everywhere in `Ω`, `‖u - g‖_{H¹(Ω)} ≤ C Q`, and `∇u` agrees almost everywhere
on `Ω` with a function that is `β`-Hölder on `closure Ω`, with Hölder constant and supremum at most
`C Q`.

Without a sign condition on `c` the supremum of `u` cannot be dropped: `t sin x` solves
`-u'' - u = 0` on `(0, π)` with zero boundary values for every `t`. -/
theorem exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_drift
    (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α)
    {q : ℝ≥0∞} (hq : q ≠ 0) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) (B Γ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g u : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {b G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → AEStronglyMeasurable b (volume.restrict (Ω : Set _)) →
      (∀ x ∈ (Ω : Set _), ‖b x‖ ≤ B * lam) → AEStronglyMeasurable c (volume.restrict (Ω : Set _)) →
      (∀ x ∈ (Ω : Set _), |c x| ≤ Γ * lam) →
      HolderOnWith KG α G (closure (Ω : Set _)) → MemLp f q (volume.restrict (Ω : Set _)) →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set _)) → (∀ y ∈ closure (Ω : Set _), ‖Dg y‖ ≤ Mg) →
      u - g ∈ w1p0Submodule volume Ω 2 → MemLp (W1p.value u) ⊤ (volume.restrict (Ω : Set _)) →
      (∀ v : W1p0 volume Ω 2, energyFormH1 a b c u (v : W1p volume Ω 2) =
        (∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
          ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) →
        (∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value u x - W1p.value g x| ≤
          C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
            Γ * (eLpNorm (W1p.value u) ⊤ (volume.restrict (Ω : Set _))).toReal)) ∧
        ‖u - g‖ ≤ C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
          Γ * (eLpNorm (W1p.value u) ⊤ (volume.restrict (Ω : Set _))).toReal) ∧
        ∃ k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
          ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] k ∧
          HolderOnWith
            (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
              Γ * (eLpNorm (W1p.value u) ⊤ (volume.restrict (Ω : Set _))).toReal)).toNNReal
            β k (closure (Ω : Set _)) ∧
          ∀ y ∈ closure (Ω : Set _), ‖k y‖ ≤
            C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
              Γ * (eLpNorm (W1p.value u) ⊤ (volume.restrict (Ω : Set _))).toReal) := by
  -- For `c = 0` and the datum `f - c u`.
  obtain ⟨C, hC, HC⟩ :=
    existsUnique_energyFormH1_eq_and_holderOnWith_gradient_closure_of_drift
      hβ hβ1 hβα hq hβq hΩ hchart ratio M B 0
  set V := (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) univ).toReal ^ q.toReal⁻¹
  refine ⟨C * (1 + V), by positivity, fun {g u a c f b G Dg Ka KG Kg Mg lam Lam} hell hratio hKa
    hKaM hb hbB hc hcΓ hG hf hgD hDg hMg hug hutop hu => ?_⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hlam := hell.pos
  have H : IsDriftCoefficient Ω α ratio M B 0 a b 0 Ka lam Lam :=
    ⟨hell, hratio, hKa, hKaM, hb, hbB, aestronglyMeasurable_zero, fun _ _ => le_rfl,
      fun _ _ => by simp⟩
  have hcae : ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖c x‖ ≤ Γ * lam :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono hcΓ
  have hnq := ENNReal.natCast_add_one_lt_of_le_one_sub_div n (NNReal.coe_pos.2 hβ) hq hβq
  obtain ⟨hf', hf'le⟩ := memLp_sub_smul_and_toReal_eLpNorm_le (le_add_self.trans hnq.le) hf hc hcae
    hutop
  simp only [smul_eq_mul] at hf' hf'le
  have hu' := H.forall_energyFormH1_zero_eq_of_mass (hβ.trans_le hβα) hΩ
    (memLp_top_of_bound hc _ hcae) hnq hf hu
  obtain ⟨-, hval, hnorm, k, hk, hK, hM⟩ := (HC hell hratio hKa hKaM hb hbB H.meas_c H.c_nonneg
    H.c_le hG hf' hgD hDg hMg).2 u hug hu'
  have hle : C * ((KG + (eLpNorm (fun x => f x - c x * W1p.value u x) q
        (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
        (0 : ℝ≥0) * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal) ≤
      C * (1 + V) * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
        Γ * (eLpNorm (W1p.value u) ⊤ (volume.restrict (Ω : Set _))).toReal) := by
    rw [mul_assoc C, NNReal.coe_zero, zero_mul, add_zero, add_assoc _ (Kg : ℝ),
      add_assoc _ (Kg : ℝ)]
    exact mul_le_mul_of_nonneg_left (add_div_add_le_one_add_mul KG.coe_nonneg ENNReal.toReal_nonneg
      hlam (by positivity) (by positivity) (by positivity) hf'le) hC
  exact ⟨hval.mono fun x hx => hx.trans hle, hnorm.trans hle, k, hk,
    hK.mono_const (Real.toNNReal_le_toNNReal hle), fun y hy => (hM y hy).trans hle⟩

end PDE

end TauCeti
