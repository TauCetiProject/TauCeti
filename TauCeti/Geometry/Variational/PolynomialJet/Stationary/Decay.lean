/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Stationary.Pullback
public import TauCeti.Geometry.Variational.PolynomialJet.Stationary.Shift
public import TauCeti.Geometry.Manifold.VectorField.Derivation
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.Calculus.FDeriv.Eigenfunction
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Order.Compact

/-!
# Stationarity for smooth fields with decay along lines

The transpose of the substitution `u ↦ u + c Dᵥu` is `q ↦ q - c Dᵥq`. Along a line
parametrized by `x + t • (c • v)` a source in its kernel scales by `exp t`. For a
nonzero coefficient, this grows towards one end of each line. Decay of the substituted
Euler source at both ends therefore recovers the original equation. The field itself
need not decay. A zero coefficient gives the identity without any decay hypothesis.
-/

public section

open Filter Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The kernel of `1 - c Dᵥ` consists of sources with exponential scaling along
the direction `c • v`. Changing the sign of `c` gives the kernel of the original shift. -/
theorem sub_smul_lineDerivation_eq_zero_iff (v : E) (c : ℝ)
    (q : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    q - c • lineDerivation ℝ v q = 0 ↔
      ∀ p (t : ℝ), q (p + t • (c • v)) = Real.exp t * q p := by
  have hq : Differentiable ℝ q := q.contMDiff.contDiff.differentiable (by simp)
  have he := hq.fderiv_apply_eq_smul_iff (c • v) 1
  simp only [map_smul, one_mul, smul_eq_mul] at he
  rw [sub_eq_zero, ← he]
  constructor
  · intro h p
    simpa using (DFunLike.congr_fun h p).symm
  · intro h
    exact ContMDiffMap.ext fun p ↦ by simpa using (h p).symm

/-- It suffices that the source return below a fixed bound arbitrarily far along
each ray in direction `c • v`. Different rays can have different bounds. -/
theorem sub_smul_lineDerivation_eq_zero_iff_of_frequently_le (v : E) (c : ℝ)
    (q : C^∞⟮𝓘(ℝ, E), E; ℝ⟯)
    (hb : ∀ p, ∃ C : ℝ, ∃ᶠ t : ℝ in atTop, ‖q (p + t • (c • v))‖ ≤ C) :
    q - c • lineDerivation ℝ v q = 0 ↔ q = 0 := by
  constructor
  · intro h
    have hq : Differentiable ℝ q := q.contMDiff.contDiff.differentiable (by simp)
    have hd : ∀ p, fderiv ℝ q p (c • v) = (1 : ℝ) • q p := by
      intro p
      simpa using (DFunLike.congr_fun (sub_eq_zero.mp h) p).symm
    have hz := hq.eq_zero_of_fderiv_apply_eq_smul_of_frequently_le zero_lt_one hd hb
    exact ContMDiffMap.ext fun p ↦ congrFun hz p
  · rintro rfl
    simp

/-- Decay at both ends excludes a nonzero solution of `q = c Dᵥq` for either sign
of the coefficient. Only nonzero coefficients need a decay condition. -/
theorem sub_smul_lineDerivation_eq_zero_iff_of_tendsto (v : E) (c : ℝ)
    (q : C^∞⟮𝓘(ℝ, E), E; ℝ⟯)
    (h : c ≠ 0 → ∀ p, Tendsto (fun t : ℝ ↦ q (p + t • v)) (cocompact ℝ) (𝓝 0)) :
    q - c • lineDerivation ℝ v q = 0 ↔ q = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  apply sub_smul_lineDerivation_eq_zero_iff_of_frequently_le
  intro p
  have ht : Tendsto (fun t : ℝ ↦ t * c) atTop (cocompact ℝ) :=
    (tendsto_cocompact_mul_right₀ hc).mono_left (by
      rw [cocompact_eq_atBot_atTop]
      exact le_sup_right)
  have hq : Tendsto (fun t : ℝ ↦ q (p + t • (c • v))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_smul] using (h hc p).comp ht
  exact ⟨1, ((hq.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℝ)‖ < 1))).mono
    fun _ ht ↦ ht.le).frequently⟩

namespace PolynomialJet

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]
  {δ : ι → Derivation ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ C^∞⟮𝓘(ℝ, E), E; ℝ⟯}
  {hδ : ∀ i j, Commute (δ i : Module.End ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (δ j)}
  {x : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯} {f : α → C^∞⟮𝓘(ℝ, E), E; ℝ⟯}

/-- Stationarity is equivalent at corresponding fields when the *original* Euler
source, evaluated on the shifted field, tends to zero at both ends of every line
in the chosen direction. Components unchanged by the shift need no decay. -/
theorem isStationary_substitution_derivativeShift_iff_of_tendsto
    (i : ι) (hx : ∀ j, δ i (x j) = if i = j then 1 else 0)
    (v : E) (hi : δ i = lineDerivation ℝ v) (c : α → ℝ)
    (L : PolynomialJet ℝ ι α)
    (h : ∀ a, c a ≠ 0 → ∀ p, Tendsto (fun t : ℝ ↦
      fieldEval δ hδ x (fun b ↦ f b + c b • δ i (f b)) (euler a L) (p + t • v))
        (cocompact ℝ) (𝓝 0)) :
    IsStationary δ hδ x f (substitution (derivativeShift i c) L) ↔
      IsStationary δ hδ x (fun b ↦ f b + c b • δ i (f b)) L := by
  rw [isStationary_substitution_derivativeShift_iff i hx, isStationary_iff]
  refine forall_congr' fun a ↦ ?_
  dsimp only
  generalize hq : fieldEval δ hδ x (fun b ↦ f b + c b • δ i (f b)) (euler a L) = q
  have hd := h a
  rw [hq] at hd
  rw [hi]
  exact sub_smul_lineDerivation_eq_zero_iff_of_tendsto v (c a) q hd

end PolynomialJet

end TauCeti
