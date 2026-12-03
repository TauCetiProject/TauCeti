/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Sizes
import TauCeti.Analysis.Complex.AppellHumbert.SchurOrthogonality

/-!
# Theta norm balls and dual-translate containment

For an Appell–Humbert datum `D` on `L ⊆ V` and a valuation `v : Valuation ℂ ℝ≥0`, the **theta norm
ball** `D.normBall v f` is the `v.valuationSubring`-module of theta functions `g ∈ D.thetaSpace`
with `thetaNorm L v D.form g ≤ thetaNorm L v D.form f`.

* `normBall`, `mem_normBall`, `mem_normBall_self`, `twistedTranslate_mem_normBall`,
  `normBall_pow_le`: the theta norm ball, dual-lattice translate stability, and
  submultiplicativity.
* `dualSubmodule_le_torsionPoints`: if `v N = 1` and `N` maps `L^⊥` into `L`, then `L^⊥`
  consists of `L`-torsion points.
* `exists_smul_thetaNorm_eq`, `mem_of_mem_normBall`, `exists_eq_smul_normBall`: via Schur
  orthogonality, for positive `D` on a full lattice `L`, some `N` with `v N = 1` mapping `L^⊥`
  into `L`, and `f ∈ D.thetaSpace` with `thetaNorm L v D.form f ≠ ⊤`, any
  `v.valuationSubring`-module containing all dual-lattice translates of `f` contains
  `D.normBall v f`.

Under these conditions, dual-translate containment says that `D.normBall v f` is generated over
`v.valuationSubring` by the dual-lattice translates of the single theta function `f`; this is the
input for integral normal generation of theta functions under good reduction. Without the
condition on `N` this fails, for instance for a `p`-adic `v` when `p` divides the index of `L` in
`L^⊥`.

## Provenance

Adapted from `New.ThetaTori.HasGoodReduction.{normBall, mem_normBall, thetaShift_mem_normBall,
normBall_pow, exists_smul_thetaNorm_eq, mem_of_mem_normBall, exists_eq_smul_normBall}` in
`grh/src/Lib/Shimura/ThetaNormality/NormalGeneration.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
dropping `HasGoodReduction`, `IsAmpleType`, and `HasMultiplicativeThetaNorm`.
-/

public section
noncomputable section

open Complex Module Submodule
open scoped ENNReal NNReal Real
namespace TauCeti.AppellHumbertData
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

/-- The **theta norm ball** of `f` for `D` at `v`: theta functions `g` of `D` with
`thetaNorm L v D.form g ≤ thetaNorm L v D.form f`. -/
def normBall (D : AppellHumbertData L) (v : Valuation ℂ ℝ≥0) (f : V → ℂ) :
    Submodule v.valuationSubring (V → ℂ) where
  carrier := {g | g ∈ D.thetaSpace ∧ thetaNorm L v D.form g ≤ thetaNorm L v D.form f}
  zero_mem' := ⟨D.thetaSpace.zero_mem, by simp⟩
  add_mem' := fun {g₁ g₂} h₁ h₂ ↦
    ⟨D.thetaSpace.add_mem h₁.1 h₂.1, (thetaNorm_add_le_max g₁ g₂).trans (max_le h₁.2 h₂.2)⟩
  smul_mem' := fun c {g} hg ↦
    ⟨D.thetaSpace.smul_mem (c : ℂ) hg.1, by
      rw [Submonoid.smul_def, thetaNorm_smul]
      exact (mul_le_mul' (ENNReal.coe_le_one_iff.mpr c.property) hg.2).trans_eq (one_mul _)⟩

variable {D : AppellHumbertData L} {v : Valuation ℂ ℝ≥0} {f g : V → ℂ}

/-- Membership in `D.normBall v f`: `g ∈ D.thetaSpace` with
`thetaNorm L v D.form g ≤ thetaNorm L v D.form f`. -/
@[simp]
theorem mem_normBall :
    g ∈ D.normBall v f ↔ g ∈ D.thetaSpace ∧ thetaNorm L v D.form g ≤ thetaNorm L v D.form f :=
  Iff.rfl

/-- A function lies in its own theta norm ball if and only if it is a theta function of `D`.
Not `@[simp]`: `simp` already proves it from `mem_normBall`. -/
theorem mem_normBall_self : f ∈ D.normBall v f ↔ f ∈ D.thetaSpace :=
  ⟨And.left, fun hf ↦ ⟨hf, le_rfl⟩⟩

/-- Twisted translation by a dual-lattice torsion point preserves `D.normBall v f`. -/
theorem twistedTranslate_mem_normBall {w : L.torsionPoints}
    (hw : (w : V) ∈ D.riemannForm.dualSubmodule L) (hg : g ∈ D.normBall v f) :
    D.twistedTranslate w g ∈ D.normBall v f :=
  ⟨twistedTranslate_mem_thetaSpace_of_mem_dualSubmodule hw hg.1, by
    simpa only [thetaNorm_twistedTranslate] using hg.2⟩

/-- Submultiplicativity of theta norm balls: `(D.normBall v f) ^ n ≤ (n • D).normBall v (f ^ n)`. -/
theorem normBall_pow_le (n : ℕ) : (D.normBall v f) ^ n ≤ (n • D).normBall v (f ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact ⟨by simpa only [pow_zero] using pow_mem_thetaSpace_nsmul D.thetaSpace.zero_mem 0, le_rfl⟩
  | succ n ih =>
    -- The norm of `f ^ (n + 1)` in degree `(n + 1) • D` is the product of the norms of the
    -- factors `f ^ n` and `f`, while sizes of products are products of sizes.
    have h_norm : thetaNorm L v ((n + 1) • D).form (f ^ (n + 1)) =
        thetaNorm L v (n • D).form (f ^ n) * thetaNorm L v D.form f := by
      simp only [form_nsmul, thetaNorm_nsmul_pow]
      exact pow_succ _ n
    rw [pow_succ]
    refine (mul_le_mul_left ih _).trans (Submodule.mul_le.mpr fun x hx y hy ↦
      ⟨succ_nsmul D n ▸ mul_mem_thetaSpace_add hx.1 hy.1, ?_⟩)
    rw [h_norm, succ_nsmul, form_add, thetaNorm_le_iff]
    intro t
    rw [thetaSize_add_mul, Pi.mul_apply, ENNReal.coe_mul]
    exact mul_le_mul' ((thetaSize_le_thetaNorm x t).trans hx.2)
      ((thetaSize_le_thetaNorm y t).trans hy.2)

/-- If `v N = 1` and `N` maps `L^⊥` into `L`, then every point of `L^⊥` is an `L`-torsion point. -/
theorem dualSubmodule_le_torsionPoints {N : ℕ} (hN : v N = 1)
    (hN_kills : ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L) :
    D.riemannForm.dualSubmodule L ≤ L.torsionPoints :=
  Submodule.le_torsionPoints_of_nsmul_mem
    (Nat.cast_ne_zero.mp (v.ne_zero_iff.mp (hN ▸ one_ne_zero))) hN_kills

section FullLattice
variable [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]

/-- Let `D` be a positive Appell–Humbert datum on a full lattice `L` with `N` (`v N = 1`) mapping
`L^⊥` into `L`. If a `v.valuationSubring`-module `M` contains all dual-lattice translates of a
nonzero `f ∈ D.thetaSpace`, then every `g ∈ D.thetaSpace` is `c • x` with `x ∈ M` and
`thetaNorm L v D.form g = v c * thetaNorm L v D.form f`. -/
theorem exists_smul_thetaNorm_eq (hD : D.IsPositive) {N : ℕ} (hN : v N = 1)
    (hN_kills : ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L) (hf : f ∈ D.thetaSpace)
    (hf₀ : f ≠ 0) (hg : g ∈ D.thetaSpace) {M : Submodule v.valuationSubring (V → ℂ)}
    (h_shift : ∀ u ∈ D.riemannForm.dualSubmodule L, D.twistedTranslate u f ∈ M) :
    ∃ c : ℂ, ∃ x ∈ M, g = c • x ∧ thetaNorm L v D.form g = v c * thetaNorm L v D.form f := by
  rcases eq_or_ne g 0 with rfl | hg₀
  · exact ⟨0, 0, M.zero_mem, by simp, by simp⟩
  have hN_unit : IsUnit (N : v.valuationSubring) :=
    (Valuation.valuationSubring.integers v).isUnit_of_one' (by rwa [map_natCast])
  obtain ⟨γ, hγ₀, h_scale⟩ := hD.exists_ne_zero_forall_mem_iff_forall_smul_mem
    (O := v.valuationSubring) hN_unit hN_kills (c := 1) (fun _ _ ↦ ⟨1, by simp⟩)
    (ι := Unit) (κ := Unit) (f := fun _ ↦ g) (g := fun _ ↦ f)
    (fun _ ↦ hg) (fun _ ↦ hf) ⟨(), hg₀⟩ ⟨(), hf₀⟩
  replace h_scale (K : Submodule v.valuationSubring (V → ℂ))
      (hK : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ x ∈ K, D.twistedTranslate a x ∈ K) :
      f ∈ K ↔ γ • g ∈ K := by simpa using h_scale K (by simpa using hK)
  have h_tors := dualSubmodule_le_torsionPoints hN hN_kills
  have h_ball (y : V → ℂ) : f ∈ D.normBall v y ↔ γ • g ∈ D.normBall v y :=
    h_scale (D.normBall v y) fun a ha _ hx ↦
      twistedTranslate_mem_normBall (w := ⟨a, h_tors ha⟩) ha hx
  have h_norm : thetaNorm L v D.form f = v γ * thetaNorm L v D.form g := by
    obtain ⟨hγg_th, hγg_le⟩ := (h_ball f).mp (mem_normBall_self.mpr hf)
    rw [← thetaNorm_smul]
    exact le_antisymm ((h_ball (γ • g)).mpr (mem_normBall_self.mpr hγg_th)).2 hγg_le
  set K : Submodule v.valuationSubring (V → ℂ) := ⨅ b ∈ D.riemannForm.dualSubmodule L,
    M.comap ((D.twistedTranslate b).restrictScalars v.valuationSubring)
  have hK_stable : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ x ∈ K, D.twistedTranslate a x ∈ K := by
    intro a ha x hx
    simp only [K, mem_iInf, mem_comap, LinearMap.coe_restrictScalars] at hx ⊢
    refine fun b hb ↦ D.twistedTranslate_twistedTranslate b a x ▸ M.smul_mem ⟨_,
      (valuation_exp_neg_pi_mul_I_riemannForm_eq_one (v := v) D ⟨b, h_tors hb⟩
        ⟨a, h_tors ha⟩).le⟩
      (hx (b + a) (add_mem hb ha))
  have h_in_M : γ • g ∈ M := by
    have hK := (h_scale K hK_stable).mp (by simpa [K] using h_shift)
    simp only [K, mem_iInf, mem_comap, LinearMap.coe_restrictScalars] at hK
    simpa using hK 0 (zero_mem _)
  refine ⟨γ⁻¹, γ • g, h_in_M, by simp [hγ₀], ?_⟩
  have h_cancel : (v γ)⁻¹ * v γ = 1 := inv_mul_cancel₀ (by simpa using hγ₀)
  simp [h_norm, ← mul_assoc, ← ENNReal.coe_mul, h_cancel]

/-- Under the hypotheses of `exists_smul_thetaNorm_eq` together with `thetaNorm L v D.form f ≠ ⊤`,
`M` contains every `g ∈ D.normBall v f`. -/
theorem mem_of_mem_normBall (hD : D.IsPositive) {N : ℕ} (hN : v N = 1)
    (hN_kills : ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L) (hf : f ∈ D.thetaSpace)
    (hf_top : thetaNorm L v D.form f ≠ ⊤) {M : Submodule v.valuationSubring (V → ℂ)}
    (h_shift : ∀ u ∈ D.riemannForm.dualSubmodule L, D.twistedTranslate u f ∈ M)
    (hg : g ∈ D.normBall v f) : g ∈ M := by
  rcases eq_or_ne f 0 with rfl | hf₀
  · rcases eq_or_ne g 0 with rfl | hg0
    · exact M.zero_mem
    · exact absurd (hg.2.trans_eq thetaNorm_zero) (thetaNorm_pos (L := L) (v := v) (B := D.form)
        (differentiable_of_mem_thetaSpace hg.1).continuous hg0).not_ge
  obtain ⟨c, x, hx, rfl, h_norm⟩ := exists_smul_thetaNorm_eq hD hN hN_kills hf hf₀ hg.1 h_shift
  have hf_pos := (thetaNorm_pos (L := L) (v := v) (B := D.form)
    (differentiable_of_mem_thetaSpace hf).continuous hf₀).ne'
  exact M.smul_mem ⟨c, ENNReal.coe_le_one_iff.mp <|
    (ENNReal.mul_le_mul_iff_left hf_pos hf_top).mp (by simpa [h_norm] using hg.2)⟩ hx

/-- Under the hypotheses of `exists_smul_thetaNorm_eq` (`D` positive on a full lattice, `v N = 1`,
`N` mapping `L^⊥` into `L`, and `f ≠ 0` in `D.thetaSpace`), every `g ∈ D.thetaSpace` is `c • y`
for some `y ∈ D.normBall v f` and `c : ℂ` with
`thetaNorm L v D.form g = v c * thetaNorm L v D.form f`. -/
theorem exists_eq_smul_normBall (hD : D.IsPositive) {N : ℕ} (hN : v N = 1)
    (hN_kills : ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L) (hf : f ∈ D.thetaSpace)
    (hf₀ : f ≠ 0) (hg : g ∈ D.thetaSpace) :
    ∃ c : ℂ, ∃ y ∈ D.normBall v f, g = c • y ∧
      thetaNorm L v D.form g = v c * thetaNorm L v D.form f :=
  exists_smul_thetaNorm_eq hD hN hN_kills hf hf₀ hg fun u hu ↦ twistedTranslate_mem_normBall
    (w := ⟨u, dualSubmodule_le_torsionPoints hN hN_kills hu⟩) hu (mem_normBall_self.mpr hf)

end FullLattice
end TauCeti.AppellHumbertData
