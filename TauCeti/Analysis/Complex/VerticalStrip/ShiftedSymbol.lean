/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.VerticalStrip.Symbol
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Moderate and rapid symbols on lattice-translated strips

A real form of a real reductive group gives, for each involution `ϑ` of its real-form set, a real
subspace `h*_ϑ` of the real Cartan dual (the `+1`-eigenspace of `ϑ`) and a discrete set `Y_ϑ` in the
`-1`-eigenspace (the shifted lattice). The spectral symbols of Beuzart-Plessis, Liu, Zhang and Zhu
are measured on the **lattice-translated strips**

  `{α + ϖ | α ∈ h*_{ϑ,ℂ}, ‖Re α‖ ≤ M, ϖ ∈ Y_ϑ}`,

where `h*_{ϑ,ℂ}` is the complexification of `h*_ϑ`, with the weighted seminorms

  `p_{ϑ,M,r}(μ) = sup_{α, ϖ} ‖μ (α + ϖ)‖ (1 + ‖α + ϖ‖) ^ r`.

A symbol is *moderate* for a set `Θ` of involutions if for every `ϑ ∈ Θ` and every width `M` some
`p_{ϑ,M,r}(μ)` is finite, and *rapid* if all of them are. The bound in a moderate estimate is
uniform over all translates by `Y_ϑ`, which is what distinguishes these spaces from the
plain vertical strip symbols of `TauCeti.Analysis.Complex.VerticalStrip.Symbol`: on the compact
torus `U(1)`, with `h*_ϑ = 0` and `Y_ϑ = ℤ`, the exponential `exp z` is not moderate, since `eⁿ`
grows faster than every power of `1 + n`, although it is a moderate symbol on vertical strips.

Everything here is stated in coordinates `ι → ℂ`, and only the pair `(h*_ϑ, Y_ϑ)` enters, so the
data are an arbitrary real subspace `V` of `ι → ℝ` and an arbitrary set `Y ⊆ ι → ℝ`. The
complexification of `V` consists of the `α : ι → ℂ` with real and imaginary parts in `V`. A set `Θ`
of involutions becomes a set of such pairs. The trivial involution gives the pair `(⊤, {0})`, whose
strips are the vertical strips, so that the spaces of this file for `Θ = {(⊤, {0})}` are
`TauCeti.moderateSymbols` and `TauCeti.rapidSymbols`.

## Main definitions

* `TauCeti.shiftedStrip V Y M`: the lattice-translated strip of width `M`.
* `TauCeti.eShiftedStripSeminorm V Y M r μ`: the extended seminorm `p_{V,Y,M,r}(μ)`.
* `TauCeti.shiftedModerateSymbols Θ`: the unital subalgebra of moderate symbols for a set `Θ` of
  pairs `(V, Y)`.
* `TauCeti.shiftedRapidSymbols Θ`: the subspace of rapid symbols for `Θ`.

## Main results

* `TauCeti.eShiftedStripSeminorm_mul_le`: `p_{M,r+s}(μν) ≤ p_{M,r}(μ) p_{M,s}(ν)`.
* `MvPolynomial.eShiftedStripSeminorm_eval_le`, `MvPolynomial.eval_mem_shiftedModerateSymbols`:
  a polynomial satisfies the exponent `-deg` uniformly in all translates, so it is moderate.
* `TauCeti.shiftedModerateSymbols_anti`, `TauCeti.shiftedRapidSymbols_anti`: enlarging `Θ` shrinks
  both spaces; `TauCeti.shiftedModerateSymbols_union` and `TauCeti.shiftedRapidSymbols_union`
  compute them for a union.
* `TauCeti.shiftedModerateSymbols_singleton_top_zero`,
  `TauCeti.shiftedRapidSymbols_singleton_top_zero`: for the trivial involution these are the
  vertical strip symbols.
* `TauCeti.shiftedRapidSymbols_le_shiftedModerateSymbols`, `TauCeti.mul_mem_shiftedRapidSymbols`:
  rapid symbols are moderate, and the product of a moderate and a rapid symbol is rapid.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.2, Definition 2.8 and
  Remark 2.9, and §2.4.
-/

public section

open Complex

open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### Lattice-translated strips -/

/-- The **lattice-translated strip** of width `M` attached to a real subspace `V` of `ι → ℝ` and a
set `Y ⊆ ι → ℝ`: the points `α + ϖ` with `α` in the complexification of `V` (real and imaginary
parts in `V`), `‖Re α‖ ≤ M`, and `ϖ ∈ Y` viewed in `ι → ℂ`. -/
def shiftedStrip (V : Submodule ℝ (ι → ℝ)) (Y : Set (ι → ℝ)) (M : ℝ) : Set (ι → ℂ) :=
  Set.image2 (fun (α : ι → ℂ) (ϖ : ι → ℝ) ↦ α + fun i ↦ (ϖ i : ℂ))
    {α | (fun i ↦ (α i).re) ∈ V ∧ (fun i ↦ (α i).im) ∈ V ∧ ‖fun i ↦ (α i).re‖ ≤ M} Y

variable {V V' : Submodule ℝ (ι → ℝ)} {Y Y' : Set (ι → ℝ)} {M M' r r' : ℝ}
  {μ ν : (ι → ℂ) → ℂ} {z : ι → ℂ}

theorem mem_shiftedStrip_iff :
    z ∈ shiftedStrip V Y M ↔ ∃ α : ι → ℂ, (fun i ↦ (α i).re) ∈ V ∧ (fun i ↦ (α i).im) ∈ V ∧
      ‖fun i ↦ (α i).re‖ ≤ M ∧ ∃ ϖ ∈ Y, α + (fun i ↦ (ϖ i : ℂ)) = z := by
  simp only [shiftedStrip, Set.mem_image2, Set.mem_ofPred_eq, and_assoc]

theorem add_mem_shiftedStrip {α : ι → ℂ} (hre : (fun i ↦ (α i).re) ∈ V)
    (him : (fun i ↦ (α i).im) ∈ V) (hM : ‖fun i ↦ (α i).re‖ ≤ M) {ϖ : ι → ℝ} (hϖ : ϖ ∈ Y) :
    α + (fun i ↦ (ϖ i : ℂ)) ∈ shiftedStrip V Y M :=
  Set.mem_image2_of_mem ⟨hre, him, hM⟩ hϖ

/-- The strip grows with the subspace, the set of translates and the width. -/
theorem shiftedStrip_mono (hV : V ≤ V') (hY : Y ⊆ Y') (hM : M ≤ M') :
    shiftedStrip V Y M ⊆ shiftedStrip V' Y' M' :=
  Set.image2_subset (fun _ hα ↦ ⟨hV hα.1, hV hα.2.1, hα.2.2.trans hM⟩) hY

/-- For the whole space and the single translate `0`, the strip is the vertical strip
`‖Re z‖ ≤ M`. -/
@[simp]
theorem shiftedStrip_top_singleton_zero :
    shiftedStrip (⊤ : Submodule ℝ (ι → ℝ)) {0} M = {z | ‖fun i ↦ (z i).re‖ ≤ M} := by
  ext z
  simp only [shiftedStrip, Set.image2_singleton_right, Submodule.mem_top, true_and,
    Pi.zero_apply, Complex.ofReal_zero, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨α, hα, h⟩ ↦ h ▸ by simpa using hα, fun h ↦ ⟨z, h, by ext; simp⟩⟩

/-! ### The seminorms -/

/-- The extended **lattice-translated strip seminorm**
`p_{V,Y,M,r}(μ) = sup_{z} ‖μ z‖ (1 + ‖z‖) ^ r` of `μ : (ι → ℂ) → ℂ`, the supremum over the
lattice-translated strip `TauCeti.shiftedStrip V Y M`, with values in `ℝ≥0∞`. Both norms are sup
norms and the exponent `r` is any real number. -/
noncomputable def eShiftedStripSeminorm (V : Submodule ℝ (ι → ℝ)) (Y : Set (ι → ℝ)) (M r : ℝ)
    (μ : (ι → ℂ) → ℂ) : ℝ≥0∞ :=
  ⨆ z ∈ shiftedStrip V Y M, ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r)

theorem eShiftedStripSeminorm_def (V : Submodule ℝ (ι → ℝ)) (Y : Set (ι → ℝ)) (M r : ℝ)
    (μ : (ι → ℂ) → ℂ) :
    eShiftedStripSeminorm V Y M r μ =
      ⨆ z ∈ shiftedStrip V Y M, ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r) := by
  rw [eShiftedStripSeminorm]

/-- Each point of the strip contributes to the seminorm. -/
theorem ofReal_le_eShiftedStripSeminorm (hz : z ∈ shiftedStrip V Y M) :
    ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r) ≤ eShiftedStripSeminorm V Y M r μ :=
  le_iSup₂ (f := fun z (_ : z ∈ shiftedStrip V Y M) ↦ ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r))
    z hz

theorem eShiftedStripSeminorm_le_iff {C : ℝ≥0∞} :
    eShiftedStripSeminorm V Y M r μ ≤ C ↔
      ∀ z ∈ shiftedStrip V Y M, ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r) ≤ C :=
  iSup₂_le_iff

/-- For a real bound `C ≥ 0`, `p_{V,Y,M,r}(μ) ≤ C` means `‖μ z‖ (1 + ‖z‖) ^ r ≤ C` on the
strip. -/
theorem eShiftedStripSeminorm_le_ofReal_iff {C : ℝ} (hC : 0 ≤ C) :
    eShiftedStripSeminorm V Y M r μ ≤ ENNReal.ofReal C ↔
      ∀ z ∈ shiftedStrip V Y M, ‖μ z‖ * (1 + ‖z‖) ^ r ≤ C := by
  simp only [eShiftedStripSeminorm_le_iff, ENNReal.ofReal_le_ofReal_iff hC]

/-- For a real bound `C ≥ 0` and a natural number `k`, `p_{V,Y,M,-k}(μ) ≤ C` means the polynomial
bound `‖μ z‖ ≤ C (1 + ‖z‖) ^ k` on the strip. -/
theorem eShiftedStripSeminorm_neg_natCast_le_ofReal_iff {C : ℝ} (hC : 0 ≤ C) {k : ℕ} :
    eShiftedStripSeminorm V Y M (-k) μ ≤ ENNReal.ofReal C ↔
      ∀ z ∈ shiftedStrip V Y M, ‖μ z‖ ≤ C * (1 + ‖z‖) ^ k := by
  refine (eShiftedStripSeminorm_le_ofReal_iff hC).trans (forall₂_congr fun z _ ↦ ?_)
  have hw : 0 < 1 + ‖z‖ := by positivity
  rw [Real.rpow_neg hw.le, Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]

/-- A finite seminorm bounds the weighted function pointwise on the strip. -/
theorem norm_mul_rpow_le_toReal_eShiftedStripSeminorm (h : eShiftedStripSeminorm V Y M r μ ≠ ∞)
    (hz : z ∈ shiftedStrip V Y M) :
    ‖μ z‖ * (1 + ‖z‖) ^ r ≤ (eShiftedStripSeminorm V Y M r μ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h).1 (ofReal_le_eShiftedStripSeminorm hz)

/-- The seminorm grows with the subspace, the set of translates, the width and the exponent. -/
theorem eShiftedStripSeminorm_mono (hV : V ≤ V') (hY : Y ⊆ Y') (hM : M ≤ M') (hr : r ≤ r') :
    eShiftedStripSeminorm V Y M r μ ≤ eShiftedStripSeminorm V' Y' M' r' μ :=
  eShiftedStripSeminorm_le_iff.2 fun z hz ↦ (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (norm_nonneg z)) hr) (norm_nonneg _))).trans
    (ofReal_le_eShiftedStripSeminorm (shiftedStrip_mono hV hY hM hz))

/-- For the whole space and the single translate `0`, the seminorm is the vertical strip
seminorm. -/
@[simp]
theorem eShiftedStripSeminorm_top_singleton_zero (M r : ℝ) (μ : (ι → ℂ) → ℂ) :
    eShiftedStripSeminorm ⊤ {0} M r μ = eVerticalStripSeminorm M r μ := by
  simp only [eShiftedStripSeminorm_def, shiftedStrip_top_singleton_zero, Set.mem_ofPred_eq,
    eVerticalStripSeminorm_def]

/-- **Lower semicontinuity.** If `μ n` converges pointwise to `ν` and eventually
`p_{V,Y,M,r}(μ n) ≤ C`, then `p_{V,Y,M,r}(ν) ≤ C`. -/
theorem eShiftedStripSeminorm_le_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {μ : α → (ι → ℂ) → ℂ} (h : ∀ z, Filter.Tendsto (fun n ↦ μ n z) l (nhds (ν z)))
    {C : ℝ≥0∞} (hC : ∀ᶠ n in l, eShiftedStripSeminorm V Y M r (μ n) ≤ C) :
    eShiftedStripSeminorm V Y M r ν ≤ C :=
  eShiftedStripSeminorm_le_iff.2 fun z hz ↦
    le_of_tendsto (ENNReal.tendsto_ofReal ((h z).norm.mul_const _))
      (hC.mono fun _ hn ↦ (ofReal_le_eShiftedStripSeminorm hz).trans hn)

@[simp]
theorem eShiftedStripSeminorm_zero (V : Submodule ℝ (ι → ℝ)) (Y : Set (ι → ℝ)) (M r : ℝ) :
    eShiftedStripSeminorm V Y M r (0 : (ι → ℂ) → ℂ) = 0 := by
  simp [eShiftedStripSeminorm_def]

@[simp]
theorem eShiftedStripSeminorm_neg (V : Submodule ℝ (ι → ℝ)) (Y : Set (ι → ℝ)) (M r : ℝ)
    (μ : (ι → ℂ) → ℂ) :
    eShiftedStripSeminorm V Y M r (-μ) = eShiftedStripSeminorm V Y M r μ := by
  simp [eShiftedStripSeminorm_def]

theorem eShiftedStripSeminorm_add_le (V : Submodule ℝ (ι → ℝ)) (Y : Set (ι → ℝ)) (M r : ℝ)
    (μ ν : (ι → ℂ) → ℂ) :
    eShiftedStripSeminorm V Y M r (μ + ν) ≤
      eShiftedStripSeminorm V Y M r μ + eShiftedStripSeminorm V Y M r ν :=
  eShiftedStripSeminorm_le_iff.2 fun z hz ↦ by
    calc ENNReal.ofReal (‖(μ + ν) z‖ * (1 + ‖z‖) ^ r)
        ≤ ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r + ‖ν z‖ * (1 + ‖z‖) ^ r) :=
          ENNReal.ofReal_le_ofReal (by rw [← add_mul]; gcongr; exact norm_add_le _ _)
      _ ≤ _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          exact add_le_add (ofReal_le_eShiftedStripSeminorm hz)
            (ofReal_le_eShiftedStripSeminorm hz)

theorem eShiftedStripSeminorm_const_mul (V : Submodule ℝ (ι → ℝ)) (Y : Set (ι → ℝ)) (M r : ℝ)
    (c : ℂ) (μ : (ι → ℂ) → ℂ) :
    eShiftedStripSeminorm V Y M r (fun z ↦ c * μ z) =
      ‖c‖ₑ * eShiftedStripSeminorm V Y M r μ := by
  simp only [eShiftedStripSeminorm_def, ENNReal.mul_iSup, norm_mul, mul_assoc]
  refine iSup_congr fun z ↦ iSup_congr fun _ ↦ ?_
  rw [ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]

/-- **Submultiplicativity.** `p_{V,Y,M,r+s}(μν) ≤ p_{V,Y,M,r}(μ) p_{V,Y,M,s}(ν)`. -/
theorem eShiftedStripSeminorm_mul_le (V : Submodule ℝ (ι → ℝ)) (Y : Set (ι → ℝ)) (M r s : ℝ)
    (μ ν : (ι → ℂ) → ℂ) :
    eShiftedStripSeminorm V Y M (r + s) (μ * ν) ≤
      eShiftedStripSeminorm V Y M r μ * eShiftedStripSeminorm V Y M s ν :=
  eShiftedStripSeminorm_le_iff.2 fun z hz ↦ by
    have h : ‖(μ * ν) z‖ * (1 + ‖z‖) ^ (r + s) =
        (‖μ z‖ * (1 + ‖z‖) ^ r) * (‖ν z‖ * (1 + ‖z‖) ^ s) := by
      rw [Pi.mul_apply, norm_mul, Real.rpow_add (by positivity)]
      ring
    rw [h, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ofReal_le_eShiftedStripSeminorm hz) (ofReal_le_eShiftedStripSeminorm hz)

end TauCeti

namespace MvPolynomial

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- A polynomial `p` has lattice-translated strip seminorm at most `‖p‖₁` with the exponent
`-deg p`, for every subspace, set of translates and width: the bound is uniform in the
translates. -/
theorem eShiftedStripSeminorm_eval_le (p : MvPolynomial ι ℂ) (V : Submodule ℝ (ι → ℝ))
    (Y : Set (ι → ℝ)) (M : ℝ) :
    eShiftedStripSeminorm V Y M (-p.totalDegree) (fun z ↦ eval z p) ≤
      ENNReal.ofReal p.l1Norm :=
  (eShiftedStripSeminorm_neg_natCast_le_ofReal_iff p.l1Norm_nonneg).2 fun z _ ↦
    p.norm_eval_le_l1Norm_mul_one_add_norm_pow z

end MvPolynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι] {Θ Θ' : Set (Submodule ℝ (ι → ℝ) × Set (ι → ℝ))}
  {μ ν : (ι → ℂ) → ℂ}

/-! ### Moderate symbols -/

/-- The **moderate symbols** for a set `Θ` of pairs `(V, Y)`, each a real subspace of `ι → ℝ` and
a set of translates: the entire functions `μ` such that for every `(V, Y) ∈ Θ` and every width `M`
some seminorm `p_{V,Y,M,r}(μ)` is finite, that is, `μ` grows at most polynomially on the
lattice-translated strip of width `M`, uniformly in the translates. They form a unital subalgebra
of the functions on `ι → ℂ`. -/
def shiftedModerateSymbols (Θ : Set (Submodule ℝ (ι → ℝ) × Set (ι → ℝ))) :
    Subalgebra ℂ ((ι → ℂ) → ℂ) where
  carrier := {μ | Differentiable ℂ μ ∧
    ∀ VY ∈ Θ, ∀ M : ℝ, ∃ r : ℝ, eShiftedStripSeminorm VY.1 VY.2 M r μ ≠ ∞}
  mul_mem' {μ ν} hμ hν := by
    refine ⟨hμ.1.mul hν.1, fun VY hVY M ↦ ?_⟩
    obtain ⟨r, hr⟩ := hμ.2 VY hVY M
    obtain ⟨s, hs⟩ := hν.2 VY hVY M
    exact ⟨r + s, ne_top_of_le_ne_top (ENNReal.mul_ne_top hr hs)
      (eShiftedStripSeminorm_mul_le _ _ M r s μ ν)⟩
  add_mem' {μ ν} hμ hν := by
    refine ⟨hμ.1.add hν.1, fun VY hVY M ↦ ?_⟩
    obtain ⟨r, hr⟩ := hμ.2 VY hVY M
    obtain ⟨s, hs⟩ := hν.2 VY hVY M
    refine ⟨min r s, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hr, hs⟩) ?_⟩
    exact (eShiftedStripSeminorm_add_le _ _ M _ μ ν).trans (add_le_add
      (eShiftedStripSeminorm_mono le_rfl subset_rfl le_rfl (min_le_left r s))
      (eShiftedStripSeminorm_mono le_rfl subset_rfl le_rfl (min_le_right r s)))
  algebraMap_mem' c := by
    refine ⟨differentiable_const c, fun VY _ M ↦ ⟨0, ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eShiftedStripSeminorm_le_ofReal_iff (norm_nonneg c)).2 fun z _ ↦ ?_)⟩⟩
    simp

theorem mem_shiftedModerateSymbols_iff :
    μ ∈ shiftedModerateSymbols Θ ↔ Differentiable ℂ μ ∧
      ∀ VY ∈ Θ, ∀ M : ℝ, ∃ r : ℝ, eShiftedStripSeminorm VY.1 VY.2 M r μ ≠ ∞ :=
  Iff.rfl

theorem differentiable_of_mem_shiftedModerateSymbols (hμ : μ ∈ shiftedModerateSymbols Θ) :
    Differentiable ℂ μ :=
  hμ.1

/-- A moderate symbol is an entire function bounded on each lattice-translated strip by a
multiple of `(1 + ‖z‖) ^ k`, for some natural number `k` depending on the pair and the width but
not on the translate. -/
theorem mem_shiftedModerateSymbols_iff_exists_norm_le :
    μ ∈ shiftedModerateSymbols Θ ↔ Differentiable ℂ μ ∧ ∀ VY ∈ Θ, ∀ M : ℝ, ∃ C : ℝ, ∃ k : ℕ,
      ∀ z ∈ shiftedStrip VY.1 VY.2 M, ‖μ z‖ ≤ C * (1 + ‖z‖) ^ k := by
  refine and_congr_right fun _ ↦ forall₂_congr fun VY _ ↦ forall_congr' fun M ↦
    ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨C, k, hC⟩ ↦ ?_⟩
  · -- A finite seminorm with exponent `r` gives the degree `⌈-r⌉₊`, as `-⌈-r⌉₊ ≤ r`.
    refine ⟨(eShiftedStripSeminorm VY.1 VY.2 M r μ).toReal, ⌈-r⌉₊,
      (eShiftedStripSeminorm_neg_natCast_le_ofReal_iff ENNReal.toReal_nonneg).1 ?_⟩
    rw [ENNReal.ofReal_toReal hr]
    exact eShiftedStripSeminorm_mono le_rfl subset_rfl le_rfl (neg_le.2 (Nat.le_ceil _))
  · refine ⟨-k, ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eShiftedStripSeminorm_neg_natCast_le_ofReal_iff (le_max_right C 0)).2 fun z hz ↦
        (hC z hz).trans (by gcongr; exact le_max_left C 0))⟩

/-- Enlarging `Θ` shrinks the moderate symbols. -/
theorem shiftedModerateSymbols_anti (h : Θ ⊆ Θ') :
    shiftedModerateSymbols Θ' ≤ shiftedModerateSymbols Θ :=
  fun _ hμ ↦ ⟨hμ.1, fun VY hVY ↦ hμ.2 VY (h hVY)⟩

/-- The moderate symbols for a union are those moderate for both sets. -/
theorem shiftedModerateSymbols_union :
    shiftedModerateSymbols (Θ ∪ Θ') = shiftedModerateSymbols Θ ⊓ shiftedModerateSymbols Θ' :=
  le_antisymm (le_inf (shiftedModerateSymbols_anti Set.subset_union_left)
      (shiftedModerateSymbols_anti Set.subset_union_right))
    fun _ hμ ↦ ⟨hμ.1.1, fun VY hVY ↦ hVY.elim (hμ.1.2 VY) (hμ.2.2 VY)⟩

/-- For the trivial involution, whose pair is `(⊤, {0})`, the moderate symbols are the moderate
symbols on vertical strips. -/
@[simp]
theorem shiftedModerateSymbols_singleton_top_zero :
    shiftedModerateSymbols {((⊤ : Submodule ℝ (ι → ℝ)), ({0} : Set (ι → ℝ)))} =
      moderateSymbols ι := by
  ext μ
  simp [mem_shiftedModerateSymbols_iff, mem_moderateSymbols_iff]

/-- If `Θ` contains the trivial pair `(⊤, {0})`, its moderate symbols are moderate symbols on
vertical strips. -/
theorem shiftedModerateSymbols_le_moderateSymbols (h : ((⊤ : Submodule ℝ (ι → ℝ)),
    ({0} : Set (ι → ℝ))) ∈ Θ) :
    shiftedModerateSymbols Θ ≤ moderateSymbols ι :=
  shiftedModerateSymbols_singleton_top_zero (ι := ι) ▸
    shiftedModerateSymbols_anti (Set.singleton_subset_iff.2 h)

end TauCeti

namespace MvPolynomial

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- Every polynomial is a moderate symbol for every set `Θ`. -/
theorem eval_mem_shiftedModerateSymbols (p : MvPolynomial ι ℂ)
    (Θ : Set (Submodule ℝ (ι → ℝ) × Set (ι → ℝ))) :
    (fun z ↦ eval z p) ∈ shiftedModerateSymbols Θ :=
  ⟨differentiable_of_mem_moderateSymbols p.eval_mem_moderateSymbols, fun VY _ M ↦
    ⟨_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (p.eShiftedStripSeminorm_eval_le VY.1 VY.2 M)⟩⟩

end MvPolynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι] {Θ Θ' : Set (Submodule ℝ (ι → ℝ) × Set (ι → ℝ))}
  {μ ν : (ι → ℂ) → ℂ}

/-! ### Rapid symbols -/

/-- The **rapid symbols** for a set `Θ` of pairs `(V, Y)`: the entire functions `μ` all of whose
seminorms `p_{V,Y,M,r}(μ)` with `(V, Y) ∈ Θ` are finite, that is, `μ` decays faster than every
power of `1 + ‖z‖` on each lattice-translated strip, uniformly in the translates. They form a
subspace of the moderate symbols, and an ideal among them
(`TauCeti.mul_mem_shiftedRapidSymbols`). -/
def shiftedRapidSymbols (Θ : Set (Submodule ℝ (ι → ℝ) × Set (ι → ℝ))) :
    Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {μ | Differentiable ℂ μ ∧
    ∀ VY ∈ Θ, ∀ M r : ℝ, eShiftedStripSeminorm VY.1 VY.2 M r μ ≠ ∞}
  add_mem' {μ ν} hμ hν := ⟨hμ.1.add hν.1, fun VY hVY M r ↦ ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨hμ.2 VY hVY M r, hν.2 VY hVY M r⟩)
    (eShiftedStripSeminorm_add_le _ _ M r μ ν)⟩
  zero_mem' := ⟨differentiable_const 0, fun _ _ M r ↦ by simp⟩
  smul_mem' c μ hμ := by
    have hc : c • μ = fun z ↦ c * μ z := funext fun _ ↦ smul_eq_mul ..
    refine ⟨hμ.1.const_smul c, fun VY hVY M r ↦ ?_⟩
    rw [hc, eShiftedStripSeminorm_const_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hμ.2 VY hVY M r)

theorem mem_shiftedRapidSymbols_iff :
    μ ∈ shiftedRapidSymbols Θ ↔ Differentiable ℂ μ ∧
      ∀ VY ∈ Θ, ∀ M r : ℝ, eShiftedStripSeminorm VY.1 VY.2 M r μ ≠ ∞ :=
  Iff.rfl

theorem differentiable_of_mem_shiftedRapidSymbols (hμ : μ ∈ shiftedRapidSymbols Θ) :
    Differentiable ℂ μ :=
  hμ.1

/-- Natural exponents suffice in the definition of rapid symbols. -/
theorem mem_shiftedRapidSymbols_iff_natCast :
    μ ∈ shiftedRapidSymbols Θ ↔ Differentiable ℂ μ ∧
      ∀ VY ∈ Θ, ∀ (M : ℝ) (k : ℕ), eShiftedStripSeminorm VY.1 VY.2 M k μ ≠ ∞ :=
  and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ⟨fun h M k ↦ h M k, fun h M r ↦
    ne_top_of_le_ne_top (h M ⌈r⌉₊)
      (eShiftedStripSeminorm_mono le_rfl subset_rfl le_rfl (Nat.le_ceil r))⟩

/-- Rapid symbols are moderate symbols. -/
theorem shiftedRapidSymbols_le_shiftedModerateSymbols :
    shiftedRapidSymbols Θ ≤ Subalgebra.toSubmodule (shiftedModerateSymbols Θ) :=
  fun _ hμ ↦ ⟨hμ.1, fun VY hVY M ↦ ⟨0, hμ.2 VY hVY M 0⟩⟩

/-- **Rapid symbols are an ideal of the moderate symbols.** The product of a moderate symbol and a
rapid symbol is a rapid symbol: if `p_{V,Y,M,s}(μ)` is finite, then
`p_{V,Y,M,r}(μ ν) ≤ p_{V,Y,M,s}(μ) p_{V,Y,M,r-s}(ν)`. -/
theorem mul_mem_shiftedRapidSymbols (hμ : μ ∈ shiftedModerateSymbols Θ)
    (hν : ν ∈ shiftedRapidSymbols Θ) :
    μ * ν ∈ shiftedRapidSymbols Θ := by
  refine ⟨hμ.1.mul hν.1, fun VY hVY M r ↦ ?_⟩
  obtain ⟨s, hs⟩ := hμ.2 VY hVY M
  have h := eShiftedStripSeminorm_mul_le VY.1 VY.2 M s (r - s) μ ν
  rw [add_sub_cancel] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hs (hν.2 VY hVY M (r - s))) h

/-- Enlarging `Θ` shrinks the rapid symbols. -/
theorem shiftedRapidSymbols_anti (h : Θ ⊆ Θ') :
    shiftedRapidSymbols Θ' ≤ shiftedRapidSymbols Θ :=
  fun _ hμ ↦ ⟨hμ.1, fun VY hVY ↦ hμ.2 VY (h hVY)⟩

/-- The rapid symbols for a union are those rapid for both sets. -/
theorem shiftedRapidSymbols_union :
    shiftedRapidSymbols (Θ ∪ Θ') = shiftedRapidSymbols Θ ⊓ shiftedRapidSymbols Θ' :=
  le_antisymm (le_inf (shiftedRapidSymbols_anti Set.subset_union_left)
      (shiftedRapidSymbols_anti Set.subset_union_right))
    fun _ hμ ↦ ⟨hμ.1.1, fun VY hVY ↦ hVY.elim (hμ.1.2 VY) (hμ.2.2 VY)⟩

/-- For the trivial involution, whose pair is `(⊤, {0})`, the rapid symbols are the rapid symbols
on vertical strips. -/
@[simp]
theorem shiftedRapidSymbols_singleton_top_zero :
    shiftedRapidSymbols {((⊤ : Submodule ℝ (ι → ℝ)), ({0} : Set (ι → ℝ)))} = rapidSymbols ι := by
  ext μ
  simp [mem_shiftedRapidSymbols_iff, mem_rapidSymbols_iff]

/-- If `Θ` contains the trivial pair `(⊤, {0})`, its rapid symbols are rapid symbols on vertical
strips. -/
theorem shiftedRapidSymbols_le_rapidSymbols (h : ((⊤ : Submodule ℝ (ι → ℝ)),
    ({0} : Set (ι → ℝ))) ∈ Θ) :
    shiftedRapidSymbols Θ ≤ rapidSymbols ι :=
  shiftedRapidSymbols_singleton_top_zero (ι := ι) ▸
    shiftedRapidSymbols_anti (Set.singleton_subset_iff.2 h)

end TauCeti

/-! ### Examples: the compact torus -/

section Examples

open TauCeti

/-- On the compact torus `U(1)`, with `h*_ϑ = 0` and `Y_ϑ = ℤ`, the exponential `exp z` is not a
moderate symbol: a bound `eⁿ ≤ C (1 + n) ^ k` uniform in the integers `n` fails. It is a moderate
symbol on vertical strips. -/
example : (fun z : Fin 1 → ℂ ↦ Complex.exp (z 0)) ∉
    shiftedModerateSymbols {(⊥, Set.range fun n : ℤ ↦ fun _ : Fin 1 ↦ (n : ℝ))} := by
  intro h
  obtain ⟨C, k, hC⟩ := (mem_shiftedModerateSymbols_iff_exists_norm_le.1 h).2 _ rfl 0
  -- The integer point `n` lies in the strip of width `0`, so `eⁿ ≤ C (1 + n) ^ k` for all `n`.
  have hn (n : ℕ) : Real.exp n ≤ C * (1 + n) ^ k := by
    have hz : (0 : Fin 1 → ℂ) + (fun i ↦ (((fun _ : Fin 1 ↦ ((n : ℤ) : ℝ)) i : ℝ) : ℂ)) ∈
        shiftedStrip ⊥ (Set.range fun n : ℤ ↦ fun _ : Fin 1 ↦ (n : ℝ)) 0 :=
      add_mem_shiftedStrip ((Submodule.mem_bot ℝ).2 rfl) ((Submodule.mem_bot ℝ).2 rfl) (by simp)
        ⟨n, rfl⟩
    have := hC _ hz
    simp only [zero_add, Int.cast_natCast, Complex.norm_exp, Complex.ofReal_re,
      pi_norm_const, Complex.norm_real, Real.norm_eq_abs, Nat.abs_cast] at this
    exact this
  -- But `e^{1 + n} / (1 + n) ^ k → ∞`.
  have ht := (Real.tendsto_exp_div_pow_atTop k).comp
    ((Filter.tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop))
  obtain ⟨n, hn'⟩ := (ht.eventually_gt_atTop (Real.exp 1 * C)).exists
  have hpos : (0 : ℝ) < (1 + n) ^ k := by positivity
  simp only [Function.comp_apply, Real.exp_add, lt_div_iff₀ hpos] at hn'
  nlinarith [hn n, Real.exp_pos 1]

/-- On the compact torus `U(1)`, with `h*_ϑ = 0` and `Y_ϑ = ℤ`, every seminorm of `sin (π z)` is
`0`, since the strips consist of the integers, although `sin (π z)` is not the zero function: these
seminorms alone do not separate entire functions. -/
example (M r : ℝ) : eShiftedStripSeminorm ⊥ (Set.range fun n : ℤ ↦ fun _ : Fin 1 ↦ (n : ℝ)) M r
    (fun z ↦ Complex.sin (Real.pi * z 0)) = 0 ∧
    Complex.sin (Real.pi * Complex.I) ≠ 0 := by
  refine ⟨le_antisymm (eShiftedStripSeminorm_le_iff.2 fun z hz ↦ ?_) zero_le, ?_⟩
  · obtain ⟨α, hre, him, -, -, ⟨n, rfl⟩, rfl⟩ := mem_shiftedStrip_iff.1 hz
    have hα : α 0 = 0 := by
      apply Complex.ext
      · simpa using congrFun ((Submodule.mem_bot ℝ).1 hre) 0
      · simpa using congrFun ((Submodule.mem_bot ℝ).1 him) 0
    simp [hα, mul_comm (Real.pi : ℂ), Complex.sin_int_mul_pi]
  · rw [Complex.sin_mul_I, mul_ne_zero_iff]
    refine ⟨?_, Complex.I_ne_zero⟩
    rw [← Complex.ofReal_sinh, Complex.ofReal_ne_zero]
    rw [Real.sinh_eq]
    have := Real.exp_lt_exp.2 (neg_lt_self Real.pi_pos)
    linarith

end Examples
