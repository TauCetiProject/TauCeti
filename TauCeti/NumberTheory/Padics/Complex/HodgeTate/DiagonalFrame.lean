/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Frame

import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Basic

/-!
# Hodge–Tate frames and kernel elimination from diagonal-power period matrices

For a commutative ring `R` with `θ : R →+* ℂ_p`, a faithful `R`-algebra `K` (such as
`B_dR⁺ ⊆ B_dR`), ring endomorphisms `φR` of `R` and `φK` of `K` such that `φK` extends `φR` on `R`
and `θ ∘ φR = g • θ`, and a unit `t : Kˣ` with `φK t = c • t` (`c : Rˣ`) and
`θ c = twist 1 g.toRingEquiv`, invariance `N * (W * diag (t ^ k i)).map φK = W * diag (t ^ k i)`
implies the column Hodge–Tate equation for `W.map θ`
(`PadicComplex.col_eq_of_mul_diagonal_zpow_eq`). Any matrix satisfying this
equation intertwines the twisted Galois action with `v ↦ N *ᵥ (g • v)`
(`PadicComplex.mulVec_twist_of_col_eq`), so along `F ≥ 𝓝 1` a singular such matrix admits an
algebraic, integral, single-weight-supported, eventually `F`-fixed kernel vector with a coordinate
equal to `1` (`PadicComplex.exists_mem_ker_of_not_isUnit_of_col_eq`,
`PadicComplex.exists_mem_ker_of_not_isUnit_mul_diagonal_zpow`), while an invertible `W.map θ` is a
column Hodge–Tate frame (`PadicComplex.isHodgeTateFrame_of_mul_diagonal_zpow`) and hence witnesses
the Hodge–Tate jump multiset `Finset.univ.val.map k`
(`PadicComplex.hasHodgeTateJumps_of_mul_diagonal_zpow`).

## Provenance

Adapted and generalized from `New.Period.IsHodgeTateFrame.mulVec_twist`,
`New.Period.isHodgeTateFrame_of_hodgeMatrix`, and the kernel-elimination step of
`New.Period.exists_isHodgeFrame` in `src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` of
grh-lean (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §2.
-/

public section

open Topology Filter Matrix

namespace PadicComplex

section ColumnEquation

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- If `N *ᵥ (g • P.col j) = twist (-k j) g.toRingEquiv • P.col j` for all `j`, then `P`
intertwines `w ↦ (twist (-k j) g.toRingEquiv * g • w j)_j` with `v ↦ N *ᵥ (g • v)`. -/
theorem mulVec_twist_of_col_eq {N P : Matrix ι ι ℂ_[p]} {k : ι → ℤ}
    {g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hcol : ∀ j : ι, N *ᵥ (g • P.col j) = twist (-k j) g.toRingEquiv • P.col j)
    (w : ι → ℂ_[p]) :
    P *ᵥ (fun j ↦ twist (-k j) g.toRingEquiv * g • w j) = N *ᵥ (g • (P *ᵥ w)) := by
  funext i
  have hentry (j : ι) : twist (-k j) g.toRingEquiv * P i j = ∑ m, N i m * g • P m j :=
    (congrFun (hcol j) i).symm
  calc (P *ᵥ fun j ↦ twist (-k j) g.toRingEquiv * g • w j) i
      = ∑ j, (twist (-k j) g.toRingEquiv * P i j) * g • w j := by
        simp only [Matrix.mulVec, dotProduct, mul_left_comm, mul_assoc]
    _ = ∑ j, ∑ m, N i m * g • P m j * g • w j := by simp only [hentry, Finset.sum_mul]
    _ = ∑ m, ∑ j, N i m * g • P m j * g • w j := Finset.sum_comm
    _ = (N *ᵥ (g • (P *ᵥ w))) i := by
        simp [Matrix.mulVec, dotProduct, algEquiv_smul_sum, algEquiv_smul_mul, Finset.mul_sum,
          mul_assoc]

/-- A singular matrix `P : Matrix ι ι ℂ_[p]` satisfying the column Hodge–Tate equation along
`F ≥ 𝓝 1` has an algebraic, integral, eventually `F`-fixed kernel vector `a : ι → PadicAlgCl p`
with `a i = 1` for some `i` and `a x = 0` whenever `k x ≠ k i`. -/
theorem exists_mem_ker_of_not_isUnit_of_col_eq [DecidableEq ι]
    {F : Filter (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hF : 𝓝 1 ≤ F)
    {N : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → Matrix ι ι ℂ_[p]} {P : Matrix ι ι ℂ_[p]}
    {k : ι → ℤ} (hP : ¬IsUnit P)
    (hcol : ∀ᶠ g in F, ∀ j : ι, N g *ᵥ (g • P.col j) = twist (-k j) g.toRingEquiv • P.col j) :
    ∃ (a : ι → PadicAlgCl p) (i : ι), P *ᵥ ((↑) ∘ a) = 0 ∧ a i = 1 ∧
      (∀ x : ι, ‖a x‖ ≤ 1) ∧ (∀ x : ι, k x ≠ k i → a x = 0) ∧
      ∀ᶠ g in F, ∀ x : ι, g (a x) = a x := by
  have hker_ne : LinearMap.ker P.mulVecLin ≠ ⊥ := by
    refine (LinearMap.bot_lt_ker_of_det_eq_zero ?_).ne'
    rw [Matrix.det_mulVecLin]
    exact by_contra fun h0 ↦ hP ((Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr h0))
  have hspan := eq_span_of_forall_eventually_cyclotomicCharacter_zpow_mul_smul_mem
    (u := fun j ↦ -k j) (W := LinearMap.ker P.mulVecLin) hF fun w hw ↦ hcol.mono fun g hg ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
      have htw := mulVec_twist_of_col_eq hg w
      simp only [twist_def] at htw
      have hzero : g • (0 : ι → ℂ_[p]) = 0 := funext fun _ ↦ by
        simpa only [Pi.smul_apply, Pi.zero_apply] using algEquiv_smul_zero (σ := g)
      rw [htw, hw, hzero, Matrix.mulVec_zero]
  have hne : ({a : ι → ℂ_[p] | a ∈ LinearMap.ker P.mulVecLin ∧ (∀ᶠ g in F, g • a = a) ∧
      ∃ i, a i = 1 ∧ ∀ x, a x ∈ Set.range ((↑) : PadicAlgCl p → ℂ_[p]) ∧ ‖a x‖ ≤ 1 ∧
        (-k x ≠ -k i → a x = 0)}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hker_ne (by rwa [hempty, Submodule.span_empty] at hspan)
  obtain ⟨v, hvker, hvfix, i, hvi, hvx⟩ := hne
  choose a ha using fun x ↦ (hvx x).left
  have hfa : ((↑) ∘ a : ι → ℂ_[p]) = v := funext ha
  refine ⟨a, i, hfa.symm ▸ hvker,
    UniformSpace.Completion.coe_inj.mp (by rw [ha i, hvi, UniformSpace.Completion.coe_one]),
    fun x ↦ by rw [← UniformSpace.Completion.norm_coe, ha x]; exact (hvx x).right.left,
    fun x hkx ↦ UniformSpace.Completion.coe_inj.mp (by
      rw [ha x, (hvx x).right.right (fun h ↦ hkx (neg_injective h)),
        UniformSpace.Completion.coe_zero]), ?_⟩
  filter_upwards [hvfix] with g hg x
  have hgx := congrFun hg x
  rw [Pi.smul_apply, ← ha x, UniformSpace.Completion.algEquiv_smul_coe] at hgx
  exact UniformSpace.Completion.coe_inj.mp hgx

end ColumnEquation

section DiagonalPower

variable {p : ℕ} [Fact p.Prime] {ι R K : Type*} [Fintype ι] [DecidableEq ι]
  [CommRing R] [CommRing K] [Algebra R K] [FaithfulSMul R K]

private theorem map_units_zpow_of_eq {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {u : Aˣ} {v : Bˣ} (h : f u = v) (n : ℤ) :
    f ((u ^ n : Aˣ) : A) = ((v ^ n : Bˣ) : B) := by
  have hu : Units.map (f : A →* B) u = v := Units.ext (by simpa using h)
  have hz := congrArg (fun x : Bˣ ↦ ((x ^ n : Bˣ) : B)) hu
  simpa [← map_zpow] using hz

/-- Invariance of `W * diag (t ^ k i)` under `M ↦ N * M.map φK` over a faithful `R`-algebra `K`
implies the column Hodge–Tate equation of weights `k` for `W.map θ`, when `φK` extends `φR` on `R`,
`θ ∘ φR = g • θ`, `φK t = c • t`, and `θ c = twist 1 g.toRingEquiv`. -/
theorem col_eq_of_mul_diagonal_zpow_eq {θ : R →+* ℂ_[p]}
    {g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} {φR : R →+* R} {φK : K →+* K}
    (hφ : ∀ x : R, φK (algebraMap R K x) = algebraMap R K (φR x))
    (hθ : ∀ x : R, θ (φR x) = g • θ x) {t : Kˣ} {c : Rˣ}
    (ht : φK t = algebraMap R K c * t) (hc : θ c = twist 1 g.toRingEquiv)
    {N W : Matrix ι ι R} {k : ι → ℤ}
    (hinv : N.map (algebraMap R K) *
        (W.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)).map φK =
      W.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) (l : ι) :
    N.map θ *ᵥ (g • (W.map θ).col l) = twist (-k l) g.toRingEquiv • (W.map θ).col l := by
  have htz (n : ℤ) : φK ((t ^ n : Kˣ) : K) = algebraMap R K ((c ^ n : Rˣ) : R) * (t ^ n : Kˣ) := by
    have h := map_units_zpow_of_eq φK (u := t) (v := Units.map (algebraMap R K : R →* K) c * t)
      (by simpa using ht) n
    simpa [mul_zpow, ← map_zpow] using h
  have hθc (n : ℤ) : θ ((c ^ n : Rˣ) : R) = twist n g.toRingEquiv := by
    have h := map_units_zpow_of_eq θ (u := c)
      (v := Units.mk0 (twist 1 g.toRingEquiv) (twist_ne_zero 1 _)) (by simpa using hc) n
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← twist_zsmul, smul_eq_mul, mul_one] at h
    exact h
  funext i
  have hentry : (∑ m, N i m * φR (W m l)) * ((c ^ k l : Rˣ) : R) = W i l := by
    apply FaithfulSMul.algebraMap_injective R K
    apply (Units.mul_left_inj (t ^ k l)).mp
    have h1 := congrFun (congrFun hinv i) l
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at h1
    simp only [Matrix.map_apply, Matrix.mul_diagonal, map_mul, hφ, htz,
      ← mul_assoc, ← Finset.sum_mul] at h1
    simpa only [map_mul, map_sum, ← mul_assoc] using h1
  have hθe := congrArg θ hentry
  simp only [map_mul, map_sum, hθ, hθc] at hθe
  have hmul := congrArg (twist (-k l) g.toRingEquiv * ·) hθe
  rw [← mul_assoc, mul_comm (twist (-k l) g.toRingEquiv), mul_assoc,
    twist_neg_mul_twist, mul_one] at hmul
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, Matrix.col_apply,
    smul_eq_mul] using hmul

section Family

variable {θ : R →+* ℂ_[p]}
  {φR : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → R →+* R}
  {φK : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → K →+* K}
  {t : Kˣ} {c : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → Rˣ}

/-- Kernel elimination for a singular reduction `W.map θ` of a diagonal-power period matrix
`W * diag (t ^ k i)` that is eventually invariant along `F ≥ 𝓝 1` under `M ↦ N g * M.map (φK g)`,
assuming the `θ`/`φR`/`φK`/`t`/`c` compatibility hypotheses of `col_eq_of_mul_diagonal_zpow_eq`
for all `g`. -/
theorem exists_mem_ker_of_not_isUnit_mul_diagonal_zpow
    {F : Filter (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hF : 𝓝 1 ≤ F)
    (hφ : ∀ g x, φK g (algebraMap R K x) = algebraMap R K (φR g x))
    (hθ : ∀ g x, θ (φR g x) = g • θ x) (ht : ∀ g, φK g t = algebraMap R K (c g) * t)
    (hc : ∀ g, θ (c g) = twist 1 g.toRingEquiv)
    {N : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → Matrix ι ι R} {W : Matrix ι ι R} {k : ι → ℤ}
    (hW : ¬IsUnit (W.map θ))
    (hinv : ∀ᶠ g in F, (N g).map (algebraMap R K) *
        (W.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)).map (φK g) =
      W.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) :
    ∃ (a : ι → PadicAlgCl p) (i : ι), W.map θ *ᵥ ((↑) ∘ a) = 0 ∧ a i = 1 ∧
      (∀ x : ι, ‖a x‖ ≤ 1) ∧ (∀ x : ι, k x ≠ k i → a x = 0) ∧
      ∀ᶠ g in F, ∀ x : ι, g (a x) = a x :=
  exists_mem_ker_of_not_isUnit_of_col_eq hF (N := fun g ↦ (N g).map θ) hW <|
    hinv.mono fun g hg ↦ col_eq_of_mul_diagonal_zpow_eq (hφ g) (hθ g) (ht g) (hc g) hg

/-- An invertible reduction `W.map θ` of a diagonal-power period matrix `W * diag (t ^ k i)`
that is eventually invariant along `comap j (𝓝 1)` under the matrix of `ρ g` in `e` via `α`
(`M ↦ (((ρ g).toMatrix e e).map α).map (algebraMap R K) * M.map (φK (j g))`), with `θ.comp α = γ`
and the `θ`/`φR`/`φK`/`t`/`c` compatibility hypotheses of `col_eq_of_mul_diagonal_zpow_eq`, is a
column Hodge–Tate frame of weights `k`. -/
theorem isHodgeTateFrame_of_mul_diagonal_zpow {Γ A T : Type*} [Monoid Γ] [CommSemiring A]
    [AddCommMonoid T] [Module A T] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
    {ρ : Representation A Γ T} {γ : A →+* ℂ_[p]} {e : Module.Basis ι A T}
    {α : A →+* R} (hγα : θ.comp α = γ)
    (hφ : ∀ g x, φK g (algebraMap R K x) = algebraMap R K (φR g x))
    (hθ : ∀ g x, θ (φR g x) = g • θ x) (ht : ∀ g, φK g t = algebraMap R K (c g) * t)
    (hc : ∀ g, θ (c g) = twist 1 g.toRingEquiv) {W : Matrix ι ι R} {k : ι → ℤ}
    (hW : IsUnit (W.map θ))
    (hinv : ∀ᶠ g in comap j (𝓝 1),
      (((ρ g).toMatrix e e).map α).map (algebraMap R K) *
        (W.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)).map (φK (j g)) =
      W.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) :
    IsHodgeTateFrame j ρ γ e (W.map θ) k :=
  (isHodgeTateFrame_iff e (W.map θ) k).mpr ⟨hW, hinv.mono fun g hg l ↦ by
    have hcol := col_eq_of_mul_diagonal_zpow_eq (hφ (j g)) (hθ (j g)) (ht (j g)) (hc (j g)) hg l
    simpa only [Matrix.map_map, ← RingHom.coe_comp, hγα] using hcol⟩

/-- An invertible reduction `W.map θ` of a diagonal-power period matrix `W * diag (t ^ k i)` that is
eventually invariant along `comap j (𝓝 1)` determines the Hodge–Tate jump multiset
`Finset.univ.val.map k` of `ρ` at `γ = θ ∘ α`. -/
theorem hasHodgeTateJumps_of_mul_diagonal_zpow {Γ A T : Type*} [Monoid Γ] [CommSemiring A]
    [AddCommMonoid T] [Module A T] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
    (hj : Set.range j ∈ 𝓝 1) {ρ : Representation A Γ T} {γ : A →+* ℂ_[p]}
    (e : Module.Basis ι A T) (hγ : ∀ a : A, ∀ᶠ g in comap j (𝓝 1), j g • γ a = γ a)
    {α : A →+* R} (hγα : θ.comp α = γ)
    (hφ : ∀ g x, φK g (algebraMap R K x) = algebraMap R K (φR g x))
    (hθ : ∀ g x, θ (φR g x) = g • θ x) (ht : ∀ g, φK g t = algebraMap R K (c g) * t)
    (hc : ∀ g, θ (c g) = twist 1 g.toRingEquiv) {W : Matrix ι ι R} {k : ι → ℤ}
    (hW : IsUnit (W.map θ))
    (hinv : ∀ᶠ g in comap j (𝓝 1),
      (((ρ g).toMatrix e e).map α).map (algebraMap R K) *
        (W.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)).map (φK (j g)) =
      W.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) :
    HasHodgeTateJumps j ρ γ (Finset.univ.val.map k) :=
  hasHodgeTateJumps_of_cols hj hγ <|
    isHodgeTateFrame_of_mul_diagonal_zpow (e := e) hγα hφ hθ ht hc hW hinv

end Family

end DiagonalPower

end PadicComplex
