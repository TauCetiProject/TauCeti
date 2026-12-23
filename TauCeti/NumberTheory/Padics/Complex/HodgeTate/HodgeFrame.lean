/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.DiagonalFrame
public import TauCeti.RingTheory.DiscreteValuationRing.ColumnReduction
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Hodge frames over a discrete valuation ring of de Rham type

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `π`, with a map
`θ : R →+* ℂ_p` whose kernel is the maximal ideal, a section `s : ℚ_p^alg →+* R` of `θ`, and
compatible actions `φR g`, `φK g` of `Gal(ℚ_p^alg / ℚ_p)` on `R` and `K` such that `θ` and `s` are
equivariant and `g π = c g * π` with `θ (c g) = χ(g)`. An invertible matrix `U` over `K` with
`N g * U.map (φK g) = U` for `F`-almost all `g` (`F ≥ 𝓝 1`) then has a **Hodge frame**
(`PadicComplex.exists_hodge_frame`): a matrix `Y ∈ SL_ι(ℚ_p^alg)` with integral entries, fixed by
`F`-almost all `g`, such that `U * Y = W * diag (π ^ k i)` with `W` invertible over `R`.

The proof is the minimal-determinant descent `Irreducible.exists_isUnit_mul_diagonal_zpow` for the
submonoid of integral, eventually fixed `Y`, whose kernel-elimination step is
`PadicComplex.exists_mem_ker_of_not_isUnit_mul_diagonal_zpow`.

The case of interest is `R = B_dR⁺` of `𝓞_ℂ_p` with its Galois action, `π = t` and `s` the
embedding of `ℚ_p^alg`.

## Provenance

Adapted from `New.Period.exists_isHodgeFrame` in
`src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from https://github.com/lsernau/grh-lean, generalized
from `B_dR⁺` to a discrete valuation ring with the listed structure.
-/

public section

open Matrix Topology Filter IsUltrametricDist

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {ι R K : Type*} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "G" => (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)

/-- The matrices in `SL_ι(ℚ_p^alg)` with integral entries that are fixed by `F`-almost all `g`. -/
def integralFixedSL (F : Filter G) : Submonoid (SpecialLinearGroup ι (PadicAlgCl p)) where
  carrier := {Y | (∀ i j, ‖(Y : Matrix ι ι (PadicAlgCl p)) i j‖ ≤ 1) ∧
    ∀ᶠ g : G in F, (Y : Matrix ι ι (PadicAlgCl p)).map g = Y}
  mul_mem' {Y Y'} hY hY' := by
    refine ⟨fun i j ↦ ?_, ?_⟩
    · rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply]
      refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun l _ ↦ ?_
      rw [norm_mul]
      exact (mul_le_mul (hY.1 i l) (hY'.1 l j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · filter_upwards [hY.2, hY'.2] with g hg hg'
      rw [SpecialLinearGroup.coe_mul]
      exact (Matrix.map_mul (f := (g : PadicAlgCl p →+* PadicAlgCl p))).trans
        (congrArg₂ (· * ·) hg hg')
  one_mem' := by
    refine ⟨fun i j ↦ ?_, .of_forall fun g ↦ ?_⟩
    · rw [SpecialLinearGroup.coe_one, Matrix.one_apply]
      split_ifs <;> simp
    · rw [SpecialLinearGroup.coe_one]
      exact Matrix.map_one _ (map_zero g) (map_one g)

/-- Membership in `integralFixedSL F`. -/
theorem mem_integralFixedSL {F : Filter G} {Y : SpecialLinearGroup ι (PadicAlgCl p)} :
    Y ∈ integralFixedSL F ↔ (∀ i j, ‖(Y : Matrix ι ι (PadicAlgCl p)) i j‖ ≤ 1) ∧
      ∀ᶠ g : G in F, (Y : Matrix ι ι (PadicAlgCl p)).map g = Y :=
  Iff.rfl

variable {θ : R →+* ℂ_[p]} {s : PadicAlgCl p →+* R}
  {φR : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → R →+* R}
  {φK : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → K →+* K}
  {π : R} {c : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → Rˣ}

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- If `U * s(Y) = W * diag d` with `Y` fixed by `F`-almost all `g` and `U` invariant under
`M ↦ N g * M.map (φK g)` for `F`-almost all `g`, then so is `W * diag d`. -/
theorem eventually_mul_map_eq_of_mul_eq
    (hφ : ∀ (g : G) x, φK g (algebraMap R K x) = algebraMap R K (φR g x))
    (hsφ : ∀ (g : G) a, φR g (s a) = s (g a)) {F : Filter G} {N : G → Matrix ι ι R}
    {U : Matrix ι ι K} (hinv : ∀ᶠ g in F, (N g).map (algebraMap R K) * U.map (φK g) = U)
    {Y : SpecialLinearGroup ι (PadicAlgCl p)} (hY : Y ∈ integralFixedSL F) {W : Matrix ι ι R}
    {d : ι → K} (hUY : U * (Y : Matrix ι ι (PadicAlgCl p)).map (algebraMap R K ∘ s) =
      W.map (algebraMap R K) * diagonal d) :
    ∀ᶠ g in F, (N g).map (algebraMap R K) * (W.map (algebraMap R K) * diagonal d).map (φK g) =
      W.map (algebraMap R K) * diagonal d := by
  filter_upwards [hinv, hY.2] with g hg hYg
  have hfix : ((Y : Matrix ι ι (PadicAlgCl p)).map (algebraMap R K ∘ s)).map (φK g) =
      (Y : Matrix ι ι (PadicAlgCl p)).map (algebraMap R K ∘ s) := by
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply, Function.comp_apply, hφ g, hsφ g,
      ← Matrix.map_apply (f := g), hYg]
  rw [← hUY, Matrix.map_mul, hfix, ← mul_assoc, hg]

omit [IsDomain R] [IsDiscreteValuationRing R] [Fintype ι] [DecidableEq ι] in
/-- The image of the uniformizer `π` in `K`, as a unit on which `φK g` acts by `c g`. -/
theorem exists_units_coe_zpow_eq
    (hφ : ∀ (g : G) x, φK g (algebraMap R K x) = algebraMap R K (φR g x))
    (hπ : Irreducible π) (hπφ : ∀ g : G, φR g π = c g * π) :
    ∃ t : Kˣ, (∀ n : ℤ, ((t ^ n : Kˣ) : K) = algebraMap R K π ^ n) ∧
      ∀ g : G, φK g t = algebraMap R K (c g) * t := by
  have hπK : algebraMap R K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hπ.ne_zero
  refine ⟨Units.mk0 _ hπK, fun n ↦ ?_, fun g ↦ ?_⟩
  · rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · rw [Units.val_mk0, hφ g, hπφ g, map_mul]

/-- The kernel-elimination step of `exists_hodge_frame`: a singular `W` in a factorization
`U * Y = W * diag (π ^ k i)` with `Y` integral and eventually fixed admits a residual kernel
vector supported on one weight, whose column operation is again integral and eventually fixed. -/
theorem exists_updateCol_mem_of_not_isUnit (hθ : ∀ x, θ x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R)
    (hs : ∀ a, θ (s a) = a)
    (hφ : ∀ (g : G) x, φK g (algebraMap R K x) = algebraMap R K (φR g x))
    (hθφ : ∀ (g : G) x, θ (φR g x) = g • θ x) (hsφ : ∀ (g : G) a, φR g (s a) = s (g a))
    (hπ : Irreducible π) (hπφ : ∀ g : G, φR g π = c g * π)
    (hc : ∀ g : G, θ (c g) = twist 1 g.toRingEquiv)
    {F : Filter G} (hF : 𝓝 1 ≤ F) {N : G → Matrix ι ι R} {U : Matrix ι ι K}
    (hinv : ∀ᶠ g in F, (N g).map (algebraMap R K) * U.map (φK g) = U) (W : Matrix ι ι R)
    (Y : SpecialLinearGroup ι (PadicAlgCl p)) (k : ι → ℤ) (hY : Y ∈ integralFixedSL F)
    (hUY : U * (Y : Matrix ι ι (PadicAlgCl p)).map (algebraMap R K ∘ s) =
      W.map (algebraMap R K) * diagonal (fun j ↦ algebraMap R K π ^ k j))
    (hW : ¬IsUnit W) :
    ∃ (i : ι) (a : ι → R), (∀ x, k x = k i ∨ a x = 0) ∧
      W.map (IsLocalRing.residue R) *ᵥ (IsLocalRing.residue R ∘ a) = 0 ∧
      ∃ E ∈ (integralFixedSL F).map (SpecialLinearGroup.map (n := ι) s),
        (E : Matrix ι ι R) = (1 : Matrix ι ι R).updateCol i a := by
  obtain ⟨t, htk, ht⟩ := exists_units_coe_zpow_eq hφ hπ hπφ
  have hWθ : ¬IsUnit (W.map θ) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      (hθ _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (mt (Matrix.isUnit_iff_isUnit_det W).mpr
        hW))]
    exact not_isUnit_zero
  obtain ⟨a, i, hker, hai, hnorm, hk, hfix⟩ :=
    exists_mem_ker_of_not_isUnit_mul_diagonal_zpow (t := t) hF hφ hθφ ht hc
      (N := N) (W := W) (k := k) hWθ <| by
      simpa only [htk] using eventually_mul_map_eq_of_mul_eq hφ hsφ hinv hY hUY
  let E₀ : SpecialLinearGroup ι (PadicAlgCl p) :=
    ⟨(1 : Matrix ι ι (PadicAlgCl p)).updateCol i a, by rw [Matrix.det_one_updateCol, hai]⟩
  refine ⟨i, s ∘ a, fun x ↦ ?_, funext fun m ↦ ?_, SpecialLinearGroup.map s E₀,
    ⟨E₀, mem_integralFixedSL.mpr ⟨fun x j ↦ ?_, ?_⟩, rfl⟩, ?_⟩
  · by_cases hx : k x = k i
    · exact .inl hx
    · exact .inr (by rw [Function.comp_apply, hk x hx, map_zero])
  · rw [Pi.zero_apply, ← RingHom.map_mulVec,
      IsLocalRing.residue_eq_zero_iff, ← hθ, RingHom.map_mulVec]
    have : θ ∘ (s ∘ a) = (↑) ∘ a := funext fun x ↦ hs (a x)
    rw [this, hker, Pi.zero_apply]
  · change ‖(1 : Matrix ι ι (PadicAlgCl p)).updateCol i a x j‖ ≤ 1
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hnorm x
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · filter_upwards [hfix] with g hg
    ext x j
    change g ((1 : Matrix ι ι (PadicAlgCl p)).updateCol i a x j) =
      (1 : Matrix ι ι (PadicAlgCl p)).updateCol i a x j
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hg x
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · ext x j
    change s ((1 : Matrix ι ι (PadicAlgCl p)).updateCol i a x j) = _
    rw [Matrix.updateCol_apply, Matrix.updateCol_apply]
    split_ifs
    · rfl
    · rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp

/-- **Hodge frames.** Over a discrete valuation ring `R` of de Rham type (see the module
docstring), an invertible matrix `U` over `K` with `N g * U.map (φK g) = U` for `F`-almost all `g`
has a factorization `U * Y = W * diag (π ^ k i)` with `W` invertible over `R` and
`Y ∈ SL_ι(ℚ_p^alg)` integral and fixed by `F`-almost all `g`. Then `W * diag (π ^ k i)` is invariant
for `F`-almost all `g`, and the columns of `θ(W)` are Hodge–Tate vectors of weights `k`. -/
theorem exists_hodge_frame (hθ : ∀ x, θ x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R)
    (hs : ∀ a, θ (s a) = a)
    (hφ : ∀ (g : G) x, φK g (algebraMap R K x) = algebraMap R K (φR g x))
    (hθφ : ∀ (g : G) x, θ (φR g x) = g • θ x) (hsφ : ∀ (g : G) a, φR g (s a) = s (g a))
    (hπ : Irreducible π) (hπφ : ∀ g : G, φR g π = c g * π)
    (hc : ∀ g : G, θ (c g) = twist 1 g.toRingEquiv)
    {F : Filter G} (hF : 𝓝 1 ≤ F) {N : G → Matrix ι ι R} {U : Matrix ι ι K} (hU : IsUnit U)
    (hinv : ∀ᶠ g in F, (N g).map (algebraMap R K) * U.map (φK g) = U) :
    ∃ Y ∈ integralFixedSL (ι := ι) F, ∃ (W : Matrix ι ι R) (k : ι → ℤ), IsUnit W ∧
      U * (Y : Matrix ι ι (PadicAlgCl p)).map (algebraMap R K ∘ s) =
        W.map (algebraMap R K) * diagonal (fun j ↦ algebraMap R K π ^ k j) ∧
      (∀ᶠ g in F, (N g).map (algebraMap R K) *
          (W.map (algebraMap R K) * diagonal (fun j ↦ algebraMap R K π ^ k j)).map (φK g) =
        W.map (algebraMap R K) * diagonal (fun j ↦ algebraMap R K π ^ k j)) ∧
      ∀ᶠ g in F, ∀ l, (N g).map θ *ᵥ (g • (W.map θ).col l) =
        twist (-k l) g.toRingEquiv • (W.map θ).col l := by
  have hYs (Y₀ : SpecialLinearGroup ι (PadicAlgCl p)) :
      ((SpecialLinearGroup.map s Y₀ : SpecialLinearGroup ι R) : Matrix ι ι R).map
        (algebraMap R K) = (Y₀ : Matrix ι ι (PadicAlgCl p)).map (algebraMap R K ∘ s) := by
    ext i j
    rfl
  obtain ⟨Y, W, k, ⟨Y₀, hY₀, rfl⟩, hW, hUY⟩ :=
    hπ.exists_isUnit_mul_diagonal_zpow ((integralFixedSL F).map (SpecialLinearGroup.map s)) hU
      fun W Y k hY hUY hW ↦ by
        obtain ⟨Y₀, hY₀, rfl⟩ := hY
        exact exists_updateCol_mem_of_not_isUnit hθ hs hφ hθφ hsφ hπ hπφ hc hF hinv W Y₀ k hY₀
          (hYs Y₀ ▸ hUY) hW
  rw [hYs] at hUY
  have hWinv := eventually_mul_map_eq_of_mul_eq hφ hsφ hinv hY₀ hUY
  obtain ⟨t, htk, ht⟩ := exists_units_coe_zpow_eq hφ hπ hπφ
  refine ⟨Y₀, hY₀, W, k, hW, hUY, hWinv, hWinv.mono fun g hg l ↦ ?_⟩
  exact col_eq_of_mul_diagonal_zpow_eq (hφ g) (hθφ g) (ht g) (hc g) (by simpa only [htk] using hg) l

end PadicComplex
