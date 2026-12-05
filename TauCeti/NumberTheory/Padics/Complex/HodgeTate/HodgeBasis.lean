/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.DiagonalFrame

/-!
# Hodge bases from diagonal-power period matrices

For a commutative semiring `R`, an `R`-algebra `K` (such as `B_dR⁺ ⊆ B_dR`), an invertible matrix
`W : (Matrix ι ι R)ˣ`, a unit `t : Kˣ`, and integers `k : ι → ℤ`, left multiplication by
`H = W.map (algebraMap R K) * diag (t ^ k i)` is a `K`-linear automorphism of `ι → K`. Its inverse
maps `R^ι` onto `∏ i, t ^ (-k i) · R` and intertwines twisted coordinate actions preserving `H` with
entrywise actions (`PadicComplex.exists_linearEquiv_mulVec_comp_of_mul_diagonal_zpow`). Combined
with `PadicComplex.isHodgeTateFrame_of_mul_diagonal_zpow` and
`PadicComplex.hasHodgeTateJumps_of_cols`, this yields a Hodge basis
(`PadicComplex.exists_hodgeBasis_of_mul_diagonal_zpow`) with jump multiset
`Finset.univ.val.map k`.

## Provenance

Adapted and generalized from `New.Period.hodgeMatrix_mulVec_mul_zpow_inv`,
`New.Period.exists_comp_eq_hodgeMatrix_mulVec_iff`, and
`New.Period.IsPotentiallyCrystalline.exists_hodge_basis` in `src/Lib/PadicHodge/BlochKato.lean` of
grh-lean (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, in *The Grothendieck
  Festschrift*, Vol. I, Progr. Math. **86** (1990), 333–400.
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §6.3.
-/

public section

open Topology Filter Matrix

namespace PadicComplex

section DiagonalPowerBasis

variable {ι R K : Type*} [Fintype ι] [DecidableEq ι]
  [CommSemiring R] [CommSemiring K] [Algebra R K]

/-- Left multiplication by `W.map (algebraMap R K) * diag (t ^ k i)` sends the vector with
coordinates `algebraMap R K (f i) * t ^ (-k i)` to `algebraMap R K ∘ (W *ᵥ f)`. -/
theorem mul_diagonal_zpow_mulVec_mul_zpow_inv (W : Matrix ι ι R) (t : Kˣ) (k : ι → ℤ)
    (f : ι → R) :
    (W.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) *ᵥ
        (fun i ↦ algebraMap R K (f i) * ((t ^ (-k i) : Kˣ) : K)) =
      algebraMap R K ∘ (W *ᵥ f) := by
  have hdiag : (Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) *ᵥ
      (fun i ↦ algebraMap R K (f i) * ((t ^ (-k i) : Kˣ) : K)) = algebraMap R K ∘ f :=
    funext fun i ↦ by
      rw [Matrix.mulVec_diagonal, Function.comp_apply, mul_left_comm, ← Units.val_mul,
        ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one]
  rw [← Matrix.mulVec_mulVec, hdiag]
  exact (funext ((algebraMap R K).map_mulVec W f)).symm

/-- For an invertible matrix `W : (Matrix ι ι R)ˣ`, a vector `b : ι → K` has
`(W.map (algebraMap R K) * diag (t ^ k i)) *ᵥ b` in the image of `ι → R` if and only if each
coordinate `b i` lies in `t ^ (-k i) · R`. -/
theorem exists_comp_eq_mul_diagonal_zpow_mulVec_iff (W : (Matrix ι ι R)ˣ) (t : Kˣ) (k : ι → ℤ)
    (b : ι → K) :
    (∃ x : ι → R, algebraMap R K ∘ x =
        (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) *ᵥ b) ↔
      ∀ i : ι, ∃ r : R, b i = algebraMap R K r * ((t ^ (-k i) : Kˣ) : K) := by
  constructor
  · rintro ⟨x, hx⟩
    let f : ι → R := (↑W⁻¹ : Matrix ι ι R) *ᵥ x
    have hinv : ((Matrix.diagonal fun j ↦ ((t ^ (-k j) : Kˣ) : K)) *
          (↑W⁻¹ : Matrix ι ι R).map (algebraMap R K)) *
        (W.val.map (algebraMap R K) * Matrix.diagonal fun j ↦ ((t ^ k j : Kˣ) : K)) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((↑W⁻¹ : Matrix ι ι R).map _),
        ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, W.inv_mul, map_one,
        Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      simp [← Units.val_mul]
    have hWf : algebraMap R K ∘ (W.val *ᵥ f) =
        (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) *ᵥ b := by
      simp [f, Matrix.mulVec_mulVec, hx]
    have heq := congrArg (((Matrix.diagonal fun j ↦ ((t ^ (-k j) : Kˣ) : K)) *
      (↑W⁻¹ : Matrix ι ι R).map (algebraMap R K)) *ᵥ ·)
      ((mul_diagonal_zpow_mulVec_mul_zpow_inv W.val t k f).trans hWf)
    exact fun i ↦ ⟨f i, by
      simpa only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using (congrFun heq i).symm⟩
  · intro hb; choose f hf using hb
    exact ⟨W.val *ᵥ f, by
      rw [← mul_diagonal_zpow_mulVec_mul_zpow_inv W.val t k f]
      exact congrArg _ (funext fun i ↦ (hf i).symm)⟩

/-- Given `W : (Matrix ι ι R)ˣ`, `t : Kˣ`, `k : ι → ℤ`, and families `M g`, `φ g` preserving
`H = W * diag (t ^ k i)` via `M g * H.map (φ g) = H`, the inverse of left multiplication by `H` is
a `K`-linear automorphism `N` of `ι → K` intertwining `y ↦ M g *ᵥ (φ g ∘ y)` with `y ↦ φ g ∘ y`
and mapping `R^ι` onto `∏ i, t ^ (-k i) · R`. -/
theorem exists_linearEquiv_mulVec_comp_of_mul_diagonal_zpow {α : Type*}
    (W : (Matrix ι ι R)ˣ) (t : Kˣ) (k : ι → ℤ)
    {M : α → Matrix ι ι K} {φ : α → K →+* K}
    (hinv : ∀ g : α,
      M g * (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)).map (φ g) =
        W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) :
    ∃ N : (ι → K) ≃ₗ[K] (ι → K),
      (∀ b : ι → K, N.symm b =
        (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) *ᵥ b) ∧
      (∀ (g : α) (y : ι → K), N (M g *ᵥ (φ g ∘ y)) = φ g ∘ N y) ∧
      (∀ b : ι → K, (∃ x : ι → R, N (algebraMap R K ∘ x) = b) ↔
        ∀ i : ι, ∃ r : R, b i = algebraMap R K r * ((t ^ (-k i) : Kˣ) : K)) := by
  let H : Matrix ι ι K := W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)
  let Hinv : Matrix ι ι K :=
    (Matrix.diagonal fun i ↦ ((t ^ (-k i) : Kˣ) : K)) * (↑W⁻¹ : Matrix ι ι R).map (algebraMap R K)
  have hHL : Hinv * H = 1 := by
    simp only [Hinv, H]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((↑W⁻¹ : Matrix ι ι R).map _),
      ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, W.inv_mul, map_one,
      Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    simp [← Units.val_mul]
  have hHR : H * Hinv = 1 := by
    simp only [Hinv, H]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    simp [← Units.val_mul, ← RingHom.mapMatrix_apply, ← map_mul]
  let N : (ι → K) ≃ₗ[K] (ι → K) := LinearEquiv.ofLinearMap Hinv.mulVecLin H.mulVecLin
    (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, hHL])
    (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, hHR])
  have hsymm (v : ι → K) : N.symm v = H *ᵥ v := rfl
  refine ⟨N, hsymm, fun g y ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := N.symm.surjective y
    have hmap : φ g ∘ (H *ᵥ b) = H.map (φ g) *ᵥ (φ g ∘ b) := funext ((φ g).map_mulVec H b)
    rw [N.apply_symm_apply, ← N.eq_symm_apply, hsymm, hsymm, hmap, Matrix.mulVec_mulVec, hinv g]
  · simpa only [← N.eq_symm_apply, hsymm] using
      exists_comp_eq_mul_diagonal_zpow_mulVec_iff W t k b

end DiagonalPowerBasis

section HodgeBasis

variable {p : ℕ} [Fact p.Prime] {ι Γ A T R K : Type*} [Fintype ι] [DecidableEq ι]
  [Monoid Γ] [CommSemiring A] [AddCommMonoid T] [Module A T]
  [CommRing R] [CommRing K] [Algebra R K] [FaithfulSMul R K]

/-- **Hodge basis from an invariant diagonal-power period matrix.** Given `W : (Matrix ι ι R)ˣ` and
`k : ι → ℤ` such that `W.map (algebraMap R K) * diag (t ^ k i)` is invariant under
`M ↦ (((ρ g).toMatrix e e).map α).map (algebraMap R K) * M.map (φK (j g))` for all `g : Γ`, there
is a `K`-linear automorphism `N : (ι → K) ≃ₗ[K] (ι → K)` such that `k` gives the Hodge–Tate jump
multiset of `ρ` at `γ = θ ∘ α`, `N` intertwines the twisted coordinate action with `φK (j g)`, and
`N` maps `R^ι` onto `∏ i, t ^ (-k i) · R`. -/
theorem exists_hodgeBasis_of_mul_diagonal_zpow
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : Set.range j ∈ 𝓝 1)
    {ρ : Representation A Γ T} {γ : A →+* ℂ_[p]} (e : Module.Basis ι A T)
    (hγ : ∀ a : A, ∀ᶠ g in comap j (𝓝 1), j g • γ a = γ a)
    {θ : R →+* ℂ_[p]} {α : A →+* R} (hγα : θ.comp α = γ)
    {φR : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → R →+* R}
    {φK : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → K →+* K}
    {t : Kˣ} {c : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → Rˣ}
    (hφ : ∀ g x, φK g (algebraMap R K x) = algebraMap R K (φR g x))
    (hθ : ∀ g x, θ (φR g x) = g • θ x) (ht : ∀ g, φK g t = algebraMap R K (c g) * t)
    (hc : ∀ g, θ (c g) = twist 1 g.toRingEquiv)
    (W : (Matrix ι ι R)ˣ) (k : ι → ℤ)
    (hinv : ∀ g : Γ,
      (((ρ g).toMatrix e e).map α).map (algebraMap R K) *
        (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)).map (φK (j g)) =
      W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) :
    ∃ N : (ι → K) ≃ₗ[K] (ι → K),
      HasHodgeTateJumps j ρ γ (Finset.univ.val.map k) ∧
      (∀ (g : Γ) (y : ι → K),
        N ((((ρ g).toMatrix e e).map α).map (algebraMap R K) *ᵥ (φK (j g) ∘ y)) =
          φK (j g) ∘ N y) ∧
      (∀ b : ι → K, (∃ x : ι → R, N (algebraMap R K ∘ x) = b) ↔
        ∀ i : ι, ∃ r : R, b i = algebraMap R K r * ((t ^ (-k i) : Kˣ) : K)) := by
  obtain ⟨N, -, hact, hfil⟩ := exists_linearEquiv_mulVec_comp_of_mul_diagonal_zpow W t k hinv
  have hframe : IsHodgeTateFrame j ρ γ e (W.val.map θ) k :=
    isHodgeTateFrame_of_mul_diagonal_zpow hγα hφ hθ ht hc
      (W.isUnit.map θ.mapMatrix) (Filter.Eventually.of_forall hinv)
  exact ⟨N, hasHodgeTateJumps_of_cols hj hγ hframe, hact, hfil⟩

end HodgeBasis

end PadicComplex
