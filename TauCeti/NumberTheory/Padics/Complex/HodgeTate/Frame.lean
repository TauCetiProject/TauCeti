/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Hodge–Tate row and column frames and twisted dual pairings

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump` and
`Module.Basis.semilinearMapEquivFun`, we compute Hodge–Tate jump multisets from invertible row and
column Hodge–Tate frames, and deduce the twisted-duality law for Hodge–Tate jumps under a perfect
pairing:

* `PadicComplex.exists_basis_hodgeTateMaps_of_rows`: an invertible matrix `Q` over `ℂ_[p]`
  satisfying the row Hodge–Tate equation `Q · γ(ρ g) = diag (χ(j g) ^ (-k i)) · j g • Q` near `1`
  in an `R`-basis `e` of `T` yields a `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with
  `b i ∈ hodgeTateMaps j ρ γ (k i)` and `b i (e l) = Q i l`, whenever every scalar `γ r` is
  eventually fixed near `1`.
* `PadicComplex.hasHodgeTateJumps_of_rows`: when `Set.range j ∈ 𝓝 1`, such a row frame computes
  the Hodge–Tate jump multiset as `Finset.univ.val.map k`.
* `PadicComplex.hasHodgeTateJumps_of_cols`: when `Set.range j ∈ 𝓝 1`, an invertible column
  Hodge–Tate frame `P` satisfying `γ(ρ g) *ᵥ (j g • P.col i) = χ(j g) ^ (-k i) • P.col i` near `1`
  likewise computes the jump multiset as `Finset.univ.val.map k` (via `P⁻¹`).
* `PadicComplex.hasHodgeTateJumps_of_pairing` and `PadicComplex.hodgeTateJump_eq_of_pairing`:
  when `Set.range j ∈ 𝓝 1`, `ρ` admits a column Hodge–Tate frame `P` of weights `k` in a finite
  basis `e`, scalars `γ r` are eventually fixed near `1`, and `b : T' ≃ₗ[R] (T →ₗ[R] R)` is a
  perfect pairing satisfying `b (σ g x) (ρ g y) = a g • b x y` with `γ (a g) = χ(j g) ^ c` near
  `1`, the dual representation `σ` has jump multiset `Finset.univ.val.map (fun i ↦ -c - k i)` and
  `hodgeTateJump j σ γ u = hodgeTateJump j ρ γ (-u - c)`.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §2.
* Adapted and generalized from `grh/src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC):
  `New.Period.IsHodgeTateFrame`, `New.Period.hasJumps_of_rows`, `New.Period.jump_eq_of_pairing`.
-/

public section

open Topology Filter Module Matrix

namespace PadicComplex

section Frame

variable {p : ℕ} [Fact p.Prime] {Γ R T ι : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- If `e` is a finite `R`-basis of `T`, every scalar `γ r` is eventually fixed by `j g` near `1`,
and `Q` is an invertible matrix over `ℂ_[p]` satisfying
`(Q * ((ρ g).toMatrix e e).map γ) i l = twist (-k i) (j g).toRingEquiv * j g • Q i l` near `1`,
then the rows of `Q` define a `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with
`b i ∈ hodgeTateMaps j ρ γ (k i)` and `b i (e l) = Q i l`. -/
theorem exists_basis_hodgeTateMaps_of_rows (e : Basis ι R T)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (Q : Matrix ι ι ℂ_[p]) (hQ : IsUnit Q) (k : ι → ℤ)
    (h_rows : ∀ᶠ g in comap j (𝓝 1), ∀ i l : ι,
      (Q * ((ρ g).toMatrix e e).map γ) i l = twist (-k i) (j g).toRingEquiv * j g • Q i l) :
    ∃ b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p]),
      (∀ i : ι, b i ∈ hodgeTateMaps j ρ γ (k i)) ∧ ∀ i l : ι, b i (e l) = Q i l := by
  classical
  let b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) :=
    (basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_of_isUnit hQ)).map
      (e.semilinearMapEquivFun ℂ_[p] γ).symm
  have hval (i l : ι) : b i (e l) = Q i l := by
    simpa only [b, Basis.map_apply, coe_basisOfPiSpaceOfLinearIndependent, Matrix.row_apply] using
      e.semilinearMapEquivFun_symm_apply_basis ℂ_[p] γ (Q.row i) l
  refine ⟨b, fun i ↦ ?_, hval⟩
  refine mem_hodgeTateMaps_of_span e.span_eq hγ ?_
  rintro _ ⟨l, rfl⟩
  filter_upwards [h_rows] with g hg
  have hexp : ρ g (e l) = ∑ m : ι, (ρ g).toMatrix e e m l • e m := by
    simp only [LinearMap.toMatrix_apply, e.sum_repr]
  rw [hexp, map_sum]
  simp_rw [map_smulₛₗ, smul_eq_mul, hval, mul_comm (γ _)]
  simpa only [Matrix.mul_apply, Matrix.map_apply] using hg i l

/-- Under `Set.range j ∈ 𝓝 1`, an invertible row Hodge–Tate frame `Q` of weights `k` in a finite
`R`-basis `e` computes the Hodge–Tate jump multiset as `Finset.univ.val.map k`. -/
theorem hasHodgeTateJumps_of_rows (hj : Set.range j ∈ 𝓝 1) (e : Basis ι R T)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (Q : Matrix ι ι ℂ_[p]) (hQ : IsUnit Q) (k : ι → ℤ)
    (h_rows : ∀ᶠ g in comap j (𝓝 1), ∀ i l : ι,
      (Q * ((ρ g).toMatrix e e).map γ) i l = twist (-k i) (j g).toRingEquiv * j g • Q i l) :
    HasHodgeTateJumps j ρ γ (Finset.univ.val.map k) := by
  obtain ⟨b, hb, -⟩ := exists_basis_hodgeTateMaps_of_rows e hγ Q hQ k h_rows
  exact hasHodgeTateJumps_of_basis hj b hb

/-- Under `Set.range j ∈ 𝓝 1`, an invertible column Hodge–Tate frame `P` satisfying
`((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) = twist (-k i) (j g).toRingEquiv • P.col i` near `1`
computes the Hodge–Tate jump multiset as `Finset.univ.val.map k`. -/
theorem hasHodgeTateJumps_of_cols (hj : Set.range j ∈ 𝓝 1) (e : Basis ι R T)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (P : Matrix ι ι ℂ_[p]) (hP : IsUnit P) (k : ι → ℤ)
    (h_cols : ∀ᶠ g in comap j (𝓝 1), ∀ i : ι,
      ((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) =
        twist (-k i) (j g).toRingEquiv • P.col i) :
    HasHodgeTateJumps j ρ γ (Finset.univ.val.map k) := by
  let Q : Matrix ι ι ℂ_[p] := hP.unit⁻¹.val
  have hQP : Q * P = 1 := Units.inv_mul hP.unit
  have hPQ : P * Q = 1 := Units.mul_inv hP.unit
  refine hasHodgeTateJumps_of_rows hj e hγ Q hP.unit⁻¹.isUnit k ?_
  filter_upwards [h_cols] with g hg i l
  let A : Matrix ι ι ℂ_[p] := ((ρ g).toMatrix e e).map γ
  have hAP (m : ι) : (A * P.map (j g • ·)) m = fun r ↦ twist (-k r) (j g).toRingEquiv * P m r := by
    funext r
    simpa only [A, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
      Matrix.col_apply, smul_eq_mul] using congrFun (hg r) m
  have hQAP (r : ι) : (Q * A * P.map (j g • ·)) i r =
      twist (-k r) (j g).toRingEquiv * (if i = r then 1 else 0) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hAP, ← mul_assoc, mul_comm (Q i _) (twist (-k r) (j g).toRingEquiv), mul_assoc,
      ← Finset.mul_sum]
    have h1 : ∑ m, Q i m * P m r = if i = r then 1 else 0 := by
      simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hQP i) r
    rw [h1]
  have hPQj : P.map (j g • ·) * Q.map (j g • ·) = 1 := by
    let φ := MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ℂ_[p] (j g)
    have hφ : (fun x : ℂ_[p] ↦ j g • x) = φ :=
      funext fun x ↦ (MulSemiringAction.toRingHom_apply _ _ (j g) x).symm
    rw [hφ, ← Matrix.map_mul, hPQ, Matrix.map_one φ (map_zero φ) (map_one φ)]
  calc (Q * A) i l
      = (Q * A * (P.map (j g • ·) * Q.map (j g • ·))) i l := by rw [hPQj, Matrix.mul_one]
    _ = ((Q * A * P.map (j g • ·)) * Q.map (j g • ·)) i l := by rw [← Matrix.mul_assoc]
    _ = ∑ r, (twist (-k r) (j g).toRingEquiv * (if i = r then 1 else 0)) * j g • Q r l := by
        simp only [Matrix.mul_apply, hQAP, Matrix.map_apply]
    _ = twist (-k i) (j g).toRingEquiv * j g • Q i l := by
        simp [mul_ite]

end Frame

section Pairing

variable {p : ℕ} [Fact p.Prime] {Γ R T T' ι : Type*} [Monoid Γ] [CommSemiring R]
  [AddCommMonoid T] [Module R T] [AddCommMonoid T'] [Module R T'] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {σ : Representation R Γ T'} {γ : R →+* ℂ_[p]}

/-- Twisted duality for Hodge–Tate jump multisets: if `Set.range j ∈ 𝓝 1`, `ρ` has a column
Hodge–Tate frame `P` of weights `k` in a finite basis `e`, every scalar `γ r` is eventually fixed
near `1`, and `b : T' ≃ₗ[R] (T →ₗ[R] R)` is a perfect pairing satisfying
`b (σ g x) (ρ g y) = a g • b x y` with `γ (a g) = twist c (j g).toRingEquiv` near `1`, then `σ`
has Hodge–Tate jump multiset `Finset.univ.val.map fun i ↦ -c - k i`. -/
theorem hasHodgeTateJumps_of_pairing (hj : Set.range j ∈ 𝓝 1) (e : Basis ι R T)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (P : Matrix ι ι ℂ_[p]) (hP : IsUnit P) (k : ι → ℤ)
    (h_cols : ∀ᶠ g in comap j (𝓝 1), ∀ i : ι,
      ((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) =
        twist (-k i) (j g).toRingEquiv • P.col i)
    (b : T' ≃ₗ[R] (T →ₗ[R] R)) (a : Γ → R) (c : ℤ)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_equiv : ∀ᶠ g in comap j (𝓝 1), ∀ (x : T') (y : T), b (σ g x) (ρ g y) = a g • b x y) :
    HasHodgeTateJumps j σ γ (Finset.univ.val.map fun i ↦ -c - k i) := by
  let w : Basis ι R T' := e.dualBasis.map b.symm
  have hPT : IsUnit Pᵀ :=
    ⟨⟨Pᵀ, hP.unit⁻¹.valᵀ,
      by rw [← Matrix.transpose_mul, hP.val_inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, hP.mul_val_inv, Matrix.transpose_one]⟩, rfl⟩
  refine hasHodgeTateJumps_of_rows hj w hγ Pᵀ hPT (fun i ↦ -c - k i) ?_
  filter_upwards [h_cols, h_char, h_equiv] with g hg hc heq i l
  let M : Matrix ι ι R := fun m r ↦ b (σ g (w m)) (e r)
  have htr : (σ g).toMatrix w w = Mᵀ := by
    ext m r
    rw [Matrix.transpose_apply]
    simp [LinearMap.toMatrix_apply, M, w]
  have hmul : M * (ρ g).toMatrix e e = a g • (1 : Matrix ι ι R) := by
    ext m r
    have hsum : ∑ n, b (σ g (w m)) (e n) * (ρ g).toMatrix e e n r =
        b (σ g (w m)) (ρ g (e r)) := by
      have hexp : ρ g (e r) = ∑ n, (ρ g).toMatrix e e n r • e n := by
        simp only [LinearMap.toMatrix_apply, e.sum_repr]
      rw [hexp, map_sum]
      simp [mul_comm]
    rw [Matrix.mul_apply, hsum, heq]
    simp [w, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have hpaired : twist (-k i) (j g).toRingEquiv * (M.map γ *ᵥ P.col i) l =
      twist c (j g).toRingEquiv * j g • P l i := by
    have h1 := congrFun (congrArg (M.map γ *ᵥ ·) (hg i)) l
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hmul] at h1
    have h2 : ((a g • (1 : Matrix ι ι R)).map γ *ᵥ (j g • P.col i)) l =
        twist c (j g).toRingEquiv * j g • P l i := by
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite γ, hc]
    simpa only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, h2] using h1.symm
  have hentry : (Pᵀ * ((σ g).toMatrix w w).map γ) i l = (M.map γ *ᵥ P.col i) l := by
    rw [htr, Matrix.transpose_map]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  calc (Pᵀ * ((σ g).toMatrix w w).map γ) i l
      = twist (k i) (j g).toRingEquiv *
          (twist (-k i) (j g).toRingEquiv * (M.map γ *ᵥ P.col i) l) := by
        rw [hentry, ← mul_assoc, ← twist_add, add_neg_cancel, twist_zero, one_mul]
    _ = twist (k i) (j g).toRingEquiv * (twist c (j g).toRingEquiv * j g • P l i) := by
        rw [hpaired]
    _ = twist (-(-c - k i)) (j g).toRingEquiv * j g • Pᵀ i l := by
        rw [← mul_assoc, ← twist_add]
        have hidx : k i + c = -(-c - k i) := by ring
        rw [hidx, Matrix.transpose_apply]

/-- Twisted duality for individual Hodge–Tate jumps: under the hypotheses of
`hasHodgeTateJumps_of_pairing`, `hodgeTateJump j σ γ u = hodgeTateJump j ρ γ (-u - c)`. -/
theorem hodgeTateJump_eq_of_pairing (hj : Set.range j ∈ 𝓝 1) (e : Basis ι R T)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (P : Matrix ι ι ℂ_[p]) (hP : IsUnit P) (k : ι → ℤ)
    (h_cols : ∀ᶠ g in comap j (𝓝 1), ∀ i : ι,
      ((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) =
        twist (-k i) (j g).toRingEquiv • P.col i)
    (b : T' ≃ₗ[R] (T →ₗ[R] R)) (a : Γ → R) (c : ℤ)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_equiv : ∀ᶠ g in comap j (𝓝 1), ∀ (x : T') (y : T), b (σ g x) (ρ g y) = a g • b x y)
    (u : ℤ) :
    hodgeTateJump j σ γ u = hodgeTateJump j ρ γ (-u - c) := by
  have hρ := hasHodgeTateJumps_of_cols hj e hγ P hP k h_cols
  have hσ := hasHodgeTateJumps_of_pairing hj e hγ P hP k h_cols b a c h_char h_equiv
  rw [hasHodgeTateJumps_iff] at hρ hσ
  rw [hσ u, hρ (-u - c), Multiset.count_map, Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun i _ ↦ by omega)

end Pairing

end PadicComplex
