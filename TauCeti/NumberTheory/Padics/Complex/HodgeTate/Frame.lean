/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Hodge–Tate row and column frames and twisted dual pairings

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump` and
`Module.Basis.semilinearMapEquivFun`, we construct bases of Hodge–Tate semilinear maps and compute
Hodge–Tate jump multisets from invertible row and column Hodge–Tate frames, and deduce the
twisted-duality law for Hodge–Tate jumps under a perfect pairing:

* `PadicComplex.exists_basis_hodgeTateMaps_of_rows`: an invertible matrix `Q` over `ℂ_[p]`
  satisfying the row Hodge–Tate equation `Q · γ(ρ g) = diag (χ(j g) ^ (-k i)) · j g • Q` near `1`
  in a finite `R`-basis `e` of `T` yields a `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with
  `b i ∈ hodgeTateMaps j ρ γ (k i)` and `b i (e l) = Q i l`, whenever every scalar `γ r` is
  eventually fixed near `1`.
* `PadicComplex.hasHodgeTateJumps_of_rows`: when `Set.range j ∈ 𝓝 1` and every scalar `γ r` is
  eventually fixed near `1`, such a row frame in a finite `R`-basis `e` computes the Hodge–Tate
  jump multiset as `Finset.univ.val.map k`.
* `PadicComplex.exists_basis_hodgeTateMaps_of_cols` and `PadicComplex.hasHodgeTateJumps_of_cols`:
  for a finite `R`-basis `e` of `T` with eventually fixed scalars `γ r`, an invertible column
  Hodge–Tate frame `P` satisfying `γ(ρ g) *ᵥ (j g • P.col i) = χ(j g) ^ (-k i) • P.col i` near `1`
  yields a `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with `b i ∈ hodgeTateMaps j ρ γ (k i)` and
  `b i (e l) = P⁻¹ i l`; when `Set.range j ∈ 𝓝 1`, the jump multiset is `Finset.univ.val.map k`.
* `PadicComplex.exists_basis_hodgeTateMaps_of_pairing`,
  `PadicComplex.hasHodgeTateJumps_of_pairing`, and `PadicComplex.hodgeTateJump_eq_of_pairing`:
  when `ρ` admits a column Hodge–Tate frame `P` of weights `k` in a finite `R`-basis `e`, scalars
  `γ r` are eventually fixed near `1`, and `b : T' ≃ₗ[R] (T →ₗ[R] R)` is a perfect pairing
  satisfying pointwise `b (σ g x) (ρ g y) = a g • b x y` with `γ (a g) = χ(j g) ^ c` near `1`,
  `T' →ₛₗ[γ] ℂ_[p]` admits a `ℂ_[p]`-basis of Hodge–Tate maps of weights `-c - k i` taking
  `b.symm (e.dualBasis l)` to `P l i`; when `Set.range j ∈ 𝓝 1`, `σ` has jump multiset
  `Finset.univ.val.map (fun i ↦ -c - k i)` and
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
  rw [← e.sum_repr (ρ g (e l)), map_sum]
  simp_rw [← LinearMap.toMatrix_apply e e (ρ g), map_smulₛₗ, smul_eq_mul, hval, mul_comm (γ _)]
  simpa only [Matrix.mul_apply, Matrix.map_apply] using hg i l

/-- Under `Set.range j ∈ 𝓝 1`, if `e` is a finite `R`-basis of `T`, every scalar `γ r` is
eventually fixed by `j g` near `1`, and `Q` is an invertible matrix over `ℂ_[p]` satisfying the
row Hodge–Tate equation `(Q * ((ρ g).toMatrix e e).map γ) i l =
twist (-k i) (j g).toRingEquiv * j g • Q i l` near `1` (as in
`exists_basis_hodgeTateMaps_of_rows`), then `HasHodgeTateJumps j ρ γ (Finset.univ.val.map k)`. -/
theorem hasHodgeTateJumps_of_rows (hj : Set.range j ∈ 𝓝 1) (e : Basis ι R T)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (Q : Matrix ι ι ℂ_[p]) (hQ : IsUnit Q) (k : ι → ℤ)
    (h_rows : ∀ᶠ g in comap j (𝓝 1), ∀ i l : ι,
      (Q * ((ρ g).toMatrix e e).map γ) i l = twist (-k i) (j g).toRingEquiv * j g • Q i l) :
    HasHodgeTateJumps j ρ γ (Finset.univ.val.map k) := by
  obtain ⟨b, hb, -⟩ := exists_basis_hodgeTateMaps_of_rows e hγ Q hQ k h_rows
  exact hasHodgeTateJumps_of_basis hj b hb

/-- If `e` is a finite `R`-basis of `T`, every scalar `γ r` is eventually fixed by `j g` near `1`,
and `P` is an invertible matrix over `ℂ_[p]` satisfying
`((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) = twist (-k i) (j g).toRingEquiv • P.col i` near `1`,
then the rows of `P⁻¹` define a `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with
`b i ∈ hodgeTateMaps j ρ γ (k i)` and `b i (e l) = P⁻¹ i l`. -/
theorem exists_basis_hodgeTateMaps_of_cols (e : Basis ι R T)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (P : Matrix ι ι ℂ_[p]) (hP : IsUnit P) (k : ι → ℤ)
    (h_cols : ∀ᶠ g in comap j (𝓝 1), ∀ i : ι,
      ((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) =
        twist (-k i) (j g).toRingEquiv • P.col i) :
    ∃ b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p]),
      (∀ i : ι, b i ∈ hodgeTateMaps j ρ γ (k i)) ∧ ∀ i l : ι, b i (e l) = P⁻¹ i l := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hQP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  have hPQ : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  have hQ : IsUnit P⁻¹ := ⟨⟨P⁻¹, P, hQP, hPQ⟩, rfl⟩
  refine exists_basis_hodgeTateMaps_of_rows e hγ P⁻¹ hQ k ?_
  filter_upwards [h_cols] with g hg i l
  let φ := MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ℂ_[p] (j g)
  let A : Matrix ι ι ℂ_[p] := ((ρ g).toMatrix e e).map γ
  let D : Matrix ι ι ℂ_[p] := Matrix.diagonal fun r ↦ twist (-k r) (j g).toRingEquiv
  have hAP : A * P.map φ = P * D := by
    ext m r
    rw [Matrix.mul_diagonal, mul_comm (P m r)]
    simpa only [A, φ, Matrix.mul_apply, Matrix.map_apply, MulSemiringAction.toRingHom_apply,
      Matrix.mulVec, dotProduct, Pi.smul_apply, Matrix.col_apply, smul_eq_mul] using
      congrFun (hg r) m
  have hPQj : P.map φ * P⁻¹.map φ = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have hQA : P⁻¹ * A = D * P⁻¹.map φ := by
    calc P⁻¹ * A
        = P⁻¹ * A * (P.map φ * P⁻¹.map φ) := by rw [hPQj, Matrix.mul_one]
      _ = (P⁻¹ * (A * P.map φ)) * P⁻¹.map φ := by simp only [Matrix.mul_assoc]
      _ = (P⁻¹ * (P * D)) * P⁻¹.map φ := by rw [hAP]
      _ = D * P⁻¹.map φ := by rw [← Matrix.mul_assoc P⁻¹, hQP, Matrix.one_mul]
  simpa only [A, D, φ, Matrix.diagonal_mul, Matrix.map_apply,
    MulSemiringAction.toRingHom_apply] using congrFun (congrFun hQA i) l

/-- Under `Set.range j ∈ 𝓝 1`, if `e` is a finite `R`-basis of `T`, every scalar `γ r` is
eventually fixed by `j g` near `1`, and `P` is an invertible matrix over `ℂ_[p]` satisfying
`((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) = twist (-k i) (j g).toRingEquiv • P.col i` near `1`,
then `HasHodgeTateJumps j ρ γ (Finset.univ.val.map k)`. -/
theorem hasHodgeTateJumps_of_cols (hj : Set.range j ∈ 𝓝 1) (e : Basis ι R T)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (P : Matrix ι ι ℂ_[p]) (hP : IsUnit P) (k : ι → ℤ)
    (h_cols : ∀ᶠ g in comap j (𝓝 1), ∀ i : ι,
      ((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) =
        twist (-k i) (j g).toRingEquiv • P.col i) :
    HasHodgeTateJumps j ρ γ (Finset.univ.val.map k) := by
  obtain ⟨b, hb, -⟩ := exists_basis_hodgeTateMaps_of_cols e hγ P hP k h_cols
  exact hasHodgeTateJumps_of_basis hj b hb

end Frame

section Pairing

variable {p : ℕ} [Fact p.Prime] {Γ R T T' ι : Type*} [Monoid Γ] [CommSemiring R]
  [AddCommMonoid T] [Module R T] [AddCommMonoid T'] [Module R T'] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {σ : Representation R Γ T'} {γ : R →+* ℂ_[p]}

private theorem transpose_toMatrix_dualBasis_mul (e : Basis ι R T)
    (b : T' ≃ₗ[R] (T →ₗ[R] R)) (f : T' →ₗ[R] T') (h : T →ₗ[R] T) (a : R)
    (heq : ∀ m r : ι, b (f (b.symm (e.dualBasis m))) (h (e r)) =
      a • b (b.symm (e.dualBasis m)) (e r)) :
    (f.toMatrix (e.dualBasis.map b.symm) (e.dualBasis.map b.symm))ᵀ * h.toMatrix e e =
      a • (1 : Matrix ι ι R) := by
  set w : Basis ι R T' := e.dualBasis.map b.symm
  ext m r
  have htr (n : ι) : (f.toMatrix w w)ᵀ m n = b (f (w m)) (e n) := by
    rw [Matrix.transpose_apply]
    simp [LinearMap.toMatrix_apply, w]
  have hsum : ∑ n, b (f (w m)) (e n) * h.toMatrix e e n r = b (f (w m)) (h (e r)) := by
    rw [← e.sum_repr (h (e r)), map_sum]
    simp [← LinearMap.toMatrix_apply e e h, mul_comm]
  rw [Matrix.mul_apply]
  simp_rw [htr]
  rw [hsum]
  simpa [w, Matrix.one_apply, Finsupp.single_apply, eq_comm] using heq m r

/-- If `e` is a finite `R`-basis of `T`, `ρ` admits a column Hodge–Tate frame `P` of weights `k`
in `e`, every scalar `γ r` is eventually fixed by `j g` near `1`, and `b : T' ≃ₗ[R] (T →ₗ[R] R)`
is a perfect pairing satisfying pointwise `b (σ g x) (ρ g y) = a g • b x y` with
`γ (a g) = twist c (j g).toRingEquiv` near `1`, then `T' →ₛₗ[γ] ℂ_[p]` admits a `ℂ_[p]`-basis `d`
with `d i ∈ hodgeTateMaps j σ γ (-c - k i)` and `d i (b.symm (e.dualBasis l)) = P l i`. -/
theorem exists_basis_hodgeTateMaps_of_pairing (e : Basis ι R T)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (P : Matrix ι ι ℂ_[p]) (hP : IsUnit P) (k : ι → ℤ)
    (h_cols : ∀ᶠ g in comap j (𝓝 1), ∀ i : ι,
      ((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) =
        twist (-k i) (j g).toRingEquiv • P.col i)
    (b : T' ≃ₗ[R] (T →ₗ[R] R)) (a : Γ → R) (c : ℤ)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_equiv : ∀ (x : T') (y : T), ∀ᶠ g in comap j (𝓝 1), b (σ g x) (ρ g y) = a g • b x y) :
    ∃ d : Basis ι ℂ_[p] (T' →ₛₗ[γ] ℂ_[p]),
      (∀ i : ι, d i ∈ hodgeTateMaps j σ γ (-c - k i)) ∧
        ∀ i l : ι, d i (b.symm (e.dualBasis l)) = P l i := by
  let w : Basis ι R T' := e.dualBasis.map b.symm
  have heq_all : ∀ᶠ g in comap j (𝓝 1), ∀ m r : ι,
      b (σ g (b.symm (e.dualBasis m))) (ρ g (e r)) =
        a g • b (b.symm (e.dualBasis m)) (e r) :=
    Filter.eventually_all.mpr fun m ↦
      Filter.eventually_all.mpr fun r ↦ h_equiv (b.symm (e.dualBasis m)) (e r)
  have hrows : ∀ᶠ g in comap j (𝓝 1), ∀ i l : ι,
      (Pᵀ * ((σ g).toMatrix w w).map γ) i l =
        twist (-(-c - k i)) (j g).toRingEquiv * j g • Pᵀ i l := by
    filter_upwards [h_cols, h_char, heq_all] with g hg hc heq i l
    set M : Matrix ι ι R := ((σ g).toMatrix w w)ᵀ
    have hmul : M * (ρ g).toMatrix e e = a g • (1 : Matrix ι ι R) :=
      transpose_toMatrix_dualBasis_mul e b (σ g) (ρ g) (a g) heq
    have hpaired : twist (-k i) (j g).toRingEquiv * (M.map γ *ᵥ P.col i) l =
        twist c (j g).toRingEquiv * j g • P l i := by
      have h1 := congrFun (congrArg (M.map γ *ᵥ ·) (hg i)) l
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hmul] at h1
      have h2 : ((a g • (1 : Matrix ι ι R)).map γ *ᵥ (j g • P.col i)) l =
          twist c (j g).toRingEquiv * j g • P l i := by
        simp [Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite γ, hc]
      simpa only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, h2] using h1.symm
    have hentry : (Pᵀ * ((σ g).toMatrix w w).map γ) i l = (M.map γ *ᵥ P.col i) l := by
      rw [← Matrix.transpose_transpose ((σ g).toMatrix w w), Matrix.transpose_map]
      simp [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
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
  obtain ⟨d, hd, hval⟩ :=
    exists_basis_hodgeTateMaps_of_rows w hγ Pᵀ (P.isUnit_transpose.mpr hP) (fun i ↦ -c - k i) hrows
  exact ⟨d, hd, fun i l ↦ by simpa [w] using hval i l⟩

/-- Twisted duality for Hodge–Tate jump multisets: under `Set.range j ∈ 𝓝 1` and the hypotheses
of `exists_basis_hodgeTateMaps_of_pairing`, `σ` has Hodge–Tate jump multiset
`Finset.univ.val.map fun i ↦ -c - k i`. -/
theorem hasHodgeTateJumps_of_pairing (hj : Set.range j ∈ 𝓝 1) (e : Basis ι R T)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (P : Matrix ι ι ℂ_[p]) (hP : IsUnit P) (k : ι → ℤ)
    (h_cols : ∀ᶠ g in comap j (𝓝 1), ∀ i : ι,
      ((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) =
        twist (-k i) (j g).toRingEquiv • P.col i)
    (b : T' ≃ₗ[R] (T →ₗ[R] R)) (a : Γ → R) (c : ℤ)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_equiv : ∀ (x : T') (y : T), ∀ᶠ g in comap j (𝓝 1), b (σ g x) (ρ g y) = a g • b x y) :
    HasHodgeTateJumps j σ γ (Finset.univ.val.map fun i ↦ -c - k i) := by
  obtain ⟨d, hd, -⟩ :=
    exists_basis_hodgeTateMaps_of_pairing e hγ P hP k h_cols b a c h_char h_equiv
  exact hasHodgeTateJumps_of_basis hj d hd

/-- Twisted duality for individual Hodge–Tate jumps: under `Set.range j ∈ 𝓝 1` and the hypotheses
of `exists_basis_hodgeTateMaps_of_pairing`,
`hodgeTateJump j σ γ u = hodgeTateJump j ρ γ (-u - c)`. -/
theorem hodgeTateJump_eq_of_pairing (hj : Set.range j ∈ 𝓝 1) (e : Basis ι R T)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (P : Matrix ι ι ℂ_[p]) (hP : IsUnit P) (k : ι → ℤ)
    (h_cols : ∀ᶠ g in comap j (𝓝 1), ∀ i : ι,
      ((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) =
        twist (-k i) (j g).toRingEquiv • P.col i)
    (b : T' ≃ₗ[R] (T →ₗ[R] R)) (a : Γ → R) (c : ℤ)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_equiv : ∀ (x : T') (y : T), ∀ᶠ g in comap j (𝓝 1), b (σ g x) (ρ g y) = a g • b x y)
    (u : ℤ) :
    hodgeTateJump j σ γ u = hodgeTateJump j ρ γ (-u - c) := by
  have hρ := hasHodgeTateJumps_of_cols hj e hγ P hP k h_cols
  have hσ := hasHodgeTateJumps_of_pairing hj e hγ P hP k h_cols b a c h_char h_equiv
  rw [hasHodgeTateJumps_iff] at hρ hσ
  rw [hσ u, hρ (-u - c), Multiset.count_map, Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun i _ ↦ by omega)

end Pairing

end PadicComplex
