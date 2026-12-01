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
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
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
* `PadicComplex.IsHodgeTateFrame`, `PadicComplex.exists_basis_hodgeTateMaps_of_cols`, and
  `PadicComplex.hasHodgeTateJumps_of_cols`: an invertible column Hodge–Tate frame `P` of weights
  `k` in a finite `R`-basis `e` of `T` (satisfying
  `γ(ρ g) *ᵥ (j g • P.col i) = χ(j g) ^ (-k i) • P.col i` near `1`) yields, whenever every scalar
  `γ r` is eventually fixed near `1`, a `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with
  `b i ∈ hodgeTateMaps j ρ γ (k i)` and `b i (e l) = P⁻¹ i l`; when `Set.range j ∈ 𝓝 1`, the jump
  multiset is `Finset.univ.val.map k`.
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
    {Q : Matrix ι ι ℂ_[p]} (hQ : IsUnit Q) {k : ι → ℤ}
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
    {Q : Matrix ι ι ℂ_[p]} (hQ : IsUnit Q) {k : ι → ℤ}
    (h_rows : ∀ᶠ g in comap j (𝓝 1), ∀ i l : ι,
      (Q * ((ρ g).toMatrix e e).map γ) i l = twist (-k i) (j g).toRingEquiv * j g • Q i l) :
    HasHodgeTateJumps j ρ γ (Finset.univ.val.map k) := by
  obtain ⟨b, hb, -⟩ := exists_basis_hodgeTateMaps_of_rows e hγ hQ h_rows
  exact hasHodgeTateJumps_of_basis hj b hb

/-- An invertible matrix `P` over `ℂ_[p]` is a column Hodge–Tate frame of weights `k` for `ρ` in
a finite `R`-basis `e` of `T` if `((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) =
twist (-k i) (j g).toRingEquiv • P.col i` holds eventually near `1` for every `i`. -/
def IsHodgeTateFrame (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (ρ : Representation R Γ T) (γ : R →+* ℂ_[p])
    (e : Basis ι R T) (P : Matrix ι ι ℂ_[p]) (k : ι → ℤ) : Prop :=
  IsUnit P ∧ ∀ᶠ g in comap j (𝓝 1), ∀ i : ι,
    ((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) = twist (-k i) (j g).toRingEquiv • P.col i

/-- Characterization of `IsHodgeTateFrame` in terms of invertibility of `P` and the eventual
column equation near `1`. -/
theorem isHodgeTateFrame_iff (e : Basis ι R T) (P : Matrix ι ι ℂ_[p]) (k : ι → ℤ) :
    IsHodgeTateFrame j ρ γ e P k ↔
      IsUnit P ∧ ∀ᶠ g in comap j (𝓝 1), ∀ i : ι,
        ((ρ g).toMatrix e e).map γ *ᵥ (j g • P.col i) =
          twist (-k i) (j g).toRingEquiv • P.col i :=
  (Iff.rfl)

/-- If `e` is a finite `R`-basis of `T`, every scalar `γ r` is eventually fixed by `j g` near `1`,
and `P` is a column Hodge–Tate frame of weights `k` for `ρ` in `e` (`IsHodgeTateFrame`),
then the rows of `P⁻¹` define a `ℂ_[p]`-basis `b` of `T →ₛₗ[γ] ℂ_[p]` with
`b i ∈ hodgeTateMaps j ρ γ (k i)` and `b i (e l) = P⁻¹ i l`. -/
theorem exists_basis_hodgeTateMaps_of_cols {e : Basis ι R T}
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    ∃ b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p]),
      (∀ i : ι, b i ∈ hodgeTateMaps j ρ γ (k i)) ∧ ∀ i l : ι, b i (e l) = P⁻¹ i l := by
  obtain ⟨hP, h_cols⟩ := hP
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPQ : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  have hQ : IsUnit P⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hP
  refine exists_basis_hodgeTateMaps_of_rows e hγ hQ ?_
  filter_upwards [h_cols] with g hg i l
  let φ := MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ℂ_[p] (j g)
  let A : Matrix ι ι ℂ_[p] := ((ρ g).toMatrix e e).map γ
  let D : Matrix ι ι ℂ_[p] := Matrix.diagonal fun r ↦ twist (-k r) (j g).toRingEquiv
  have hAP : A * P.map φ = P * D := by
    ext m r
    have hcol : (P.map φ).col r = j g • P.col r := by
      ext k
      simp [φ]
    have hmulVec : (A * P.map φ) m r = (A *ᵥ (j g • P.col r)) m := by
      rw [← hcol, ← Matrix.col_mul_eq_mulVec_col]
      rfl
    rw [hmulVec, hg r, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
      Matrix.mul_diagonal, mul_comm (P m r)]
  have hPQj : P.map φ * P⁻¹.map φ = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have hQA : P⁻¹ * A = D * P⁻¹.map φ := by
    calc P⁻¹ * A
        = P⁻¹ * A * (P.map φ * P⁻¹.map φ) := by rw [hPQj, Matrix.mul_one]
      _ = (P⁻¹ * (A * P.map φ)) * P⁻¹.map φ := by simp only [Matrix.mul_assoc]
      _ = D * P⁻¹.map φ := by rw [hAP, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
  simpa only [A, D, φ, Matrix.diagonal_mul, Matrix.map_apply,
    MulSemiringAction.toRingHom_apply] using congrFun (congrFun hQA i) l

/-- Under `Set.range j ∈ 𝓝 1`, if `e` is a finite `R`-basis of `T`, every scalar `γ r` is
eventually fixed by `j g` near `1`, and `P` is a column Hodge–Tate frame of weights `k` for `ρ`
in `e` (`IsHodgeTateFrame`), then `HasHodgeTateJumps j ρ γ (Finset.univ.val.map k)`. -/
theorem hasHodgeTateJumps_of_cols (hj : Set.range j ∈ 𝓝 1) {e : Basis ι R T}
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    HasHodgeTateJumps j ρ γ (Finset.univ.val.map k) := by
  obtain ⟨b, hb, -⟩ := exists_basis_hodgeTateMaps_of_cols hγ hP
  exact hasHodgeTateJumps_of_basis hj b hb

end Frame

section Pairing

variable {p : ℕ} [Fact p.Prime] {Γ R T T' ι : Type*} [Monoid Γ] [CommSemiring R]
  [AddCommMonoid T] [Module R T] [AddCommMonoid T'] [Module R T'] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {σ : Representation R Γ T'} {γ : R →+* ℂ_[p]}

/-- The matrix of a perfect pairing `b : T' ≃ₗ[R] (T →ₗ[R] R)` in the dual basis
`e.dualBasis.map b.symm` and `e` is the identity matrix. -/
theorem toMatrix₂_dualBasis_map_symm (e : Basis ι R T) (b : T' ≃ₗ[R] (T →ₗ[R] R)) :
    LinearMap.toMatrix₂ (e.dualBasis.map b.symm) e b.toLinearMap = 1 := by
  ext m r
  simp [LinearMap.toMatrix₂_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]

/-- If `f : T' →ₗ[R] T'` and `g : T →ₗ[R] T` satisfy `b (f x) (g y) = r • b x y` for a perfect
pairing `b : T' ≃ₗ[R] (T →ₗ[R] R)`, then their matrices in `e.dualBasis.map b.symm` and `e`
satisfy `(f.toMatrix w w)ᵀ * g.toMatrix e e = r • 1`. -/
theorem transpose_toMatrix_mul_toMatrix_of_pairing (e : Basis ι R T) (b : T' ≃ₗ[R] (T →ₗ[R] R))
    {f : T' →ₗ[R] T'} {g : T →ₗ[R] T} {r : R}
    (h : ∀ x y, b (f x) (g y) = r • b x y) :
    (f.toMatrix (e.dualBasis.map b.symm) (e.dualBasis.map b.symm))ᵀ * g.toMatrix e e = r • 1 := by
  let w : Basis ι R T' := e.dualBasis.map b.symm
  have hB : LinearMap.toMatrix₂ w e b.toLinearMap = 1 := toMatrix₂_dualBasis_map_symm e b
  have hcomp := LinearMap.toMatrix₂_compl₁₂ w e w e b.toLinearMap f g
  rw [hB, Matrix.mul_one] at hcomp
  rw [← hcomp, ← hB]
  ext m l
  simp only [LinearMap.toMatrix₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
    Matrix.smul_apply, h]

/-- If `e` is a finite `R`-basis of `T`, `ρ` admits a column Hodge–Tate frame `P` of weights `k`
in `e`, every scalar `γ r` is eventually fixed by `j g` near `1`, and `b : T' ≃ₗ[R] (T →ₗ[R] R)`
is a perfect pairing satisfying pointwise `b (σ g x) (ρ g y) = a g • b x y` with
`γ (a g) = twist c (j g).toRingEquiv` near `1`, then `T' →ₛₗ[γ] ℂ_[p]` admits a `ℂ_[p]`-basis `d`
with `d i ∈ hodgeTateMaps j σ γ (-c - k i)` and `d i (b.symm (e.dualBasis l)) = P l i`. -/
theorem exists_basis_hodgeTateMaps_of_pairing {e : Basis ι R T}
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k)
    (b : T' ≃ₗ[R] (T →ₗ[R] R)) {a : Γ → R} {c : ℤ}
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_equiv : ∀ (x : T') (y : T), ∀ᶠ g in comap j (𝓝 1), b (σ g x) (ρ g y) = a g • b x y) :
    ∃ d : Basis ι ℂ_[p] (T' →ₛₗ[γ] ℂ_[p]),
      (∀ i : ι, d i ∈ hodgeTateMaps j σ γ (-c - k i)) ∧
        ∀ i l : ι, d i (b.symm (e.dualBasis l)) = P l i := by
  obtain ⟨hP, h_cols⟩ := hP
  let w : Basis ι R T' := e.dualBasis.map b.symm
  have heq_all : ∀ᶠ g in comap j (𝓝 1), ∀ m r : ι,
      b (σ g (w m)) (ρ g (e r)) = a g • b (w m) (e r) :=
    Filter.eventually_all.mpr fun m ↦ Filter.eventually_all.mpr fun r ↦ h_equiv (w m) (e r)
  have hrows : ∀ᶠ g in comap j (𝓝 1), ∀ i l : ι,
      (Pᵀ * ((σ g).toMatrix w w).map γ) i l =
        twist (-(-c - k i)) (j g).toRingEquiv * j g • Pᵀ i l := by
    filter_upwards [h_cols, h_char, heq_all] with g hg hc heq i l
    have hfg : ∀ x y, b (σ g x) (ρ g y) = a g • b x y :=
      fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun
        (w.ext fun m ↦ e.ext fun r ↦ heq m r :
          b.toLinearMap.compl₁₂ (σ g) (ρ g) = a g • b.toLinearMap) x) y
    set M : Matrix ι ι R := ((σ g).toMatrix w w)ᵀ
    have hmul : M * (ρ g).toMatrix e e = a g • (1 : Matrix ι ι R) :=
      transpose_toMatrix_mul_toMatrix_of_pairing e b hfg
    have hpaired : twist (-k i) (j g).toRingEquiv * (M.map γ *ᵥ P.col i) l =
        twist c (j g).toRingEquiv * j g • P l i := by
      have h1 := congrFun (congrArg (M.map γ *ᵥ ·) (hg i)) l
      have hmap : (a g • (1 : Matrix ι ι R)).map γ = γ (a g) • (1 : Matrix ι ι ℂ_[p]) := by
        ext r s; simp [Matrix.one_apply, apply_ite γ]
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hmul, hmap, Matrix.smul_mulVec,
        Matrix.one_mulVec] at h1
      simpa only [Matrix.mulVec_smul, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, hc] using
        h1.symm
    have hentry : (Pᵀ * ((σ g).toMatrix w w).map γ) i l = (M.map γ *ᵥ P.col i) l := by
      have htr : (M.map γ * P)ᵀ = Pᵀ * ((σ g).toMatrix w w).map γ := by
        rw [Matrix.transpose_mul, ← Matrix.transpose_map, Matrix.transpose_transpose]
      rw [← Matrix.col_mul_eq_mulVec_col, ← htr]
      rfl
    have htw1 : twist (k i) (j g).toRingEquiv * twist (-k i) (j g).toRingEquiv = 1 := by
      rw [← twist_add, add_neg_cancel, twist_zero]
    have htw2 : twist (k i) (j g).toRingEquiv * twist c (j g).toRingEquiv =
        twist (-(-c - k i)) (j g).toRingEquiv := by
      rw [← twist_add]; congr 1; ring
    rw [hentry, Matrix.transpose_apply]
    linear_combination twist (k i) (j g).toRingEquiv * hpaired -
      (M.map γ *ᵥ P.col i) l * htw1 + j g • P l i * htw2
  obtain ⟨d, hd, hval⟩ := exists_basis_hodgeTateMaps_of_rows w hγ
    (P.isUnit_transpose.mpr hP) hrows
  exact ⟨d, hd, fun i l ↦ by simpa [w] using hval i l⟩

/-- Twisted duality for Hodge–Tate jump multisets: under `Set.range j ∈ 𝓝 1` and the hypotheses
of `exists_basis_hodgeTateMaps_of_pairing`, `σ` has Hodge–Tate jump multiset
`Finset.univ.val.map fun i ↦ -c - k i`. -/
theorem hasHodgeTateJumps_of_pairing (hj : Set.range j ∈ 𝓝 1) {e : Basis ι R T}
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k)
    (b : T' ≃ₗ[R] (T →ₗ[R] R)) {a : Γ → R} {c : ℤ}
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_equiv : ∀ (x : T') (y : T), ∀ᶠ g in comap j (𝓝 1), b (σ g x) (ρ g y) = a g • b x y) :
    HasHodgeTateJumps j σ γ (Finset.univ.val.map fun i ↦ -c - k i) := by
  obtain ⟨d, hd, -⟩ := exists_basis_hodgeTateMaps_of_pairing hγ hP b h_char h_equiv
  exact hasHodgeTateJumps_of_basis hj d hd

/-- Twisted duality for individual Hodge–Tate jumps: under `Set.range j ∈ 𝓝 1` and the hypotheses
of `exists_basis_hodgeTateMaps_of_pairing`,
`hodgeTateJump j σ γ u = hodgeTateJump j ρ γ (-u - c)`. -/
theorem hodgeTateJump_eq_of_pairing (hj : Set.range j ∈ 𝓝 1) {e : Basis ι R T}
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k)
    (b : T' ≃ₗ[R] (T →ₗ[R] R)) {a : Γ → R} {c : ℤ}
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_equiv : ∀ (x : T') (y : T), ∀ᶠ g in comap j (𝓝 1), b (σ g x) (ρ g y) = a g • b x y)
    (u : ℤ) :
    hodgeTateJump j σ γ u = hodgeTateJump j ρ γ (-u - c) := by
  have hρ := hasHodgeTateJumps_of_cols hj hγ hP
  have hσ := hasHodgeTateJumps_of_pairing hj hγ hP b h_char h_equiv
  rw [hasHodgeTateJumps_iff] at hρ hσ
  rw [hσ u, hρ (-u - c), Multiset.count_map, Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun i _ ↦ by omega)

end Pairing

end PadicComplex
