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
import TauCeti.LinearAlgebra.Matrix.Pairing
import TauCeti.NumberTheory.Padics.Complex.FixedPoints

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
  `b.symm (e.dualBasis l)` to `P l i` and satisfies
  `hodgeTateJump j σ γ u = hodgeTateJump j ρ γ (-u - c)`; when `Set.range j ∈ 𝓝 1`, `σ` has jump
  multiset `Finset.univ.val.map (fun i ↦ -c - k i)`.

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
@[simp]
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
  obtain ⟨hP, h_cols⟩ := (isHodgeTateFrame_iff e P k).mp hP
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
      rw [← hcol, ← Matrix.col_mul_eq_mulVec_col, Matrix.col_apply]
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
  obtain ⟨hP, h_cols⟩ := (isHodgeTateFrame_iff e P k).mp hP
  let w : Basis ι R T' := e.dualBasis.map b.symm
  have heq_all : ∀ᶠ g in comap j (𝓝 1), ∀ m r : ι,
      b (σ g (w m)) (ρ g (e r)) = a g • b (w m) (e r) :=
    Filter.eventually_all.mpr fun m ↦ Filter.eventually_all.mpr fun r ↦ h_equiv (w m) (e r)
  have hrows : ∀ᶠ g in comap j (𝓝 1), ∀ i l : ι,
      (Pᵀ * ((σ g).toMatrix w w).map γ) i l =
        twist (-(-c - k i)) (j g).toRingEquiv * j g • Pᵀ i l := by
    filter_upwards [h_cols, h_char, heq_all] with g hg hc heq i l
    set M : Matrix ι ι R := ((σ g).toMatrix w w)ᵀ
    have hmul : M * (ρ g).toMatrix e e = a g • (1 : Matrix ι ι R) :=
      e.transpose_toMatrix_mul_toMatrix_of_pairing b heq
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
      rw [← Matrix.col_mul_eq_mulVec_col, ← htr, Matrix.col_apply, Matrix.transpose_apply]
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

private noncomputable def twistSpace (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (m : ℤ) :
    Submodule (PadicAlgCl p) ℂ_[p] where
  carrier := {c | ∀ᶠ g in comap j (𝓝 1), j g • c = twist m (j g).toRingEquiv * c}
  zero_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    filter_upwards [ha, hb] with g ha hb
    simp [ha, hb, mul_add]
  smul_mem' a x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    filter_upwards [hx, (mem_range_coe_iff_eventually_smul_eq.1 ⟨a, rfl⟩).comap j] with g hx ha
    simp only [Algebra.smul_def, smul_mul', hx]
    rw [← coe_eq, ha, mul_left_comm]

private noncomputable def twistSpaceEquivNeg
    (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (m : ℤ) :
    twistSpace j m ≃ₗ[PadicAlgCl p] twistSpace j (-m) := by
  classical
  have hinv_mem : ∀ {n : ℤ} {c : ℂ_[p]}, c ∈ twistSpace j n → c⁻¹ ∈ twistSpace j (-n) := by
    intro n c hc
    simp only [twistSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq] at hc ⊢
    filter_upwards [hc] with g hg
    have h1 : j g • c⁻¹ = (j g • c)⁻¹ :=
      map_inv₀ (MulSemiringAction.toRingHom _ ℂ_[p] (j g)) c
    have htw : (twist n (j g).toRingEquiv)⁻¹ = twist (-n) (j g).toRingEquiv :=
      inv_eq_of_mul_eq_one_right (by rw [← twist_add, add_neg_cancel, twist_zero])
    rw [h1, hg, mul_inv, htw]
  by_cases hne : ∃ c₀ : ℂ_[p], c₀ ≠ 0 ∧ c₀ ∈ twistSpace j m
  · let c₀ : ℂ_[p] := hne.choose
    have hc₀ : c₀ ≠ 0 := hne.choose_spec.1
    have hmem : ∀ᶠ g in comap j (𝓝 1), j g • c₀ = twist m (j g).toRingEquiv * c₀ :=
      hne.choose_spec.2
    have hinv : ∀ᶠ g in comap j (𝓝 1), j g • c₀⁻¹ = twist (-m) (j g).toRingEquiv * c₀⁻¹ :=
      hinv_mem hne.choose_spec.2
    refine LinearEquiv.ofLinearMap
      { toFun := fun x ↦ ⟨x.val * (c₀⁻¹ * c₀⁻¹), by
          filter_upwards [x.property, hinv] with g hx hi
          simp only [smul_mul', hx, hi]
          have htw : twist m (j g).toRingEquiv * twist (-m) (j g).toRingEquiv = 1 := by
            rw [← twist_add, add_neg_cancel, twist_zero]
          linear_combination (x.val * twist (-m) (j g).toRingEquiv * (c₀⁻¹ * c₀⁻¹)) * htw⟩
        map_add' := fun x y ↦ Subtype.ext (add_mul x.val y.val _)
        map_smul' := fun a x ↦ Subtype.ext (by simp [Algebra.smul_def, mul_assoc]) }
      { toFun := fun y ↦ ⟨y.val * (c₀ * c₀), by
          filter_upwards [y.property, hmem] with g hy hm
          simp only [smul_mul', hy, hm]
          have htw : twist (-m) (j g).toRingEquiv * twist m (j g).toRingEquiv = 1 := by
            rw [← twist_add, neg_add_cancel, twist_zero]
          linear_combination (y.val * twist m (j g).toRingEquiv * (c₀ * c₀)) * htw⟩
        map_add' := fun x y ↦ Subtype.ext (add_mul x.val y.val _)
        map_smul' := fun a x ↦ Subtype.ext (by simp [Algebra.smul_def, mul_assoc]) }
      (by ext y; simp [mul_assoc, hc₀]) (by ext x; simp [mul_assoc, hc₀])
  · have hbot1 : twistSpace j m = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc; by_contra hne0; exact hne ⟨c, hne0, hc⟩
    have hbot2 : twistSpace j (-m) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc; by_contra hne0
      exact hne ⟨c⁻¹, inv_ne_zero hne0, by simpa only [neg_neg] using hinv_mem hc⟩
    exact (LinearEquiv.ofEq _ _ hbot1).trans (LinearEquiv.ofEq _ _ hbot2).symm

private theorem mem_hodgeTateMaps_iff_repr {e : Basis ι R T}
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p])} {k : ι → ℤ} {Q : Matrix ι ι ℂ_[p]} (hQ : IsUnit Q)
    (hb : ∀ i : ι, b i ∈ hodgeTateMaps j ρ γ (k i)) (hval : ∀ i l : ι, b i (e l) = Q i l)
    {v : ℤ} {f : T →ₛₗ[γ] ℂ_[p]} :
    f ∈ hodgeTateMaps j ρ γ v ↔ ∀ i : ι, b.repr f i ∈ twistSpace j (v - k i) := by
  have hb_all : ∀ᶠ g in comap j (𝓝 1), ∀ i l : ι,
      b i (ρ g (e l)) = twist (-k i) (j g).toRingEquiv * j g • Q i l :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun l ↦ by
      filter_upwards [(mem_hodgeTateMaps.mp (hb i)) (e l)] with g hg; simpa only [hval] using hg
  have hQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ)
  constructor
  · intro hf i
    have hf_all := Filter.eventually_all.mpr fun l ↦ (mem_hodgeTateMaps.mp hf) (e l)
    filter_upwards [hb_all, hf_all] with g hbg hfg
    let φ := MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ℂ_[p] (j g)
    let α : ι → ℂ_[p] := fun r ↦
      b.repr f r * twist (-k r) (j g).toRingEquiv - twist (-v) (j g).toRingEquiv * j g • b.repr f r
    have hα : α ᵥ* Q.map φ = 0 := by
      ext l
      have hfl := hfg l
      conv_lhs at hfl => rw [← b.sum_repr f]
      conv_rhs at hfl => rw [← b.sum_repr f]
      simp only [LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hbg, hval, Finset.smul_sum, smul_mul', Finset.mul_sum] at hfl
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply, α, φ,
        MulSemiringAction.toRingHom_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc]
      exact sub_eq_zero.mpr hfl
    have hQφ : Q.map φ * Q⁻¹.map φ = 1 := by
      rw [← Matrix.map_mul, hQinv, Matrix.map_one φ (map_zero φ) (map_one φ)]
    have heq : b.repr f i * twist (-k i) (j g).toRingEquiv =
        twist (-v) (j g).toRingEquiv * j g • b.repr f i :=
      sub_eq_zero.mp (by simpa only [Matrix.vecMul_vecMul, hQφ, Matrix.vecMul_one,
        Matrix.zero_vecMul, Pi.zero_apply] using congrFun (congrArg (· ᵥ* Q⁻¹.map φ) hα) i)
    have htw1 : twist v (j g).toRingEquiv * twist (-v) (j g).toRingEquiv = 1 := by
      rw [← twist_add, add_neg_cancel, twist_zero]
    have htw2 : twist v (j g).toRingEquiv * twist (-k i) (j g).toRingEquiv =
        twist (v - k i) (j g).toRingEquiv := by rw [← twist_add, ← sub_eq_add_neg]
    linear_combination -(j g • b.repr f i) * htw1 - twist v (j g).toRingEquiv * heq +
      b.repr f i * htw2
  · intro hc
    refine mem_hodgeTateMaps_of_span e.span_eq hγ fun x ⟨l, hl⟩ ↦ hl ▸ ?_
    filter_upwards [hb_all, Filter.eventually_all.mpr hc] with g hbg hcg
    conv_lhs => rw [← b.sum_repr f]
    conv_rhs => rw [← b.sum_repr f]
    simp only [LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hbg, hval, Finset.smul_sum, smul_mul', hcg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htw : twist (-v) (j g).toRingEquiv * twist (v - k i) (j g).toRingEquiv =
        twist (-k i) (j g).toRingEquiv := by rw [← twist_add]; congr 1; ring
    linear_combination -(b.repr f i * j g • Q i l) * htw

/-- Twisted duality for individual Hodge–Tate jumps: under the hypotheses of
`exists_basis_hodgeTateMaps_of_pairing`,
`hodgeTateJump j σ γ u = hodgeTateJump j ρ γ (-u - c)`. -/
theorem hodgeTateJump_eq_of_pairing {e : Basis ι R T}
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k)
    (b : T' ≃ₗ[R] (T →ₗ[R] R)) {a : Γ → R} {c : ℤ}
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_equiv : ∀ (x : T') (y : T), ∀ᶠ g in comap j (𝓝 1), b (σ g x) (ρ g y) = a g • b x y)
    (u : ℤ) :
    hodgeTateJump j σ γ u = hodgeTateJump j ρ γ (-u - c) := by
  have hPu : IsUnit P := ((isHodgeTateFrame_iff e P k).mp hP).1
  obtain ⟨bρ, hbρ, hvalρ⟩ := exists_basis_hodgeTateMaps_of_cols hγ hP
  obtain ⟨bσ, hbσ, hvalσ⟩ := exists_basis_hodgeTateMaps_of_pairing hγ hP b h_char h_equiv
  let w : Basis ι R T' := e.dualBasis.map b.symm
  let eρ : hodgeTateMaps j ρ γ (-u - c) ≃ₗ[PadicAlgCl p] ∀ i : ι, twistSpace j (-u - c - k i) :=
    { toFun := fun f i ↦ ⟨bρ.repr f.val i,
        (mem_hodgeTateMaps_iff_repr hγ (Matrix.isUnit_nonsing_inv_iff.mpr hPu) hbρ hvalρ).mp
          f.property i⟩
      invFun := fun g ↦ ⟨bρ.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ (g i).val),
        (mem_hodgeTateMaps_iff_repr hγ (Matrix.isUnit_nonsing_inv_iff.mpr hPu) hbρ hvalρ).mpr
          fun i ↦ by simp [(g i).property]⟩
      left_inv := fun f ↦ Subtype.ext (by simp)
      right_inv := fun g ↦ by ext i; simp
      map_add' := fun f g ↦ by ext i; simp
      map_smul' := fun a f ↦ by
        ext i
        simp only [Pi.smul_apply, RingHom.id_apply, SetLike.val_smul]
        rw [← algebraMap_smul ℂ_[p] a f.val, map_smul, Finsupp.coe_smul, Pi.smul_apply,
          algebraMap_smul] }
  let eσ : hodgeTateMaps j σ γ u ≃ₗ[PadicAlgCl p] ∀ i : ι, twistSpace j (u - (-c - k i)) :=
    { toFun := fun f i ↦ ⟨bσ.repr f.val i,
        (mem_hodgeTateMaps_iff_repr (e := w) hγ (P.isUnit_transpose.mpr hPu) hbσ
          (fun i l ↦ by simpa [w] using hvalσ i l)).mp f.property i⟩
      invFun := fun g ↦ ⟨bσ.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ (g i).val),
        (mem_hodgeTateMaps_iff_repr (e := w) hγ (P.isUnit_transpose.mpr hPu) hbσ
          (fun i l ↦ by simpa [w] using hvalσ i l)).mpr fun i ↦ by simp [(g i).property]⟩
      left_inv := fun f ↦ Subtype.ext (by simp)
      right_inv := fun g ↦ by ext i; simp
      map_add' := fun f g ↦ by ext i; simp
      map_smul' := fun a f ↦ by
        ext i
        simp only [Pi.smul_apply, RingHom.id_apply, SetLike.val_smul]
        rw [← algebraMap_smul ℂ_[p] a f.val, map_smul, Finsupp.coe_smul, Pi.smul_apply,
          algebraMap_smul] }
  let ecoord : (∀ i : ι, twistSpace j (u - (-c - k i))) ≃ₗ[PadicAlgCl p]
      ∀ i : ι, twistSpace j (-u - c - k i) :=
    LinearEquiv.piCongrRight fun i ↦ (twistSpaceEquivNeg j (u - (-c - k i))).trans
      (LinearEquiv.ofEq _ _ (by congr 1; ring))
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact (eσ.trans (ecoord.trans eρ.symm)).finrank_eq

end Pairing

end PadicComplex
