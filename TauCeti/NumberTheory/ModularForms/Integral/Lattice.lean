/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.Endomorphism
public import TauCeti.NumberTheory.ModularForms.Integral.Diamond
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform

/-!
# The Deligne–Serre lattice is a full lattice in `S_k(Γ₁(N))`

The cusp forms on `Γ₁(N)` all of whose diamond translates have integral `q`-expansions at `∞`
form the `ℤ`-submodule `L = TauCeti.CuspForm.diamondIntegral ℤ N k` of `S_k(Γ₁(N))`. By
`TauCeti.NumberTheory.ModularForms.Integral.Diamond`, it spans `S_k(Γ₁(N))` over `ℂ` and is stable
under the diamond operators and under `Tₚ` at every prime `p` in weight `k ≥ 1`.

This file adds that `L` is a full lattice in the sense of Mathlib's
`Submodule.IsFullLattice`: a `ℤ`-basis of `L` is also linearly independent over `ℂ`, hence a
`ℂ`-basis of `S_k(Γ₁(N))` (`Module.Basis.extendOfIsFullLattice`), and the rank of `L` is the
dimension of `S_k(Γ₁(N))`.
The independence comes from the Sturm bound. The first `m` coefficients at `∞` embed
`S_k(Γ₁(N))` into `ℂᵐ` and `L` into `ℤᵐ`, and integer vectors independent over `ℤ` are independent
over `ℂ` (`linearIndependent_algebraMap_comp_iff`).

Consequently the diamond operators and the Hecke operators `Tₚ` have integer matrices in the
`ℂ`-basis extended from any `ℤ`-basis of `L`, and integer characteristic polynomials, and the
eigenvalues of `Tₚ` on `S_k(Γ₁(N))` are algebraic integers. This holds in every weight,
including weight one, where no lattice of modular symbols is available, and at every prime `p`,
including those dividing `N`, where `Tₚ` is the operator `Uₚ`.

## Main results

* `TauCeti.CuspForm.instIsFullLatticeDiamondIntegral`: `L` is a full lattice in `S_k(Γ₁(N))`.
* `TauCeti.CuspForm.finrank_diamondIntegral`: the rank of `L` is the dimension of `S_k(Γ₁(N))`.
* `TauCeti.CuspForm.exists_toMatrix_heckeTCuspNat_eq_map`,
  `TauCeti.CuspForm.exists_toMatrix_diamondOpCusp_eq_map`: integer matrices of `Tₚ` and of the
  diamond operators in every basis extended from a `ℤ`-basis of `L`.
* `TauCeti.CuspForm.charpoly_heckeTCuspNat_mem_lifts`,
  `TauCeti.CuspForm.charpoly_diamondOpCusp_mem_lifts`: their characteristic polynomials have
  integer coefficients.
* `TauCeti.CuspForm.isIntegral_of_hasEigenvalue_heckeTCuspNat`: every eigenvalue of `Tₚ` on
  `S_k(Γ₁(N))` is an algebraic integer.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, Proposition 2.7.
-/

public section

open Module Polynomial Matrix.SpecialLinearGroup CongruenceSubgroup ModularForm HeckeRing.GL2
  UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.CuspForm

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Cusp forms on `Γ₁(N)` with integer coefficients at `∞` that are linearly independent over `ℤ`
are linearly independent over `ℂ`: the first coefficients up to the Sturm bound embed them into
`ℤᵐ`, compatibly with an embedding of `S_k(Γ₁(N))` into `ℂᵐ`. -/
private theorem linearIndependent_of_mem_diamondIntegral {ι : Type*}
    {v : ι → CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hv : ∀ i, v i ∈ diamondIntegral (Int.castRingHom ℂ).range N k) (h : LinearIndependent ℤ v) :
    LinearIndependent ℂ v := by
  let T := sturmCoeffsₗ k ∘ₗ CuspForm.toModularFormₗ (Γ := (Gamma1 N).map (mapGL ℝ)) (k := k)
  have hT : Function.Injective T :=
    sturmCoeffsₗ_injective.comp CuspForm.toModularFormₗ_injective
  -- integer coordinates of the forms `v i`
  choose w hw using fun i (j : Fin (sturmLength ((Gamma1 N).map (mapGL ℝ)) k)) ↦
    qExpansion_coeff_mem_of_mem_diamondIntegral (hv i) j
  have hTw : (fun i ↦ algebraMap ℤ ℂ ∘ w i) = T ∘ v := by
    ext i j
    simpa [T, sturmCoeffsₗ_apply, strictWidthInfty_Gamma1, CuspForm.toModularFormₗ_eq_coe] using
      hw i j
  have hZ : LinearIndependent ℤ (fun i ↦ algebraMap ℤ ℂ ∘ w i) := by
    rw [hTw]
    exact h.map' (T.restrictScalars ℤ) (LinearMap.ker_eq_bot_of_injective hT)
  have hC : LinearIndependent ℂ (T ∘ v) := by
    rw [← hTw, linearIndependent_algebraMap_comp_iff]
    exact hZ.of_comp (LinearMap.compLeft (Algebra.linearMap ℤ ℂ) _)
  exact hC.of_comp T

/-- **The Deligne–Serre lattice is a full lattice.** The cusp forms on `Γ₁(N)` all of whose
diamond translates have integral `q`-expansions at `∞` form a full `ℤ`-lattice in `S_k(Γ₁(N))`:
a finitely generated `ℤ`-submodule, whose `ℤ`-linearly independent subsets are `ℂ`-linearly
independent, and which spans `S_k(Γ₁(N))` over `ℂ`. -/
instance instIsFullLatticeDiamondIntegral :
    (diamondIntegral (Int.castRingHom ℂ).range N k).IsFullLattice ℂ where
  fg := Module.Finite.iff_fg.mp inferInstance
  linearIndepOn _ hs hli := linearIndependent_of_mem_diamondIntegral (fun x ↦ hs x.property) hli
  span_eq_top := span_diamondIntegral_int_eq_top

/-- **The rank of the Deligne–Serre lattice** is the dimension of `S_k(Γ₁(N))`. -/
theorem finrank_diamondIntegral :
    finrank ℤ (diamondIntegral (Int.castRingHom ℂ).range N k) =
      finrank ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  Submodule.IsFullLattice.finrank_eq ℂ _

section Operators

variable {p : ℕ}

/-- `Tₚ` restricts to an endomorphism of the Deligne–Serre lattice, in every weight: for `k ≥ 1`
by `TauCeti.CuspForm.heckeTCuspNat_mem_diamondIntegral`, and for `k ≤ 0` because every cusp form
is then zero. -/
private theorem exists_restrict_heckeTCuspNat (hp : p.Prime) :
    ∃ g : Module.End ℤ (diamondIntegral (Int.castRingHom ℂ).range N k),
      ∀ x : diamondIntegral (Int.castRingHom ℂ).range N k,
        heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) x = g x := by
  refine ⟨((heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩)).restrictScalars ℤ).restrict
    fun f hf ↦ ?_, fun _ ↦ rfl⟩
  rcases le_or_gt 1 k with hk | hk
  · exact heckeTCuspNat_mem_diamondIntegral hp hk hf
  · have h0 : heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) f = 0 := DFunLike.coe_injective <|
      (_root_.CuspForm.coe_eq_zero_of_weight_nonpos (by omega) _).trans FunLike.coe_zero.symm
    simp [h0]

omit [NeZero N] in
/-- A diamond operator restricts to an endomorphism of the Deligne–Serre lattice. -/
private theorem exists_restrict_diamondOpCusp (d : (ZMod N)ˣ) :
    ∃ g : Module.End ℤ (diamondIntegral (Int.castRingHom ℂ).range N k),
      ∀ x : diamondIntegral (Int.castRingHom ℂ).range N k, diamondOpCusp k d x = g x :=
  ⟨((diamondOpCusp k d).restrictScalars ℤ).restrict
    fun _ hf ↦ diamondOpCusp_mem_diamondIntegral d hf, fun _ ↦ rfl⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Integral Hecke matrices.** For a prime `p`, the matrix of `Tₚ` in the
basis of `S_k(Γ₁(N))` extended from any `ℤ`-basis of the Deligne–Serre lattice has integer
entries. -/
theorem exists_toMatrix_heckeTCuspNat_eq_map (hp : p.Prime)
    (b : Basis ι ℤ (diamondIntegral (Int.castRingHom ℂ).range N k)) :
    ∃ A : Matrix ι ι ℤ, LinearMap.toMatrix (b.extendOfIsFullLattice ℂ)
      (b.extendOfIsFullLattice ℂ) (heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩)) =
        A.map (algebraMap ℤ ℂ) := by
  obtain ⟨g, hg⟩ := exists_restrict_heckeTCuspNat (N := N) (k := k) hp
  exact ⟨_, LinearMap.toMatrix_extendOfIsFullLattice _ b g hg⟩

/-- **Integral diamond matrices.** The matrix of a diamond operator in the basis of
`S_k(Γ₁(N))` extended from any `ℤ`-basis of the Deligne–Serre lattice has integer entries. -/
theorem exists_toMatrix_diamondOpCusp_eq_map (d : (ZMod N)ˣ)
    (b : Basis ι ℤ (diamondIntegral (Int.castRingHom ℂ).range N k)) :
    ∃ A : Matrix ι ι ℤ, LinearMap.toMatrix (b.extendOfIsFullLattice ℂ)
      (b.extendOfIsFullLattice ℂ) (diamondOpCusp k d) = A.map (algebraMap ℤ ℂ) := by
  obtain ⟨g, hg⟩ := exists_restrict_diamondOpCusp (k := k) d
  exact ⟨_, LinearMap.toMatrix_extendOfIsFullLattice _ b g hg⟩

/-- For a prime `p`, the characteristic polynomial of `Tₚ` on `S_k(Γ₁(N))`
has integer coefficients. -/
theorem charpoly_heckeTCuspNat_mem_lifts (hp : p.Prime) :
    (heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩)).charpoly ∈ lifts (algebraMap ℤ ℂ) := by
  obtain ⟨g, hg⟩ := exists_restrict_heckeTCuspNat (N := N) (k := k) hp
  exact ⟨g.charpoly, (LinearMap.charpoly_eq_map_charpoly_of_isFullLattice _ g hg).symm⟩

/-- The characteristic polynomial of a diamond operator on `S_k(Γ₁(N))` has integer
coefficients. -/
theorem charpoly_diamondOpCusp_mem_lifts (d : (ZMod N)ˣ) :
    (diamondOpCusp k d).charpoly ∈ lifts (algebraMap ℤ ℂ) := by
  obtain ⟨g, hg⟩ := exists_restrict_diamondOpCusp (k := k) d
  exact ⟨g.charpoly, (LinearMap.charpoly_eq_map_charpoly_of_isFullLattice _ g hg).symm⟩

/-- **The eigenvalues of `Tₚ` are algebraic integers.** For a prime `p`, possibly dividing `N`, and
every weight, including weight one, every eigenvalue of `Tₚ` on `S_k(Γ₁(N))` is integral
over `ℤ`. -/
theorem isIntegral_of_hasEigenvalue_heckeTCuspNat (hp : p.Prime) {μ : ℂ}
    (hμ : (heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩)).HasEigenvalue μ) : IsIntegral ℤ μ := by
  obtain ⟨g, hg⟩ := exists_restrict_heckeTCuspNat (N := N) (k := k) hp
  exact Module.End.isIntegral_of_hasEigenvalue_of_isFullLattice g hg hμ

end Operators

/-! ### Checks -/

/-- The rational form `Δ / 11` at level `11` has first coefficient `1 / 11`, so it is not in the
lattice: clearing only the primes away from the level `11` is not enough. Multiplying it by `11`
gives first coefficient `1` and a form of the lattice, as `Δ` has integer coefficients. -/
example (h : 1 * 1 ∣ 11) {f : _root_.CuspForm ((Gamma1 11).map (mapGL ℝ)) 12}
    (hf : f = (11 : ℂ)⁻¹ • CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd h)
      discriminantNewform.toCuspForm) :
    (qExpansion 1 f).coeff 1 = 11⁻¹ ∧ f ∉ diamondIntegral (Int.castRingHom ℂ).range 11 12 ∧
      (qExpansion 1 ⇑((11 : ℂ) • f)).coeff 1 = 1 ∧
      (11 : ℂ) • f ∈ diamondIntegral (Int.castRingHom ℂ).range 11 12 := by
  have hq (c : ℂ) (g : _root_.CuspForm ((Gamma1 11).map (mapGL ℝ)) 12) :
      (qExpansion 1 ⇑(c • g)).coeff 1 = c * (qExpansion 1 g).coeff 1 := by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map 11),
      PowerSeries.coeff_smul, smul_eq_mul]
  -- `V₁ Δ` has the coefficients of `Δ`
  have hΔ (n : ℕ) : (qExpansion 1 (CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd h)
      discriminantNewform.toCuspForm)).coeff n =
        (qExpansion 1 ModularForm.discriminant).coeff n := by
    rw [CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map 1),
      ite_eq_left (one_dvd n), Nat.div_one, coe_discriminantNewform]
  have h₁ : (qExpansion 1 f).coeff 1 = 11⁻¹ := by
    rw [hf, hq, hΔ, ModularForm.discriminant_qExpansion_coeff_one, mul_one]
  have hV : (11 : ℂ) • f = CuspForm.levelRaise 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd h)
      discriminantNewform.toCuspForm := by
    rw [hf, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  refine ⟨h₁, fun hmem ↦ ?_, by rw [hq, h₁]; norm_num, mem_diamondIntegral_iff.mpr fun d n ↦ ?_⟩
  · -- an integer `m` with `m = 1 / 11` would have `11 m = 1`
    obtain ⟨m, hm⟩ := RingHom.mem_range.mp (qExpansion_coeff_mem_of_mem_diamondIntegral hmem 1)
    rw [h₁, eq_intCast] at hm
    have h11 : ((m * 11 : ℤ) : ℂ) = 1 := by
      push_cast
      rw [hm]
      norm_num
    have : m * 11 = 1 := by exact_mod_cast h11
    omega
  · -- the diamond operators of level `11` act on `V₁ Δ` through the trivial group `(ℤ/1)ˣ`
    rw [hV, CuspForm.diamondOpCusp_levelRaise h, Subsingleton.elim (ZMod.unitsMap _ d) 1,
      diamondOpCusp_one, LinearMap.id_apply, hΔ]
    obtain ⟨m, hm⟩ := ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n
    exact RingHom.mem_range.mpr ⟨m, by rw [eq_intCast, hm]⟩

/-- At level one `S₁ = 0`, so the lattice has rank `0`. -/
example : Module.finrank ℤ (diamondIntegral (Int.castRingHom ℂ).range 1 1) = 0 := by
  have := subsingleton_cuspForm_levelOne (k := 1) (Or.inl odd_one)
  rw [finrank_diamondIntegral, (cuspFormGamma1OneEquiv 1).finrank_eq]
  exact Module.finrank_zero_of_subsingleton

end TauCeti.CuspForm
