/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.Endomorphism
public import TauCeti.NumberTheory.ModularForms.Integral.Diamond
public import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.NumberTheory.ModularForms.FiniteDimensional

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
`S_k(Γ₁(N))` into `ℂᵐ`, and the cusp forms with coefficients in a subring `O` of `ℂ` into `Oᵐ`;
vectors with entries in `O` that are independent over `O` are independent over `ℂ`
(`linearIndependent_algebraMap_comp_iff`). For `O = ℤ` this applies to `L`.

Consequently the diamond operators and the Hecke operators `Tₚ` have integer matrices in the
`ℂ`-basis extended from any `ℤ`-basis of `L`, and integer characteristic polynomials, and the
eigenvalues of `Tₚ` on `S_k(Γ₁(N))` are algebraic integers. This holds in every weight,
including weight one, where no lattice of modular symbols is available, and at every prime `p`,
including those dividing `N`, where `Tₚ` is the operator `Uₚ`.

## Main results

* `TauCeti.CuspForm.linearIndependent_of_forall_qExpansion_coeff_mem`: cusp forms on `Γ₁(N)` with
  coefficients in a subring `O` of `ℂ` that are independent over `O` are independent over `ℂ`.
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

/-- Cusp forms on `Γ₁(N)` with coefficients at `∞` in a subring `O` of `ℂ` that are linearly
independent over `O` are linearly independent over `ℂ`. -/
theorem linearIndependent_of_forall_qExpansion_coeff_mem {O : Subring ℂ} {ι : Type*}
    {v : ι → CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hv : ∀ i n, (qExpansion 1 (v i)).coeff n ∈ O)
    (h : LinearIndependent O v) : LinearIndependent ℂ v := by
  let T := sturmCoeffsₗ k ∘ₗ CuspForm.toModularFormₗ (Γ := (Gamma1 N).map (mapGL ℝ)) (k := k)
  have hT : Function.Injective T :=
    sturmCoeffsₗ_injective.comp CuspForm.toModularFormₗ_injective
  -- coordinates in `O` of the forms `v i`
  let w : ι → Fin (sturmLength ((Gamma1 N).map (mapGL ℝ)) k) → O := fun i j ↦ ⟨_, hv i j⟩
  have hTw : (fun i ↦ algebraMap O ℂ ∘ w i) = T ∘ v := by
    ext i j
    simp [T, w, sturmCoeffsₗ_apply, strictWidthInfty_Gamma1, CuspForm.toModularFormₗ_eq_coe]
    rfl
  have hO : LinearIndependent O (fun i ↦ algebraMap O ℂ ∘ w i) := by
    rw [hTw]
    exact h.map' (T.restrictScalars O) (LinearMap.ker_eq_bot_of_injective hT)
  have hC : LinearIndependent ℂ (T ∘ v) := by
    rw [← hTw, linearIndependent_algebraMap_comp_iff]
    exact hO.of_comp (LinearMap.compLeft (Algebra.linearMap O ℂ) _)
  exact hC.of_comp T

/-- Cusp forms on `Γ₁(N)` with integer coefficients at `∞` that are linearly independent over `ℤ`
are linearly independent over `ℂ`. -/
private theorem linearIndependent_of_mem_diamondIntegral {ι : Type*}
    {v : ι → CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hv : ∀ i, v i ∈ diamondIntegral (Int.castRingHom ℂ).range N k) (h : LinearIndependent ℤ v) :
    LinearIndependent ℂ v := by
  refine linearIndependent_of_forall_qExpansion_coeff_mem
    (fun i n ↦ qExpansion_coeff_mem_of_mem_diamondIntegral (hv i) n) ?_
  -- an integral relation with coefficients in the image of `ℤ` is a relation over `ℤ`
  rw [linearIndependent_iff'] at h ⊢
  intro s g hg i hi
  choose m hm using fun j ↦ (g j).property
  have hmi := h s m (by simpa [Subring.smul_def, ← hm, Int.cast_smul_eq_zsmul] using hg) i hi
  exact Subtype.ext (by simp [← hm i, hmi])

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

/-! ### The lattice at level one -/

/-- The level-one discriminant belongs to the diamond lattice over every subring of `ℂ`, since its
Fourier coefficients are integers and every level-one diamond operator acts as the identity. -/
@[simp↓] theorem discriminantNewform_mem_diamondIntegral {R : Subring ℂ} :
    discriminantNewform.toCuspForm ∈ diamondIntegral R 1 12 := by
  refine mem_diamondIntegral_iff.mpr fun d n ↦ ?_
  rw [Subsingleton.elim d 1, diamondOpCusp_one, LinearMap.id_apply]
  simpa only [coe_discriminantNewform, Nat.cast_one] using
    TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_mem
      (N := 1) (R := R) n

/-- At level one `S₁ = 0`, so the lattice has rank `0`. -/
example : Module.finrank ℤ (diamondIntegral (Int.castRingHom ℂ).range 1 1) = 0 := by
  have := subsingleton_cuspForm_levelOne (k := 1) (Or.inl odd_one)
  rw [finrank_diamondIntegral, (cuspFormGamma1OneEquiv 1).finrank_eq]
  exact Module.finrank_zero_of_subsingleton

end TauCeti.CuspForm
