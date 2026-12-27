/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumPlane.Duality
public import TauCeti.QuantumGroups.QuantumPlane.WeylComparison
import TauCeti.LinearAlgebra.Basis.Diagonal
import TauCeti.LinearAlgebra.Basis.MaxSupport
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.GeneratorAction
import TauCeti.QuantumGroups.QuantumPlane.GeneratorAction

/-!
# The simple socle and simple head of the specialized rank-one modules

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an injective map `A → K`, and let `D` be a Cartan datum
with one simple root `αᵢ`, `ω` a weight with `⟨ω, hᵢ⟩ = 1`, and `vᵢ = v^(dᵢ)`. Let `k` be a field
over `A`, and let `Δ = k ⊗_A V_A(nω)` and `M = k ⊗_A M_A(n)` be the specializations of the Weyl
lattice and of the monomial lattice, as modules over `k ⊗_A U_A`. This file studies the specialized
comparison map `C : Δ → M`, for every `n` and every image of `v` in `k`, roots of unity included.

## Main results

* `TauCeti.QuantumPlane.range_baseChangeWeylLatticeToMonomialLattice_le_of_ne_bot`: every nonzero
  submodule of `M` contains the image of `C`; so this image is simple
  (`TauCeti.QuantumPlane.isSimpleModule_range_baseChangeWeylLatticeToMonomialLattice`).
* `TauCeti.QuantumPlane.eq_top_of_not_le_ker_baseChangeWeylLatticeToMonomialLattice`: every
  submodule of `Δ` which is not contained in the kernel of `C` is `Δ`.
* `TauCeti.QuantumPlane.isSimpleModule_baseChange_weylLattice_iff`: `Δ` is simple if and only if no
  `[n choose j]_(vᵢ)` with `j ≤ n` vanishes in `k`.
* `TauCeti.QuantumPlane.ker_baseChangeWeylLatticeToMonomialLattice_eq_bot_iff`: the kernel of `C`
  is `0` under the same condition.
* `TauCeti.QuantumPlane.not_isCompl_ker_baseChangeWeylLatticeToMonomialLattice` and
  `TauCeti.QuantumPlane.not_isCompl_range_baseChangeWeylLatticeToMonomialLattice`: the kernel
  of `C` is not a direct summand of `Δ` unless it is `0`, and the image of `C` is not a direct
  summand of `M` unless it is `M`.
* `TauCeti.QuantumPlane.map_baseChangeMonomialLatticeEquivDual_range_eq_dualAnnihilator_ker`: the
  duality `T_n` maps the image of `C` onto the annihilator of the kernel of `C`.

* `TauCeti.QuantumPlane.baseChangeMonomialLatticeEquivDual_apply_basis`: the value of the scalar
  extension of `T_n` at `1 ⊗ b_m`, for every commutative `A`-algebra `R`.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59, Propositions 1.22 and 3.3.
-/

public section

open LaurentPolynomial
open _root_.Module
open scoped TensorProduct

namespace TauCeti.QuantumPlane

open QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [Subsingleton ι]
  {D : CartanDatum ι X Y} [Field K] [Algebra ℤ[T;T⁻¹] K] [FaithfulSMul ℤ[T;T⁻¹] K] {i : ι} {ω : X}
  (hω : D.coweight ω i = 1) {n : ℕ} (k : Type*) [Field k] [Algebra ℤ[T;T⁻¹] k]

attribute [local instance low] CentralBaseChange.module

local notation "v" => laurentParameter K

/-- The specialized comparison map takes `1 ⊗ v_(nω)` to `1 ⊗ w_0`. -/
private theorem map_highestVector :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    baseChangeWeylLatticeToMonomialLattice K hω n k
        ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K (n • ω)) =
      baseChangeMonomialLatticeBasis K hω n k 0 := by
  intro _ _
  rw [← baseChangeWeylLatticeBasisOfSubsingleton_zero k i
      (D.coweight_nsmul_of_coweight_eq_one hω n), baseChangeWeylLatticeToMonomialLattice_basis,
    Fin.val_zero, laurentQuantumBinomialAt_zero_right, map_one, one_smul]

/-- A nonzero submodule of `k ⊗_A M_A(n)` contains `1 ⊗ w_0`. -/
private theorem basis_zero_mem :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ S : Submodule (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n),
      S ≠ ⊥ → baseChangeMonomialLatticeBasis K hω n k 0 ∈ S := by
  intro _ _ S hS
  obtain ⟨x, hx, hx0⟩ := S.ne_bot_iff.mp hS
  -- Apply `E^(j)`, where `w_j` is the last basis vector occurring in `x`.
  obtain ⟨j, hj, hxj⟩ :=
    (baseChangeMonomialLatticeBasis K hω n k).exists_repr_ne_zero_and_apply_eq_smul
      (fun j => Algebra.lsmul k k (k ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n)
        ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i j⟩ :
          integralForm D K)))
      (fun j m hm =>
        one_tmul_quantumDividedPower_e_smul_baseChangeMonomialLatticeBasis_of_lt hω k hm)
      hx0
  have hE := one_tmul_quantumDividedPower_e_smul_baseChangeMonomialLatticeBasis (K := K) hω k j j
  dsimp only at hE
  rw [laurentQuantumBinomialAt_self, map_one, one_smul,
    show (⟨j - j, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext (Nat.sub_self _)] at hE
  simp only [Algebra.lsmul_coe] at hxj
  rw [hE] at hxj
  exact ((S.restrictScalars k).smul_mem_iff hj).mp (hxj ▸ S.smul_mem _ hx)

/-- **The image of the comparison map is the socle**: every nonzero submodule of `k ⊗_A M_A(n)`
contains the image of `k ⊗ C_n`. -/
theorem range_baseChangeWeylLatticeToMonomialLattice_le_of_ne_bot :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ S : Submodule (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n),
      S ≠ ⊥ → LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n k) ≤ S := by
  intro _ _ S hS
  rw [LinearMap.range_eq_map, Submodule.map_le_iff_le_comap, top_le_iff]
  refine eq_top_of_one_tmul_weylLatticeHighestVector_mem ?_
  rw [Submodule.mem_comap, map_highestVector]
  exact basis_zero_mem hω k S hS

/-- **The image of the specialized comparison map `k ⊗ C_n` is simple**, for every `n` and every
image of `v` in the field `k`. -/
theorem isSimpleModule_range_baseChangeWeylLatticeToMonomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    IsSimpleModule (k ⊗[ℤ[T;T⁻¹]] integralForm D K)
      (LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n k)) := by
  intro _ _
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h => ?_, fun S hS => ?_⟩
  · have h0 := LinearMap.mem_range_self (baseChangeWeylLatticeToMonomialLattice K hω n k)
      ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K (n • ω))
    rw [h, Submodule.mem_bot, map_highestVector] at h0
    exact (baseChangeMonomialLatticeBasis K hω n k).ne_zero 0 h0
  · by_contra hS0
    exact hS.not_ge (range_baseChangeWeylLatticeToMonomialLattice_le_of_ne_bot hω k S hS0)

/-- A submodule of `k ⊗_A V_A(λ)` which contains a vector with nonzero coefficient at `1 ⊗ v_λ` is
everything. -/
private theorem eq_top_of_repr_zero_ne_zero {lam : X} (hn : D.coweight lam i = n)
    {S : Submodule (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] weylLattice D K lam)}
    {x : k ⊗[ℤ[T;T⁻¹]] weylLattice D K lam} (hx : x ∈ S)
    (h0 : (baseChangeWeylLatticeBasisOfSubsingleton k i hn).repr x 0 ≠ 0) : S = ⊤ := by
  set b := baseChangeWeylLatticeBasisOfSubsingleton (K := K) k i hn
  -- `F^(n)` maps `b_0` to `b_n` and kills the other `b_m`, and `E^(n)` maps `b_n` to `b_0`.
  have hF0 := one_tmul_quantumDividedPower_f_smul_baseChangeWeylLatticeBasisOfSubsingleton
    (K := K) hn k (j := 0) (r := n) (by omega)
  have hEn := one_tmul_quantumDividedPower_e_smul_baseChangeWeylLatticeBasisOfSubsingleton
    (K := K) hn k (j := Fin.last n) (r := n) (by simp)
  simp only [zero_add, Fin.val_last, Nat.sub_self, laurentQuantumBinomialAt_self, map_one, one_smul,
    Fin.mk_zero'] at hF0 hEn
  have hF : ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]]
      (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i n⟩ : integralForm D K)) • x =
        b.repr x 0 • b (Fin.last n) := by
    conv_lhs => rw [← b.sum_repr x, Finset.smul_sum]
    rw [Finset.sum_eq_single 0 (fun m _ hm => ?_) (by simp), smul_comm]
    · exact congrArg (b.repr x 0 • ·) hF0
    · have hm0 : 0 < (m : ℕ) := Fin.pos_iff_ne_zero.mpr hm
      rw [smul_comm,
        one_tmul_quantumDividedPower_f_smul_baseChangeWeylLatticeBasisOfSubsingleton_of_lt
          hn k (by omega), smul_zero]
  have hn' : b (Fin.last n) ∈ S :=
    ((S.restrictScalars k).smul_mem_iff h0).mp (hF ▸ S.smul_mem _ hx)
  refine eq_top_of_one_tmul_weylLatticeHighestVector_mem ?_
  rw [← baseChangeWeylLatticeBasisOfSubsingleton_zero k i hn, ← hEn]
  exact S.smul_mem _ hn'

/-- **The Weyl module has a simple head**: every submodule of `k ⊗_A V_A(nω)` which is not contained
in the kernel of `k ⊗ C_n` is everything. -/
theorem eq_top_of_not_le_ker_baseChangeWeylLatticeToMonomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ S : Submodule (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] weylLattice D K (n • ω)),
      ¬ S ≤ LinearMap.ker (baseChangeWeylLatticeToMonomialLattice K hω n k) → S = ⊤ := by
  intro _ _ S hS
  set C := baseChangeWeylLatticeToMonomialLattice K hω n k
  have hne : S.map C ≠ ⊥ := fun h => hS (Submodule.map_le_iff_le_comap.mp h.le)
  obtain ⟨x, hx, hxC⟩ := basis_zero_mem hω k _ hne
  refine eq_top_of_repr_zero_ne_zero k (D.coweight_nsmul_of_coweight_eq_one hω n) hx fun h0 => ?_
  have h := (baseChangeWeylLatticeBasisOfSubsingleton (K := K) k i
    (D.coweight_nsmul_of_coweight_eq_one hω n)).repr_apply_eq_mul_of_apply_eq_smul
      (baseChangeMonomialLatticeBasis K hω n k) (g := C.restrictScalars k)
      (baseChangeWeylLatticeToMonomialLattice_basis hω k) x 0
  rw [LinearMap.restrictScalars_apply, hxC, h0, Basis.repr_self] at h
  simp at h

/-- The kernel of the specialized comparison map is not everything. -/
private theorem ker_map_ne_top :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    LinearMap.ker (baseChangeWeylLatticeToMonomialLattice K hω n k) ≠ ⊤ := by
  intro _ _ h
  have h0 := map_highestVector (K := K) hω k (n := n)
  rw [LinearMap.ker_eq_top.mp h, LinearMap.zero_apply] at h0
  exact (baseChangeMonomialLatticeBasis K hω n k).ne_zero 0 h0.symm

/-- The kernel of the specialized comparison map is `0` if and only if no `[n choose j]` with
`j ≤ n` vanishes in `k`. -/
theorem ker_baseChangeWeylLatticeToMonomialLattice_eq_bot_iff :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    LinearMap.ker (baseChangeWeylLatticeToMonomialLattice K hω n k) = ⊥ ↔
      ∀ j ≤ n, algebraMap ℤ[T;T⁻¹] k (laurentQuantumBinomialAt D i n j) ≠ 0 := by
  intro _ _
  set C := baseChangeWeylLatticeToMonomialLattice K hω n k
  have hk := ker_baseChange_weylLatticeToMonomialLattice (K := K) hω (n := n) k
  dsimp only at hk
  rw [← restrictScalars_baseChangeWeylLatticeToMonomialLattice, LinearMap.ker_restrictScalars] at hk
  rw [← Submodule.restrictScalars_eq_bot_iff k, hk, Submodule.span_eq_bot]
  constructor
  · intro h j hj h0
    exact (baseChangeWeylLatticeBasisOfSubsingleton (K := K) k i
      (D.coweight_nsmul_of_coweight_eq_one hω n)).ne_zero ⟨j, by omega⟩ (h _ ⟨_, h0, rfl⟩)
  · rintro h _ ⟨j, hj, rfl⟩
    exact absurd hj (h j j.is_le)

include hω in
/-- **Simplicity of the specialized Weyl modules in rank one**: `k ⊗_A V_A(nω)` is simple if and
only if no `[n choose j]_(vᵢ)` with `j ≤ n` vanishes in `k`. -/
theorem isSimpleModule_baseChange_weylLattice_iff :
    IsSimpleModule (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] weylLattice D K (n • ω)) ↔
      ∀ j ≤ n, algebraMap ℤ[T;T⁻¹] k (laurentQuantumBinomialAt D i n j) ≠ 0 := by
  let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
  have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
  refine ⟨fun h => ?_, isSimpleModule_baseChange_weylLattice_of_subsingleton_of_ne_zero
    (D.coweight_nsmul_of_coweight_eq_one hω n)⟩
  exact (ker_baseChangeWeylLatticeToMonomialLattice_eq_bot_iff (K := K) hω k).mp
    ((eq_bot_or_eq_top _).resolve_right (ker_map_ne_top hω k))

/-! ### The two extensions do not split -/

/-- The kernel of `k ⊗ C_n` is a direct summand of `k ⊗_A V_A(nω)` only if it is `0`. -/
theorem not_isCompl_ker_baseChangeWeylLatticeToMonomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    LinearMap.ker (baseChangeWeylLatticeToMonomialLattice K hω n k) ≠ ⊥ →
      ∀ S, ¬ IsCompl (LinearMap.ker (baseChangeWeylLatticeToMonomialLattice K hω n k)) S := by
  intro _ _ hker S hS
  by_cases hle : S ≤ LinearMap.ker (baseChangeWeylLatticeToMonomialLattice K hω n k)
  · exact ker_map_ne_top hω k (by simpa [hle] using hS.sup_eq_top)
  · rw [eq_top_of_not_le_ker_baseChangeWeylLatticeToMonomialLattice hω k S hle] at hS
    exact hker (by simpa using hS.inf_eq_bot)

/-- The image of `k ⊗ C_n` is a direct summand of `k ⊗_A M_A(n)` only if it is everything. -/
theorem not_isCompl_range_baseChangeWeylLatticeToMonomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n k) ≠ ⊤ →
      ∀ S, ¬ IsCompl (LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n k)) S := by
  intro _ _ hrange S hS
  have hS0 : S ≠ ⊥ := fun h => hrange (by simpa [h] using hS.sup_eq_top)
  have hle := range_baseChangeWeylLatticeToMonomialLattice_le_of_ne_bot hω k S hS0
  have h0 : LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n k) = ⊥ := by
    simpa [hle] using hS.inf_eq_bot
  have hatom := (isSimpleModule_iff_isAtom.mp
    (isSimpleModule_range_baseChangeWeylLatticeToMonomialLattice (K := K) hω k (n := n))).1
  exact hatom h0

/-! ### The duality exchanges image and kernel -/

/-- The value of the scalar extension of `T_n` at `1 ⊗ b_m`, for an arbitrary argument. -/
theorem baseChangeMonomialLatticeEquivDual_apply_basis (R : Type*) [CommRing R]
    [Algebra ℤ[T;T⁻¹] R] (m : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ y : R ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n,
      baseChangeMonomialLatticeEquivDual K hω n R y
          (baseChangeWeylLatticeBasisOfSubsingleton R i
            (D.coweight_nsmul_of_coweight_eq_one hω n) m) =
        (weylDualityScalar (Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R)
          (genericUnit ℤ ^ D.symmetrizer i)) n m.rev : R) *
            (baseChangeMonomialLatticeBasis K hω n R).repr y m.rev := by
  intro _ _ y
  set b := baseChangeMonomialLatticeBasis K hω n R
  set a := weylDualityScalar (Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R)
    (genericUnit ℤ ^ D.symmetrizer i)) n m.rev with ha
  have h : (baseChangeMonomialLatticeEquivDual K hω n R).toLinearMap.flip
      (baseChangeWeylLatticeBasisOfSubsingleton R i
        (D.coweight_nsmul_of_coweight_eq_one hω n) m) = (a : R) • b.coord m.rev := by
    refine b.ext fun j => ?_
    rw [LinearMap.flip_apply, LinearEquiv.coe_toLinearMap, baseChangeMonomialLatticeBasis_apply,
      baseChangeMonomialLatticeEquivDual_homogeneousBasis, LinearMap.smul_apply,
      ← baseChangeMonomialLatticeBasis_apply, Basis.coord_apply, Basis.repr_self]
    by_cases hj : j = m.rev
    · subst hj
      simp [ha, Fin.val_rev, show n - (m : ℕ) + m = n by omega]
    · have hj' : (j : ℕ) + m ≠ n := fun h => hj (Fin.ext (by rw [Fin.val_rev]; omega))
      simp [hj, hj']
  exact LinearMap.congr_fun h y

/-- **The duality `T_n` maps the image of `k ⊗ C_n` onto the annihilator of its kernel.** -/
theorem map_baseChangeMonomialLatticeEquivDual_range_eq_dualAnnihilator_ker :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ((LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n k)).restrictScalars k).map
        (baseChangeMonomialLatticeEquivDual K hω n k).toLinearMap =
      ((LinearMap.ker
        (baseChangeWeylLatticeToMonomialLattice K hω n k)).restrictScalars k).dualAnnihilator := by
  intro _ _
  have hn := D.coweight_nsmul_of_coweight_eq_one hω n
  have hk := ker_baseChange_weylLatticeToMonomialLattice (K := K) hω (n := n) k
  dsimp only at hk
  rw [← restrictScalars_baseChangeWeylLatticeToMonomialLattice, LinearMap.ker_restrictScalars] at hk
  have hr (y : k ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n) :=
    (baseChangeWeylLatticeBasisOfSubsingleton (K := K) k i hn).mem_range_iff_of_apply_eq_smul
      (baseChangeMonomialLatticeBasis K hω n k)
      (g := (baseChangeWeylLatticeToMonomialLattice K hω n k).restrictScalars k)
      (baseChangeWeylLatticeToMonomialLattice_basis hω k) y
  rw [LinearMap.range_restrictScalars] at hr
  refine Submodule.ext fun φ => ?_
  obtain ⟨y, rfl⟩ := (baseChangeMonomialLatticeEquivDual K hω n k).surjective φ
  rw [hk, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, hr,
    Submodule.mem_dualAnnihilator]
  have hsymm (j : Fin (n + 1)) : algebraMap ℤ[T;T⁻¹] k (laurentQuantumBinomialAt D i n j.rev) =
      algebraMap ℤ[T;T⁻¹] k (laurentQuantumBinomialAt D i n j) := by
    rw [algebraMap_laurentQuantumBinomialAt, algebraMap_laurentQuantumBinomialAt, Fin.val_rev,
      Nat.add_sub_add_right, quantumBinomial_symm _ j.is_le]
  constructor
  · intro h x hx
    refine (Submodule.span_le (p := LinearMap.ker
      (baseChangeMonomialLatticeEquivDual K hω n k y))).mpr ?_ hx
    rintro _ ⟨m, hm, rfl⟩
    have h0 := h m.rev
    rw [hsymm, hm, zero_dvd_iff] at h0
    exact (baseChangeMonomialLatticeEquivDual_apply_basis hω k m y).trans (by rw [h0, mul_zero])
  · intro h j
    by_cases hj : algebraMap ℤ[T;T⁻¹] k (laurentQuantumBinomialAt D i n j) = 0
    · have h0 := h _ (Submodule.subset_span ⟨j.rev, (hsymm j).trans hj, rfl⟩)
      rw [baseChangeMonomialLatticeEquivDual_apply_basis, Fin.rev_rev,
        Units.mul_right_eq_zero] at h0
      rw [h0]
      exact dvd_zero _
    · exact (isUnit_iff_ne_zero.mpr hj).dvd

end TauCeti.QuantumPlane
