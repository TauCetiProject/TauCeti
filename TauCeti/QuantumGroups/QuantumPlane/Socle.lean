/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.GeneratorAction
public import TauCeti.QuantumGroups.QuantumPlane.Duality
public import TauCeti.RingTheory.SimpleModule.Essential
import TauCeti.LinearAlgebra.Basis.Diagonal
import TauCeti.LinearAlgebra.Basis.MaxSupport
import TauCeti.QuantumGroups.QuantumPlane.GeneratorAction

/-!
# The simple socle and simple head of the specialized rank-one modules

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an injective map `A → K`, and let `D` be a Cartan datum
with one simple root `αᵢ`, `ω` a weight with `⟨ω, hᵢ⟩ = 1`, and `vᵢ = v^(dᵢ)`. Let `k` be a field
over `A`, and let `Δ = k ⊗_A V_A(nω)` and `M = k ⊗_A M_A(n)` be the specializations of the Weyl
lattice and of the monomial lattice, as modules over `k ⊗_A U_A`. This file studies the specialized
comparison map `C : Δ → M`, for every `n` and every image of `v` in `k`, roots of unity included.
The image of `C` is the simple socle of `M`, and the kernel of `C` is the largest proper submodule
of `Δ`. For the head of `k ⊗_A V_A(λ)` for a general weight `λ`, see
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.GeneratorAction`.

## Main results

* `TauCeti.QuantumPlane.isLeast_range_baseChangeWeylLatticeToMonomialLattice`: the image of `C` is
  the smallest nonzero submodule of `M`. So it is simple
  (`TauCeti.QuantumPlane.isSimpleModule_range_baseChangeWeylLatticeToMonomialLattice`) and equal to
  the socle of `M`
  (`TauCeti.QuantumPlane.range_baseChangeWeylLatticeToMonomialLattice_eq_socle`).
* `TauCeti.QuantumPlane.isGreatest_ker_baseChangeWeylLatticeToMonomialLattice`: the kernel of `C` is
  the largest proper submodule of `Δ`. So it is the Jacobson radical of `Δ`
  (`TauCeti.QuantumPlane.ker_baseChangeWeylLatticeToMonomialLattice_eq_jacobson`).
* `ker_baseChangeWeylLatticeToMonomialLattice_eq_baseChangeWeylLatticeRadicalOfSubsingleton`,
  in the same namespace: over every commutative `A`-algebra, the kernel of `C` consists of the
  vectors whose coefficient at `1 ⊗ b_j` is killed by `[n choose j]_(vᵢ)`, for every `j`.
* `TauCeti.QuantumPlane.isEssential_range_baseChangeWeylLatticeToMonomialLattice`: over every
  commutative `A`-algebra, the image of `C` meets every nonzero submodule of `M`.
* `TauCeti.QuantumPlane.not_isCompl_ker_baseChangeWeylLatticeToMonomialLattice` and
  `TauCeti.QuantumPlane.not_isCompl_range_baseChangeWeylLatticeToMonomialLattice`: over every
  commutative `A`-algebra, the kernel of `C` is not a direct summand of `Δ` unless it is `0`, and
  the image of `C` is not a direct summand of `M` unless it is `M`.
* `TauCeti.QuantumPlane.map_baseChangeMonomialLatticeEquivDual_range_eq_dualAnnihilator_ker`: the
  duality `T_n` maps the image of `C` onto the annihilator of the kernel of `C`.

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

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- The scalar extension of the comparison map to `R` takes `1 ⊗ v_(nω)` to `1 ⊗ w_0`. -/
private theorem map_highestVector :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    baseChangeWeylLatticeToMonomialLattice K hω n R
        ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K (n • ω)) =
      baseChangeMonomialLatticeBasis K hω n R 0 := by
  intro _ _
  rw [← baseChangeWeylLatticeBasisOfSubsingleton_zero R i
      (D.coweight_nsmul_of_coweight_eq_one hω n), ← LinearMap.restrictScalars_apply R,
    restrictScalars_baseChangeWeylLatticeToMonomialLattice,
    baseChange_weylLatticeToMonomialLattice_basis, Fin.val_zero,
    laurentQuantumBinomialAt_zero_right, map_one, one_smul]

/-- A nonzero submodule of `R ⊗_A M_A(n)` contains a nonzero multiple of `1 ⊗ w_0`. -/
private theorem exists_smul_basis_zero_mem :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ S : Submodule (R ⊗[ℤ[T;T⁻¹]] integralForm D K) (R ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n),
      S ≠ ⊥ → ∃ a : R, a ≠ 0 ∧ a • baseChangeMonomialLatticeBasis K hω n R 0 ∈ S := by
  intro _ _ S hS
  obtain ⟨x, hx, hx0⟩ := S.ne_bot_iff.mp hS
  -- Apply `E^(j)`, where `w_j` is the last basis vector occurring in `x`.
  obtain ⟨j, hj, hxj⟩ :=
    (baseChangeMonomialLatticeBasis K hω n R).exists_repr_ne_zero_and_apply_eq_smul
      (fun j => Algebra.lsmul R R (R ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n)
        ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i j⟩ :
          integralForm D K)))
      (fun j m hm =>
        one_tmul_quantumDividedPower_e_smul_baseChangeMonomialLatticeBasis_of_lt hω R hm)
      hx0
  have hE := one_tmul_quantumDividedPower_e_smul_baseChangeMonomialLatticeBasis (K := K) hω R j j
  dsimp only at hE
  rw [laurentQuantumBinomialAt_self, map_one, one_smul,
    show (⟨j - j, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext (Nat.sub_self _)] at hE
  simp only [Algebra.lsmul_coe] at hxj
  rw [hE] at hxj
  exact ⟨_, hj, hxj ▸ S.smul_mem _ hx⟩

/-! ### The socle of the monomial module -/

/-- **The image of the scalar extension of `C_n` to `R` is an essential submodule** of
`R ⊗_A M_A(n)`, for every commutative `A`-algebra `R`: it meets every nonzero submodule. -/
theorem isEssential_range_baseChangeWeylLatticeToMonomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    IsEssential (LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n R)) := by
  intro _ _
  refine isEssential_iff.mpr fun S hS => by_contra fun hS0 => ?_
  obtain ⟨a, ha, haS⟩ := exists_smul_basis_zero_mem hω R S hS0
  have hmem : a • baseChangeMonomialLatticeBasis K hω n R 0 ∈
      LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n R) :=
    ((LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n R)).restrictScalars R).smul_mem
      a ⟨_, map_highestVector hω R⟩
  have h0 := Submodule.mem_inf.mpr ⟨hmem, haS⟩
  rw [hS, Submodule.mem_bot] at h0
  have h := congrArg (fun z => (baseChangeMonomialLatticeBasis K hω n R).repr z 0) h0
  simp only [map_smul, smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one,
    LinearEquiv.map_zero, zero_apply] at h
  exact ha h

/-- **The image of the specialized comparison map `k ⊗ C_n` is the smallest nonzero submodule** of
`k ⊗_A M_A(n)`, for every `n` and every image of `v` in the field `k`. -/
theorem isLeast_range_baseChangeWeylLatticeToMonomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    IsLeast {S : Submodule (k ⊗[ℤ[T;T⁻¹]] integralForm D K)
      (k ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n) | S ≠ ⊥}
      (LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n k)) := by
  intro _ _
  refine ⟨fun h => ?_, fun S hS => ?_⟩
  · have h0 := LinearMap.mem_range_self (baseChangeWeylLatticeToMonomialLattice K hω n k)
      ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K (n • ω))
    rw [h, Submodule.mem_bot, map_highestVector] at h0
    exact (baseChangeMonomialLatticeBasis K hω n k).ne_zero 0 h0
  · rw [LinearMap.range_eq_map, Submodule.map_le_iff_le_comap, top_le_iff]
    refine eq_top_of_one_tmul_weylLatticeHighestVector_mem ?_
    rw [Submodule.mem_comap, map_highestVector]
    obtain ⟨a, ha, haS⟩ := exists_smul_basis_zero_mem hω k S hS
    exact ((S.restrictScalars k).smul_mem_iff ha).mp haS

/-- **The image of the specialized comparison map `k ⊗ C_n` is simple.** -/
theorem isSimpleModule_range_baseChangeWeylLatticeToMonomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    IsSimpleModule (k ⊗[ℤ[T;T⁻¹]] integralForm D K)
      (LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n k)) := by
  intro _ _
  exact isSimpleModule_iff_isAtom.mpr (isLeast_ne_bot_iff_isAtom_and_isEssential.mp
    (isLeast_range_baseChangeWeylLatticeToMonomialLattice hω k)).1

/-- **The image of the specialized comparison map `k ⊗ C_n` is the socle** of `k ⊗_A M_A(n)`. -/
theorem range_baseChangeWeylLatticeToMonomialLattice_eq_socle :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n k) =
      socle (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n) := by
  intro _ _
  have _ := isSimpleModule_range_baseChangeWeylLatticeToMonomialLattice (K := K) hω k (n := n)
  exact (isLeast_ne_bot_iff_isAtom_and_isEssential.mp
    (isLeast_range_baseChangeWeylLatticeToMonomialLattice hω k)).2.eq_socle_of_isSemisimpleModule
      inferInstance

/-! ### The head of the Weyl module -/

/-- The kernel of the scalar extension of `C_n` to a commutative `A`-algebra `R` consists of the
vectors whose coefficient at `1 ⊗ b_j` is killed by `[n choose j]_(vᵢ)`, for every `j`. -/
theorem ker_baseChangeWeylLatticeToMonomialLattice_eq_baseChangeWeylLatticeRadicalOfSubsingleton :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    LinearMap.ker (baseChangeWeylLatticeToMonomialLattice K hω n R) =
      baseChangeWeylLatticeRadicalOfSubsingleton (D.coweight_nsmul_of_coweight_eq_one hω n) R := by
  intro _ _
  ext x
  have h := (baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i
    (D.coweight_nsmul_of_coweight_eq_one hω n)).repr_apply_eq_mul_of_apply_eq_smul
      (baseChangeMonomialLatticeBasis K hω n R)
      (baseChange_weylLatticeToMonomialLattice_basis hω R) x
  rw [LinearMap.mem_ker, ← LinearMap.restrictScalars_apply R,
    restrictScalars_baseChangeWeylLatticeToMonomialLattice,
    mem_baseChangeWeylLatticeRadicalOfSubsingleton,
    ← (baseChangeMonomialLatticeBasis K hω n R).forall_coord_eq_zero_iff]
  exact forall_congr' fun j => by rw [← h j, Basis.coord_apply]

/-- **The kernel of the specialized comparison map `k ⊗ C_n` is the largest proper submodule** of
`k ⊗_A V_A(nω)`, for every `n` and every image of `v` in the field `k`. -/
theorem isGreatest_ker_baseChangeWeylLatticeToMonomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    IsGreatest {S : Submodule (k ⊗[ℤ[T;T⁻¹]] integralForm D K)
      (k ⊗[ℤ[T;T⁻¹]] weylLattice D K (n • ω)) | S ≠ ⊤}
      (LinearMap.ker (baseChangeWeylLatticeToMonomialLattice K hω n k)) := by
  intro _ _
  rw [ker_baseChangeWeylLatticeToMonomialLattice_eq_baseChangeWeylLatticeRadicalOfSubsingleton]
  exact isGreatest_baseChangeWeylLatticeRadicalOfSubsingleton _ k

/-- **The kernel of the specialized comparison map `k ⊗ C_n` is the Jacobson radical** of
`k ⊗_A V_A(nω)`. -/
theorem ker_baseChangeWeylLatticeToMonomialLattice_eq_jacobson :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    LinearMap.ker (baseChangeWeylLatticeToMonomialLattice K hω n k) =
      Module.jacobson (k ⊗[ℤ[T;T⁻¹]] integralForm D K) (k ⊗[ℤ[T;T⁻¹]] weylLattice D K (n • ω)) := by
  intro _ _
  rw [ker_baseChangeWeylLatticeToMonomialLattice_eq_baseChangeWeylLatticeRadicalOfSubsingleton,
    jacobson_baseChange_weylLattice_of_subsingleton]

/-! ### The two extensions do not split -/

/-- The kernel of the scalar extension of `C_n` to a commutative `A`-algebra `R` is a direct summand
of `R ⊗_A V_A(nω)` only if it is `0`. -/
theorem not_isCompl_ker_baseChangeWeylLatticeToMonomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    LinearMap.ker (baseChangeWeylLatticeToMonomialLattice K hω n R) ≠ ⊥ →
      ∀ S, ¬ IsCompl (LinearMap.ker (baseChangeWeylLatticeToMonomialLattice K hω n R)) S := by
  intro _ _ hker S hS
  rw [ker_baseChangeWeylLatticeToMonomialLattice_eq_baseChangeWeylLatticeRadicalOfSubsingleton]
    at hker hS
  exact hker ((isSuperfluous_baseChangeWeylLatticeRadicalOfSubsingleton _ R).eq_bot_of_isCompl hS)

/-- The image of the scalar extension of `C_n` to a commutative `A`-algebra `R` is a direct summand
of `R ⊗_A M_A(n)` only if it is everything. -/
theorem not_isCompl_range_baseChangeWeylLatticeToMonomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n R) ≠ ⊤ →
      ∀ S, ¬ IsCompl (LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n R)) S := by
  intro _ _ hrange S hS
  have hbot : S = ⊥ := (isEssential_range_baseChangeWeylLatticeToMonomialLattice
    hω R).eq_bot_of_disjoint hS.disjoint
  exact hrange (eq_top_of_isCompl_bot (hbot ▸ hS))

/-! ### The duality exchanges image and kernel -/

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
  have hr (y : k ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n) :=
    (baseChangeWeylLatticeBasisOfSubsingleton (K := K) k i hn).mem_range_iff_of_apply_eq_smul
      (baseChangeMonomialLatticeBasis K hω n k)
      (baseChange_weylLatticeToMonomialLattice_basis hω k) y
  rw [← LinearMap.range_restrictScalars, ← LinearMap.ker_restrictScalars,
    restrictScalars_baseChangeWeylLatticeToMonomialLattice,
    ker_baseChange_weylLatticeToMonomialLattice]
  refine Submodule.ext fun φ => ?_
  obtain ⟨y, rfl⟩ := (baseChangeMonomialLatticeEquivDual K hω n k).surjective φ
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, hr, Submodule.mem_dualAnnihilator]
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
