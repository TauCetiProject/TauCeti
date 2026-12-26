/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.Semilinear
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.BasedModule.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable

/-!
# The based module `V(0)`, and Kashiwara's normalization

For generic `q`, the one-dimensional module `V(0)`, with its highest vector as basis, is a based
module for every Cartan datum and over every coefficient semiring `A`.

The lowering operators in a based module must be Lusztig's `Fᵢ` and not Kashiwara's `fᵢ = Fᵢ Kᵢ`. If
`ψ` is the bar map of a bar-invariant integral basis and fixes `m ∈ M_λ`, then
`ψ (fᵢ m) = qᵢ^(-2⟨λ, hᵢ⟩) fᵢ m`. So for generic `qᵢ` and `⟨λ, hᵢ⟩ ≠ 0`, a based module `V(λ)` whose
basis contains the highest vector `u_λ` does not have `fᵢ u_λ` in its basis. For the vector
representation of `U_q(sl₂)` this excludes the basis `u, f u`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.zeroBasis`: the highest vector as a
  basis of `V(0)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isBasedModule_of_e_smul_eq_zero_of_f_smul_eq_zero`: a
  one-dimensional module on which the `Eᵢ` and `Fᵢ` act by zero is a based module, if its weight is
  zero.
* `TauCeti.QuantizedEnvelopingAlgebra.isBasedModule_zeroBasis`: `V(0)` is a based module, for
  generic `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.map_normalizedF_smul`: the bar map on `fᵢ m`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.normalizedF_smul_notMem_range`: `fᵢ (b j)` is not
  in the basis `b`, if `qᵢ` is generic, `b j ∈ M_λ` and `⟨λ, hᵢ⟩ ≠ 0`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  27.1.2.
* H. Bao and W. Wang, *Canonical bases in tensor products revisited*, Amer. J. Math. 138 (2016),
  §2.1.
-/

public section

open Module Submodule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

/-! ### Weight zero -/

namespace IrreducibleIntegrable

/-- The highest vector as a basis of `V(0)`, for `q ≠ 0`. -/
noncomputable def zeroBasis (D : CartanDatum ι X Y) (hq : q ≠ 0) :
    Basis (Fin 1) K (IrreducibleIntegrable D q (0 : X)) :=
  haveI : Module.Finite K (IrreducibleIntegrable D q (0 : X)) :=
    Module.finite_of_finrank_pos (by simp [finrank_irreducibleIntegrable_zero hq])
  basisOfLinearIndependentOfCardEqFinrank' (fun _ => highestVector D q 0)
    (LinearIndependent.of_subsingleton 0 (highestVector_ne_zero hq D.isDominant_zero))
    (by simp [finrank_irreducibleIntegrable_zero hq])

@[simp]
theorem zeroBasis_apply (hq : q ≠ 0) (n : Fin 1) : zeroBasis D hq n = highestVector D q 0 := by
  simp [zeroBasis]

end IrreducibleIntegrable

section OneDimensional

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] {J : Set ι} {hM : IsIntegrableAlong D q M J}
  {hgen : ∀ i ∈ J, IsGenericQuantumParameter (q ^ D.symmetrizer i)} {A O : Type*} [CommSemiring A]
  [Algebra A K] [Module A M] [IsScalarTower A K M] [CommRing O] [IsLocalRing O] [Algebra O K]
  [IsFractionRing O K] [Module O M] [IsScalarTower O K M] {σ : K →+* K} {ψ : M →ₛₗ[σ] M}

/-- **One-dimensional based modules.** Let `M` be one-dimensional and integrable along `J`, with
`qᵢ` generic for `i ∈ J`. If the vector of a one-element basis has weight zero, is killed by all
`Eᵢ` and `Fᵢ`, and is fixed by the semilinear map `ψ`, then it is the basis of a based module, over
every coefficient semiring `A`. -/
theorem isBasedModule_of_e_smul_eq_zero_of_f_smul_eq_zero (b : Basis (Fin 1) K M)
    (hw : b 0 ∈ weightSpace D q M 0) (he : ∀ i, e D q i • b 0 = 0) (hf : ∀ i, f D q i • b 0 = 0)
    (hψ : ψ (b 0) = b 0) : IsBasedModule hM hgen A O ψ b where
  toIsBarBasis := by
    have key {x : QuantizedEnvelopingAlgebra D q} (hx : x • b 0 = 0) (p : K) (n : ℕ) :
        quantumDividedPower p x n • b 0 ∈ span A (Set.range b) := by
      cases n with
      | zero => simpa using subset_span (Set.mem_range_self (f := b) 0)
      | succ n => simp [quantumDividedPower_def, pow_succ, mul_smul, hx]
    refine .of_basis_of_map_k_smul (fun j => ⟨0, ?_⟩) (fun i n j => ?_) (fun i n j => ?_)
      (fun i j => ?_) (fun i j => ?_) fun y j => ?_ <;> obtain rfl := Subsingleton.elim j 0
    · exact hw
    · exact key (he i) _ n
    · exact key (hf i) _ n
    · rw [he, map_zero]
    · rw [hf, map_zero]
    · simp [mem_weightSpace.mp hw, hψ]
  isCrystalBasis := by
    -- Lusztig's operators vanish on the basis vector.
    have hF (i : J) := lusztigF_quantumDividedPower_smul (n := 0)
      (hM.mono (Set.singleton_subset_iff.mpr i.property)) (hgen i i.property) (he i)
    have hE (i : J) := lusztigE_eq_zero_of_e_smul_eq_zero
      (hM.mono (Set.singleton_subset_iff.mpr i.property)) (hgen i i.property) (he i)
    simp only [zero_add, quantumDividedPower_zero, one_smul,
      quantumDividedPower_one (hgen _ (Subtype.property _)).sub_inv_ne_zero, hf] at hF
    refine b.isCrystalBasis (fun j => ⟨0, ?_⟩) (fun i j => .inl ?_) (fun i j => .inl ?_)
      fun i j j' => ?_ <;> obtain rfl := Subsingleton.elim j 0
    · exact hw
    · rw [hF]
      exact zero_mem _
    · rw [hE]
      exact zero_mem _
    · obtain rfl := Subsingleton.elim j' 0
      rw [hF, hE]

end OneDimensional

open IrreducibleIntegrable in
/-- **`V(0)` is a based module**, for every Cartan datum, generic `q`, every endomorphism `σ` of
`K` and every coefficient semiring `A`. The basis is the highest vector, and `ψ` is the
`σ`-semilinear map that fixes it. -/
theorem isBasedModule_zeroBasis (σ : K →+* K) (hq : IsGenericQuantumParameter q) (A O : Type*)
    [CommSemiring A] [Algebra A K] [CommRing O] [IsLocalRing O] [Algebra O K] [IsFractionRing O K] :
    IsBasedModule ((isIntegrable_irreducibleIntegrable (D := D) (lam := 0) hq).isIntegrableAlong
        Set.univ) (fun i _ => hq.pow (D.symmetrizer_pos i)) A O
      ((zeroBasis D hq.ne_zero).semilinearMap σ (zeroBasis D hq.ne_zero))
      (zeroBasis D hq.ne_zero) := by
  refine isBasedModule_of_e_smul_eq_zero_of_f_smul_eq_zero _ ?_ (fun i => ?_) (fun i => ?_)
    (Basis.semilinearMap_apply_self ..)
  · simpa only [zeroBasis_apply] using highestVector_mem_weightSpace
  · simp
  · simpa using f_pow_succ_smul_highestVector_eq_zero (D := D) (q := q) (n := 0) (D.coweight_zero i)

/-! ### Kashiwara's normalization -/

namespace IsBarBasis

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] {σ : K →+* K} {ψ : M →ₛₗ[σ] M}
  {I A : Type*} [CommSemiring A] [Algebra A K] [Module A M] [IsScalarTower A K M]
  {b : Basis I K M} {lam : X} {m : M}

/-- If the bar map `ψ` of a bar-invariant integral basis fixes `m ∈ M_λ`, then
`ψ (fᵢ m) = qᵢ^(-2⟨λ, hᵢ⟩) fᵢ m` for Kashiwara's `fᵢ = Fᵢ Kᵢ`. -/
theorem map_normalizedF_smul (h : IsBarBasis D q A ψ b) (hm : m ∈ weightSpace D q M lam)
    (hψ : ψ m = m) (i : ι) :
    ψ (normalizedF D q i • m) =
      (q ^ D.symmetrizer i) ^ (-2 * D.pairing lam (D.coroot i)) • normalizedF D q i • m := by
  have h1 : ψ (simpleK D q i • m) = simpleKInv D q i • m := by
    rw [simpleK_def, h.map_k_smul, hψ, simpleKInv_def]
  rw [normalizedF_def, mul_smul, h.map_f_smul, h1, simpleK_smul_of_mem_weightSpace hm,
    simpleKInv_smul_of_mem_weightSpace hm, smul_comm (f D q i) (_ : K), smul_comm (f D q i) (_ : K),
    smul_smul]
  congr 1
  rcases eq_or_ne (q ^ D.symmetrizer i) 0 with h0 | h0
  · rcases eq_or_ne (D.pairing lam (D.coroot i)) 0 with hp | hp <;> simp [h0, hp, zero_zpow]
  · rw [← zpow_add₀ h0]
    congr 1
    ring

/-- **Kashiwara's `fᵢ` does not give bar-invariant integral bases.** For generic `qᵢ`, if the vector
`b j` of a bar-invariant integral basis has weight `λ` with `⟨λ, hᵢ⟩ ≠ 0`, then `fᵢ (b j)` is not in
the basis, where `fᵢ = Fᵢ Kᵢ`. For the highest vector `u` of the vector representation of `U_q(sl₂)`
this shows that `u, f u` is not such a basis, and so does not give a based module. -/
theorem normalizedF_smul_notMem_range (h : IsBarBasis D q A ψ b) {i : ι}
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {j : I}
    (hj : b j ∈ weightSpace D q M lam) (hp : D.pairing lam (D.coroot i) ≠ 0) :
    normalizedF D q i • b j ∉ Set.range b := by
  rintro ⟨l, hl⟩
  have h1 := h.map_normalizedF_smul hj (h.map_basis j) i
  rw [← hl, h.map_basis] at h1
  have h2 : (q ^ D.symmetrizer i) ^ (-2 * D.pairing lam (D.coroot i)) = 1 :=
    smul_left_injective K (b.ne_zero l) (by simpa using h1.symm)
  have h3 : -2 * D.pairing lam (D.coroot i) = 0 := hgen.zpow_injective (by simpa using h2)
  omega

end IsBarBasis

end TauCeti.QuantizedEnvelopingAlgebra
