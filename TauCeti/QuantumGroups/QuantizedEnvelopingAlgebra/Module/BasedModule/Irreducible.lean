/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.Semilinear
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.BasedModule.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable
import TauCeti.RepresentationTheory.Crystal.Basis.String

/-!
# First examples of based modules

* A module with trivial action: if a basis consists of vectors of weight zero that are killed by all
  `Eᵢ` and `Fᵢ`, then it is the basis of a based module, over every coefficient semiring `A`. For
  generic `q` this applies to `V(0)` with its highest vector, for every Cartan datum.
* The vector representation in rank one: for a datum with one simple root `i`, generic `q`, a weight
  `ω` with `⟨ω, hᵢ⟩ = 1` and an endomorphism `σ` of `K` with `σ q = q⁻¹`, the vectors `u, Fᵢ u` are
  the basis of a based module `V(ω)`, over every `A`. Here Lusztig's operators are not zero: they
  exchange `u` and `Fᵢ u`.

With Kashiwara's `fᵢ = Fᵢ Kᵢ` in place of `Fᵢ` the second example fails, by
`IsBarBasis.normalizedF_smul_notMem_range`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isBasedModule_of_e_smul_eq_zero_of_f_smul_eq_zero`: modules
  with trivial action.
* `TauCeti.QuantizedEnvelopingAlgebra.isBasedModule_zeroBasis`: `V(0)`, for generic `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.isBasedModule_basisOfSubsingleton_one`: `V(ω)` in rank one,
  for generic `q` and `σ q = q⁻¹`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  27.1.2.
* H. Bao and W. Wang, *Canonical bases in tensor products revisited*, Amer. J. Math. 138 (2016),
  §2.1.
-/

public section

open Module Submodule IsLocalRing

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

/-! ### Trivial action -/

/-- **Modules with trivial action.** Let `M` be integrable along `J`, with `qᵢ` generic for `i ∈ J`,
and let `K` be the fraction field of the local ring `O`. If the vectors of a basis `b` have weight
zero, are killed by all `Eᵢ` and `Fᵢ`, and are fixed by the semilinear map `ψ`, then `b` is the
basis of a based module, over every coefficient semiring `A`. -/
theorem isBasedModule_of_e_smul_eq_zero_of_f_smul_eq_zero {M I : Type*} [AddCommGroup M]
    [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
    [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] {J : Set ι}
    {hM : IsIntegrableAlong D q M J}
    {hgen : ∀ i ∈ J, IsGenericQuantumParameter (q ^ D.symmetrizer i)} {A O : Type*}
    [CommSemiring A] [Algebra A K] [Module A M] [IsScalarTower A K M] [CommRing O] [IsLocalRing O]
    [Algebra O K] [IsFractionRing O K] [Module O M] [IsScalarTower O K M] {σ : K →+* K}
    {ψ : M →ₛₗ[σ] M} (b : Basis I K M) (hw : ∀ j, b j ∈ weightSpace D q M 0)
    (he : ∀ i j, e D q i • b j = 0) (hf : ∀ i j, f D q i • b j = 0) (hψ : ∀ j, ψ (b j) = b j) :
    IsBasedModule hM hgen A O ψ b where
  toIsBarBasis := by
    have key {x : QuantizedEnvelopingAlgebra D q} {j : I} (hx : x • b j = 0) (p : K) (n : ℕ) :
        quantumDividedPower p x n • b j ∈ span A (Set.range b) := by
      cases n with
      | zero => simpa using subset_span (Set.mem_range_self (f := b) j)
      | succ n => simp [quantumDividedPower_def, pow_succ, mul_smul, hx]
    refine .of_basis_of_map_k_smul (fun j => ⟨0, hw j⟩) (fun i n j => key (he i j) _ n)
      (fun i n j => key (hf i j) _ n) (fun i j => ?_) (fun i j => ?_) fun y j => ?_
    · rw [he, map_zero]
    · rw [hf, map_zero]
    · simp [mem_weightSpace.mp (hw j), hψ]
  isCrystalBasis := by
    -- With no operators at all, `b` is a crystal basis, so its vectors are not in `𝔪 L`.
    have h0 : IsCrystalBasis (κ := Empty) nofun nofun (weightSpace D q M)
        (span O (Set.range b)) (Set.range b) :=
      b.isCrystalBasis (fun j => ⟨0, hw j⟩) nofun nofun nofun
    -- Lusztig's operators vanish on the basis.
    have hF (i : J) (j : I) := lusztigF_quantumDividedPower_smul_eq_zero (n := 0)
      (hM.mono (Set.singleton_subset_iff.mpr i.property)) (hgen i i.property) (hw j) (he i j)
      (by simp)
    have hE (i : J) (j : I) := lusztigE_eq_zero_of_e_smul_eq_zero
      (hM.mono (Set.singleton_subset_iff.mpr i.property)) (hgen i i.property) (he i j)
    simp only [quantumDividedPower_zero, one_smul] at hF
    refine b.isCrystalBasis (fun j => ⟨0, hw j⟩) (fun i j => .inl ?_) (fun i j => .inl ?_)
      fun i j j' => ?_
    · rw [hF]
      exact zero_mem _
    · rw [hE]
      exact zero_mem _
    · rw [hF, hE, zero_sub, zero_sub, neg_mem_iff, neg_mem_iff]
      exact iff_of_false (h0.notMem_smul ⟨j', rfl⟩) (h0.notMem_smul ⟨j, rfl⟩)

open IrreducibleIntegrable

/-- **`V(0)` is a based module**, for every Cartan datum, generic `q`, every endomorphism `σ` of
`K` and every coefficient semiring `A`, if `K` is the fraction field of the local ring `O`. The
basis is the highest vector, and `ψ` is the `σ`-semilinear map that fixes it. -/
theorem isBasedModule_zeroBasis (σ : K →+* K) (hq : IsGenericQuantumParameter q) (A O : Type*)
    [CommSemiring A] [Algebra A K] [CommRing O] [IsLocalRing O] [Algebra O K] [IsFractionRing O K] :
    IsBasedModule ((isIntegrable_irreducibleIntegrable (D := D) (lam := 0) hq).isIntegrableAlong
        Set.univ) (fun i _ => hq.pow (D.symmetrizer_pos i)) A O
      ((zeroBasis D hq.ne_zero).semilinearMap σ (zeroBasis D hq.ne_zero))
      (zeroBasis D hq.ne_zero) := by
  refine isBasedModule_of_e_smul_eq_zero_of_f_smul_eq_zero _ (fun _ => ?_) (fun i _ => ?_)
    (fun i _ => ?_) (Basis.semilinearMap_apply_self _ _ _)
  · simpa only [zeroBasis_apply] using highestVector_mem_weightSpace
  · simp
  · simpa using f_pow_succ_smul_highestVector_eq_zero (D := D) (q := q) (n := 0) (D.coweight_zero i)

/-! ### The vector representation in rank one -/

/-- The action on the two vectors of the basis `b = (u, Fᵢ u)` of `V(ω)`, for one simple root and
`⟨ω, hᵢ⟩ = 1`. -/
private theorem smul_basisOfSubsingleton_one [Subsingleton ι] {i : ι} {om : X}
    (hq : IsGenericQuantumParameter q) (hom : D.coweight om i = (1 : ℕ)) (j : ι) :
    let b := basisOfSubsingleton hq i hom
    e D q j • b 0 = 0 ∧ f D q j • b 0 = b 1 ∧ e D q j • b 1 = b 0 ∧ f D q j • b 1 = 0 := by
  intro b
  obtain rfl := Subsingleton.elim i j
  have hp : D.pairing om (D.coroot i) = 1 := by rw [← D.coweight_def, hom, Nat.cast_one]
  have he0 : e D q i • b 0 = 0 := by simp [b]
  have hf0 : f D q i • b 0 = b 1 := by simp [b]
  have hw0 : b 0 ∈ weightSpace D q (IrreducibleIntegrable D q om) om := by simp [b]
  refine ⟨he0, hf0, ?_, ?_⟩
  · have h := e_smul_f_pow_succ_smul_of_e_smul_eq_zero i hw0 he0 0
    simpa [hp, hf0, quantumInteger_one (hq.pow (D.symmetrizer_pos i)).sub_inv_ne_zero] using h
  · rw [← hf0, ← mul_smul, ← pow_two]
    simpa [b] using f_pow_succ_smul_highestVector_eq_zero (D := D) (q := q) hom

/-- The basis `u, Fᵢ u` of `V(ω)`, for one simple root and `⟨ω, hᵢ⟩ = 1`, is a bar-invariant
integral basis if `σ q = q⁻¹`. -/
private theorem isBarBasis_basisOfSubsingleton_one [Subsingleton ι] {i : ι} {om : X} {σ : K →+* K}
    (hσ : σ q = q⁻¹) (hq : IsGenericQuantumParameter q) (hom : D.coweight om i = (1 : ℕ))
    (A : Type*) [CommSemiring A] [Algebra A K] :
    IsBarBasis D q A
      ((basisOfSubsingleton hq i hom).semilinearMap σ (basisOfSubsingleton hq i hom))
      (basisOfSubsingleton hq i hom) := by
  have hact := smul_basisOfSubsingleton_one hq hom
  set b := basisOfSubsingleton hq i hom with hb
  have hw0 : b 0 ∈ weightSpace D q (IrreducibleIntegrable D q om) om := by simp [hb]
  have hmem (n : Fin 2) : b n ∈ span A (Set.range b) := subset_span ⟨n, rfl⟩
  have key {j : ι} {x : QuantizedEnvelopingAlgebra D q} {n : Fin 2}
      (hx : x • b n ∈ span A (Set.range b)) (hx2 : x • x • b n = 0) (m : ℕ) :
      quantumDividedPower (q ^ D.symmetrizer j) x m • b n ∈ span A (Set.range b) := by
    match m with
    | 0 => simpa using hmem n
    | 1 => rwa [quantumDividedPower_one (hq.pow (D.symmetrizer_pos j)).sub_inv_ne_zero]
    | m + 2 =>
      rw [quantumDividedPower_smul_eq_zero_of_le (N := 2) (by rwa [pow_two, mul_smul]) (by omega)]
      exact zero_mem _
  have hψ (n : Fin 2) : b.semilinearMap σ b (b n) = b n := b.semilinearMap_apply_self σ b n
  refine .of_basis hσ (fun n => ?_) (fun j m n => ?_) (fun j m n => ?_) (fun j n => ?_)
    (fun j n => ?_) hψ
  · fin_cases n
    · exact ⟨om, hw0⟩
    · exact ⟨om - D.root i, (hact i).2.1 ▸ f_smul_mem_weightSpace hw0 i⟩
  all_goals obtain ⟨he0, hf0, he1, hf1⟩ := hact j
  all_goals fin_cases n
  · exact key (by simp [he0]) (by simp [he0]) m
  · exact key (by simpa [he1] using hmem 0) (by simp [he1, he0]) m
  · exact key (by simpa [hf0] using hmem 1) (by simp [hf0, hf1]) m
  · exact key (by simp [hf1]) (by simp [hf1]) m
  · simp [he0]
  · simp [he1]
  · simp [hf0]
  · simp [hf1]

/-- **The vector representation in rank one is a based module.** Suppose that the datum has one
simple root `i`, that `q` is generic, that `⟨ω, hᵢ⟩ = 1` and `σ q = q⁻¹`, and that `K` is the
fraction field of the local ring `O`. Then `V(ω)` with the basis `u, Fᵢ u`, where `u` is the
highest vector, and the `σ`-semilinear map fixing this basis is a based module, over every
coefficient semiring `A`. -/
theorem isBasedModule_basisOfSubsingleton_one [Subsingleton ι] {i : ι} {om : X} {σ : K →+* K}
    (hσ : σ q = q⁻¹) (hq : IsGenericQuantumParameter q) (hom : D.coweight om i = (1 : ℕ))
    (A O : Type*) [CommSemiring A] [Algebra A K] [CommRing O] [IsLocalRing O] [Algebra O K]
    [IsFractionRing O K] :
    IsBasedModule ((isIntegrable_irreducibleIntegrable (D := D) (lam := om) hq).isIntegrableAlong
        Set.univ) (fun j _ => hq.pow (D.symmetrizer_pos j)) A O
      ((basisOfSubsingleton hq i hom).semilinearMap σ (basisOfSubsingleton hq i hom))
      (basisOfSubsingleton hq i hom) := by
  have hbar := isBarBasis_basisOfSubsingleton_one hσ hq hom A
  refine ⟨hbar, ?_⟩
  obtain ⟨he0, hf0, -, -⟩ := smul_basisOfSubsingleton_one hq hom i
  set b := basisOfSubsingleton hq i hom with hb
  have hw0 : b 0 ∈ weightSpace D q (IrreducibleIntegrable D q om) om := by simp [hb]
  have hg := hq.pow (D.symmetrizer_pos i)
  have hM := ((isIntegrable_irreducibleIntegrable (D := D) (lam := om) hq).isIntegrableAlong
    Set.univ).mono (Set.subset_univ {i})
  have hp : D.pairing om (D.coroot i) = 1 := by rw [← D.coweight_def, hom, Nat.cast_one]
  -- The basis is the string `Fᵢ^(n) u` of length one.
  refine b.isCrystalBasis_of_isOperatorString (l := 1)
    (v := fun n => quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • b 0) (fun j => ?_)
    (fun n => ?_) hbar.exists_mem_weightSpace
  · obtain ⟨j, hj⟩ := j
    obtain rfl := Subsingleton.elim i j
    exact {
      left_apply n _ := lusztigF_quantumDividedPower_smul hM hg he0 n
      right_apply_succ n hn := lusztigE_quantumDividedPower_succ_smul hM hg hw0 he0 (by omega)
      right_apply_zero := by simpa using lusztigE_eq_zero_of_e_smul_eq_zero hM hg he0
      eq_zero n hn := quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero i hg hw0 he0
        (hM.exists_pow_f_smul_eq_zero rfl _) (by omega) _ }
  · fin_cases n
    · simp
    · simp [quantumDividedPower_one hg.sub_inv_ne_zero, hf0]

end TauCeti.QuantizedEnvelopingAlgebra
