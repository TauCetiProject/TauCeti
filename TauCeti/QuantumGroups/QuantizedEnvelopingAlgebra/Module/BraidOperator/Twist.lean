/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.RepresentationTheory.CoeffTwist
import TauCeti.Algebra.Algebra.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.DividedPower
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.LocallyNilpotent
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString

/-!
# Twisting a module by a braid operator

Let `U = QuantizedEnvelopingAlgebra D q` with every `qᵢ` generic, and let `Tᵢ` be Lusztig's braid
operator (`braidOperator`). The twist of a `U`-module `M` by `Tᵢ` is the same vector space with
`u ∈ U` acting as `Tᵢ(u)`. Its weight space of weight `μ` is `M_(sᵢμ)`.

If `m` is a vector of weight `λ` killed by every `Eₖ` on which every `Fₖ` acts nilpotently, and
`n = ⟨λ, hᵢ⟩`, then `Fᵢ^(n) m` is a vector of weight `λ` of the twist which is again killed by every
`Eₖ`, and on which every `Fₖ` acts nilpotently. For `λ` dominant this gives an operator on the
highest-weight module `V(λ)` (`IrreducibleIntegrable D q λ`) with highest vector `u_λ`,

`t(u u_λ) = Tᵢ(u) Fᵢ^(n) u_λ`,

which is semilinear along `Tᵢ` and maps `V(λ)_μ` onto `V(λ)_(sᵢμ)`. Composing these operators along
a word `w` shows that, for generic `q`, `V(λ)_(wλ)` is spanned by the image of `u_λ`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.BraidTwist hgen i M`: the twist of `M` by `Tᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.braidTwist hgen i M`: the identity map from `M` to its twist.
* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.braidMap`: the operator `t` on `V(λ)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.braidTwist_mem_weightSpace_iff`: the weights of the twist.
* `TauCeti.QuantizedEnvelopingAlgebra.braidTwist_quantumDividedPower_f_smul_mem_weightSpace`,
  `e_smul_braidTwist_quantumDividedPower_f_smul`,
  `exists_f_pow_smul_braidTwist_quantumDividedPower_f_smul_eq_zero`: `Fᵢ^(n) m` is a highest-weight
  vector of the twist.
* In the namespace `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable`:
  * `braidMap_smul`, `map_list_prod_map_braidMap_weightSpace`: `t` is semilinear, and the action of
    a word on the weight spaces.
  * `weightSpace_list_prod_reflection_eq_span`: for generic `q`, each extremal weight space is
    spanned by the image of `u_λ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 37 and 39.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 8.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

/-- The module `M` with `U` acting through the braid operator `Tᵢ`. -/
def BraidTwist (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) (i : ι)
    (M : Type*) : Type _ := CoeffTwist (braidOperator hgen i).symm.toRingEquiv M

variable (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) (i : ι)
  (M : Type*) [AddCommGroup M] [Module (QuantizedEnvelopingAlgebra D q) M]

noncomputable instance : AddCommGroup (BraidTwist hgen i M) :=
  inferInstanceAs (AddCommGroup (CoeffTwist (braidOperator hgen i).symm.toRingEquiv M))

@[no_expose]
noncomputable instance : Module (QuantizedEnvelopingAlgebra D q) (BraidTwist hgen i M) :=
  inferInstanceAs (Module _ (CoeffTwist (braidOperator hgen i).symm.toRingEquiv M))

variable [Module K M]

noncomputable instance : Module K (BraidTwist hgen i M) :=
  inferInstanceAs (Module K (CoeffTwist (braidOperator hgen i).symm.toRingEquiv M))

/-- The identity map from `M` to its twist by `Tᵢ`. -/
noncomputable def braidTwist : M ≃ₗ[K] BraidTwist hgen i M :=
  CoeffTwist.ofLinearEquiv (braidOperator hgen i).symm M

variable {M}

/-- An element `u` acts on the twist by `Tᵢ` as `Tᵢ(u)` acts on `M`. -/
@[simp]
theorem smul_braidTwist (u : QuantizedEnvelopingAlgebra D q) (m : M) :
    u • braidTwist hgen i M m = braidTwist hgen i M (braidOperator hgen i u • m) :=
  CoeffTwist.smul_ofLinearEquiv _ u m

@[simp]
theorem braidTwist_symm_smul (u : QuantizedEnvelopingAlgebra D q) (x : BraidTwist hgen i M) :
    (braidTwist hgen i M).symm (u • x) =
      braidOperator hgen i u • (braidTwist hgen i M).symm x :=
  CoeffTwist.ofLinearEquiv_symm_smul _ u x

variable [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

instance : IsScalarTower K (QuantizedEnvelopingAlgebra D q) (BraidTwist hgen i M) :=
  inferInstanceAs (IsScalarTower K _ (CoeffTwist (braidOperator hgen i).symm.toRingEquiv M))

/-- A vector has weight `μ` in the twist by `Tᵢ` exactly when it has weight `sᵢμ` in `M`. -/
@[simp high]
theorem braidTwist_mem_weightSpace_iff {mu : X} {m : M} :
    braidTwist hgen i M m ∈ weightSpace D q (BraidTwist hgen i M) mu ↔
      m ∈ weightSpace D q M (D.reflection i mu) := by
  simp only [mem_weightSpace, smul_braidTwist, braidOperator_k, ← LinearEquiv.map_smul,
    (braidTwist hgen i M).injective.eq_iff, D.pairing_reflection]
  refine ⟨fun h y => ?_, fun h y => ?_⟩
  · simpa using h (D.coreflection i y)
  · simpa using h (D.coreflection i y)

/-! ### Highest vectors of the twist -/

section HighestVector

variable {i} {lam : X} {m : M} {n : ℕ}

omit [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
/-- A power of `Tᵢ(Fᵢ) = -Kᵢ⁻¹Eᵢ` kills `m` if the same power of `Eᵢ` does. -/
private theorem braidOperator_f_self_pow_smul_eq_zero (h : e D q i ^ n • m = 0) :
    braidOperator hgen i (f D q i ^ n) • m = 0 := by
  have hcomm : e D q i * simpleKInv D q i =
      (q ^ D.symmetrizer i) ^ 2 • (simpleKInv D q i * e D q i) := by
    rw [e_mul_simpleKInv, D.cartan_apply_self, zpow_two, ← pow_two]
  rw [map_pow, braidOperator_f_self, neg_pow, mul_pow_of_mul_eq_sq_smul_mul hcomm n,
    ← smul_mul_assoc, mul_smul, mul_smul, h, smul_zero, smul_zero]

/-- If `m` has weight `λ` and `n = ⟨λ, hᵢ⟩`, then `Fᵢ^(n) m` has weight `λ` in the twist of `M` by
`Tᵢ`. -/
theorem braidTwist_quantumDividedPower_f_smul_mem_weightSpace
    (hm : m ∈ weightSpace D q M lam) (hn : D.coweight lam i = n) :
    braidTwist hgen i M (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • m) ∈
      weightSpace D q (BraidTwist hgen i M) lam := by
  rw [braidTwist_mem_weightSpace_iff, D.reflection_apply, ← D.coweight_def, hn, natCast_zsmul]
  exact quantumDividedPower_f_smul_mem_weightSpace hm i n _

/-- If `Fᵢⁿ⁺¹ m = 0`, then `Fᵢ^(r) Fᵢ^(n) m = 0` for `r > 0`. -/
private theorem quantumDividedPower_f_smul_smul_eq_zero (hF : f D q i ^ (n + 1) • m = 0) {r : ℕ}
    (hr : r ≠ 0) (d d' : K) :
    quantumDividedPower d (f D q i) r • quantumDividedPower d' (f D q i) n • m = 0 := by
  refine quantumDividedPower_smul_eq_zero_of_le (N := 1) ?_ (by omega) d
  rw [pow_one, quantumDividedPower_def, smul_assoc, smul_comm, ← mul_smul, ← pow_succ', hF,
    smul_zero]

/-- If `m` is a weight vector killed by `Eᵢ` and `Eₖ`, and `Fᵢⁿ⁺¹ m = 0`, then `Eₖ` kills
the vector `Fᵢ^(n) m` of the twist by `Tᵢ`. -/
theorem e_smul_braidTwist_quantumDividedPower_f_smul
    (hm : m ∈ weightSpace D q M lam) (hei : e D q i • m = 0)
    (hF : f D q i ^ (n + 1) • m = 0) {k : ι} (hek : e D q k • m = 0) :
    e D q k • braidTwist hgen i M
      (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • m) = 0 := by
  rw [smul_braidTwist, LinearEquiv.map_eq_zero_iff]
  rcases eq_or_ne i k with rfl | hik
  · rw [braidOperator_e_self, neg_smul, mul_smul,
      simpleK_smul_of_mem_weightSpace (quantumDividedPower_f_smul_mem_weightSpace hm i n _),
      smul_comm]
    have h := quantumDividedPower_f_smul_smul_eq_zero hF one_ne_zero (q ^ D.symmetrizer i)
      (q ^ D.symmetrizer i)
    rw [quantumDividedPower_one (hgen i).sub_inv_ne_zero] at h
    rw [h, smul_zero, neg_zero]
  · -- `Eₖ Eᵢ^r Fᵢ^n m` is a multiple of `Eₖ Fᵢ^(n-r) m = Fᵢ^(n-r) Eₖ m`.
    have key (r : ℕ) : e D q k • e D q i ^ r • f D q i ^ n • m = 0 := by
      rcases lt_or_ge n r with h | h
      · rw [e_pow_smul_f_pow_smul_eq_zero i hei h, smul_zero]
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' h
        rw [e_pow_smul_f_pow_add_smul i hm hei, smul_comm, ← mul_smul,
          ((commute_e_f D q (Ne.symm hik)).pow_right b).eq, mul_smul, hek, smul_zero, smul_zero]
    have h1 : e D q k = quantumDividedPower (q ^ D.symmetrizer k) (e D q k) 1 := by
      rw [quantumDividedPower_one (hgen k).sub_inv_ne_zero]
    rw [h1, braidOperator_quantumDividedPower_e_of_ne hgen hik, ← h1, Finset.sum_smul]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [quantumDividedPower_def, smul_assoc, mul_smul, smul_comm (e D q _) (_ : K),
      smul_comm (e D q i ^ _) (_ : K), key, smul_zero]

/-- If `Eᵢ` kills `m`, `Fₖ` acts nilpotently on `m` and `Fᵢⁿ⁺¹ m = 0`, then `Fₖ` acts
nilpotently on the vector `Fᵢ^(n) m` of the twist by `Tᵢ`. -/
theorem exists_f_pow_smul_braidTwist_quantumDividedPower_f_smul_eq_zero
    (he : e D q i • m = 0) (hF : f D q i ^ (n + 1) • m = 0)
    {k : ι} (hnil : ∃ N : ℕ, f D q k ^ N • m = 0) :
    ∃ N : ℕ, f D q k ^ N • braidTwist hgen i M
      (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • m) = 0 := by
  simp only [smul_braidTwist, LinearEquiv.map_eq_zero_iff]
  rcases eq_or_ne i k with rfl | hik
  · refine ⟨n + 1, braidOperator_f_self_pow_smul_eq_zero hgen ?_⟩
    rw [quantumDividedPower_def, smul_assoc, smul_comm, e_pow_smul_f_pow_smul_eq_zero i he
      n.lt_succ_self, smul_zero]
  · obtain ⟨N, hN⟩ := exists_f_pow_smul_smul_eq_zero
      (fun j _ => quantumFactorial_ne_zero (hgen k) _)
      (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n) hnil
    refine ⟨N, ?_⟩
    have h1 := (quantumFactorial_smul_quantumDividedPower (quantumFactorial_ne_zero (hgen k) N)
      (f D q k)).symm
    rw [h1, map_smul, braidOperator_quantumDividedPower_f_of_ne hgen hik, smul_assoc,
      Finset.sum_smul, Finset.sum_eq_zero, smul_zero]
    intro r _
    rw [smul_assoc, mul_smul (_ * _), mul_smul (quantumDividedPower _ _ _)]
    -- only the last term has no divided power of `Fᵢ` on the right
    rcases eq_or_ne ((-D.cartan i k).toNat * N - r) 0 with h0 | h0
    · rw [h0, quantumDividedPower_zero, one_smul, quantumDividedPower_def (q ^ D.symmetrizer k),
        smul_assoc, hN, smul_zero, smul_zero, smul_zero]
    · rw [quantumDividedPower_f_smul_smul_eq_zero hF h0, smul_zero, smul_zero, smul_zero]

end HighestVector

/-! ### The operators on `V(λ)` -/

namespace IrreducibleIntegrable

variable {lam : X} (hlam : D.IsDominant lam)

local notation "V" => IrreducibleIntegrable D q lam

/-- The operator `t` on `V(λ)`, for `λ` dominant, with `t(u u_λ) = Tᵢ(u) Fᵢ^(n) u_λ`, where
`n = ⟨λ, hᵢ⟩`. It exists because `Fᵢ^(n) u_λ` is a highest vector of weight `λ` in the twist of
`V(λ)` by `Tᵢ`. -/
noncomputable def braidMap : V →ₗ[K] V :=
  let x := quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (D.coweight lam i).toNat •
    highestVector D q lam
  have hn : D.coweight lam i = ((D.coweight lam i).toNat : ℤ) :=
    (Int.toNat_of_nonneg (D.isDominant_iff.mp hlam i)).symm
  have hF := f_pow_toNat_succ_smul_highestVector_eq_zero (D := D) (q := q) (lam := lam) i
  have hx : braidTwist hgen i V x ∈ weightSpace D q (BraidTwist hgen i V) lam :=
    braidTwist_quantumDividedPower_f_smul_mem_weightSpace hgen highestVector_mem_weightSpace hn
  have he (k : ι) := e_smul_braidTwist_quantumDividedPower_f_smul hgen
    highestVector_mem_weightSpace (e_smul_highestVector i) hF (e_smul_highestVector k)
  (braidTwist hgen i V).symm.toLinearMap ∘ₗ
    (lift (braidTwist hgen i V x) (mem_weightSpace.mp hx) he fun k =>
      f_pow_toNat_succ_smul_eq_zero_of_e_smul_eq_zero k (hgen k) hx (he k)
        (exists_f_pow_smul_braidTwist_quantumDividedPower_f_smul_eq_zero hgen
          (e_smul_highestVector i) hF
          ⟨_, f_pow_toNat_succ_smul_highestVector_eq_zero k⟩)).restrictScalars K

@[simp]
theorem braidMap_highestVector : braidMap hgen i hlam (highestVector D q lam) =
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (D.coweight lam i).toNat •
      highestVector D q lam := by
  simp [braidMap]

/-- `t(u m) = Tᵢ(u) t(m)`. -/
@[simp]
theorem braidMap_smul (u : QuantizedEnvelopingAlgebra D q) (m : V) :
    braidMap hgen i hlam (u • m) = braidOperator hgen i u • braidMap hgen i hlam m := by
  simp [braidMap]

/-- The operator `t` on `V(λ)` is surjective. -/
theorem braidMap_surjective : Function.Surjective (braidMap hgen i hlam : V → V) := by
  intro m
  let n := (D.coweight lam i).toNat
  have hn : D.pairing lam (D.coroot i) = (n : ℤ) := by
    rw [← D.coweight_def, Int.toNat_of_nonneg (D.isDominant_iff.mp hlam i)]
  -- The raising divided power takes the bottom of the rank-one string back to its top.
  have htop : quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n •
      braidMap hgen i hlam (highestVector D q lam) = highestVector D q lam := by
    rw [braidMap_highestVector]
    simpa only [Nat.sub_zero, quantumDividedPower_zero, one_smul] using
      quantumDividedPower_e_sub_smul_quantumDividedPower_f_smul i highestVector_mem_weightSpace
        (e_smul_highestVector i) hn (quantumFactorial_ne_zero (hgen i) n) (Nat.zero_le n)
  obtain ⟨u, rfl⟩ := exists_smul_highestVector_eq m
  refine ⟨(braidOperator hgen i).symm
    (u * quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n) • highestVector D q lam, ?_⟩
  simp only [braidMap_smul, AlgEquiv.apply_symm_apply, mul_smul, htop]

/-- `t` maps `V(λ)_μ` into `V(λ)_(sᵢμ)`. -/
theorem braidMap_mem_weightSpace {mu : X} {m : V} (hm : m ∈ weightSpace D q V mu) :
    braidMap hgen i hlam m ∈ weightSpace D q V (D.reflection i mu) := by
  refine mem_weightSpace.mpr fun y => ?_
  have h := congrArg (braidMap hgen i hlam) (mem_weightSpace.mp hm (D.coreflection i y))
  rwa [braidMap_smul, map_smul, braidOperator_k, D.coreflection_coreflection,
    ← D.pairing_reflection] at h

/-! ### Words -/

variable (w : List ι)

/-- A word in the operators `t` is semilinear along the same word in the braid operators. -/
@[simp]
theorem list_prod_map_braidMap_smul (u : QuantizedEnvelopingAlgebra D q) (m : V) :
    (w.map fun i => braidMap hgen i hlam).prod (u • m) =
      (w.map (braidOperator hgen)).prod u • (w.map fun i => braidMap hgen i hlam).prod m := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih, braidMap_smul]

/-- A word in the operators `t` is surjective. -/
theorem list_prod_map_braidMap_surjective :
    Function.Surjective ((w.map fun i => braidMap hgen i hlam).prod : V →ₗ[K] V) := by
  induction w with
  | nil => exact Function.surjective_id
  | cons i w ih => simpa using (braidMap_surjective hgen i hlam).comp ih

/-- A word in the operators `t` maps `V(λ)_μ` into `V(λ)_(wμ)`. -/
theorem list_prod_map_braidMap_mem_weightSpace {mu : X} {m : V} (hm : m ∈ weightSpace D q V mu) :
    (w.map fun i => braidMap hgen i hlam).prod m ∈
      weightSpace D q V ((w.map D.reflection).prod mu) := by
  induction w with
  | nil => simpa using hm
  | cons i w ih => simpa using braidMap_mem_weightSpace hgen i hlam ih

/-- A word in the operators `t` maps `V(λ)_μ` onto `V(λ)_(wμ)`, for generic `q`. -/
theorem map_list_prod_map_braidMap_weightSpace (hq : IsGenericQuantumParameter q) (mu : X) :
    (weightSpace D q V mu).map (w.map fun i => braidMap hgen i hlam).prod =
      weightSpace D q V ((w.map D.reflection).prod mu) := by
  set P := (w.map fun i => braidMap hgen i hlam).prod
  set s := (w.map D.reflection).prod
  have hle (nu : X) {m : V} (hm : m ∈ weightSpace D q V nu) : P m ∈ weightSpace D q V (s nu) :=
    list_prod_map_braidMap_mem_weightSpace hgen hlam w hm
  have htop := isTypeOneWeightModule_iff.mp
    (isTypeOneWeightModule_irreducibleIntegrable (D := D) (q := q) (lam := lam))
  have h := eq_weightSpace_of_iSup_eq_top (D := D) hq
    (G := fun nu => (weightSpace D q V (s.symm nu)).map P) ?_ ?_
  · simpa using congrFun h (s mu)
  · rw [← Submodule.map_iSup, s.symm.surjective.iSup_comp (weightSpace D q V),
      htop, Submodule.map_top, LinearMap.range_eq_top]
    exact list_prod_map_braidMap_surjective hgen hlam w
  · rintro nu y _ ⟨m, hm, rfl⟩
    simpa using mem_weightSpace.mp (hle _ hm) y

/-- For generic `q`, `V(λ)_(wλ)` is spanned by the image of `u_λ` under the word in the
operators `t`. -/
theorem weightSpace_list_prod_reflection_eq_span (hq : IsGenericQuantumParameter q) :
    weightSpace D q V ((w.map D.reflection).prod lam) =
      K ∙ (w.map fun i => braidMap hgen i hlam).prod (highestVector D q lam) := by
  rw [← map_list_prod_map_braidMap_weightSpace hgen hlam w hq,
    weightSpace_irreducibleIntegrable_self hq, Submodule.map_span, Set.image_singleton]

end IrreducibleIntegrable

end TauCeti.QuantizedEnvelopingAlgebra
