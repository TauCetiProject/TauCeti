/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.RankTwo
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.BraidOperator.Intertwining

import TauCeti.QuantumGroups.QuantumInteger.Injective

/-!
# The braid relations of Lusztig's operators on integrable modules

Let every `qₖ` be generic, let `M` be a module over `U = QuantizedEnvelopingAlgebra D q` integrable
along `i` and `j`, and let `mᵢⱼ = D.coxeterMatrix i j`. This file proves that Lusztig's operators on
`M` satisfy the braid relation `Tᵢ Tⱼ Tᵢ ⋯ = Tⱼ Tᵢ Tⱼ ⋯`, with `mᵢⱼ` factors on each side. When
`sᵢ sⱼ` has infinite order, `mᵢⱼ = 0` and there is nothing to prove.

The two words are `T_y P` and `P Tᵢ` for one word `P`, and the word `P` in the braid automorphisms
of `U` sends `Eᵢ, Fᵢ` to `E_y, F_y` with `dᵢ = d_y` (`exists_braidWord_eq_append_and_eq_cons`). Let
`Eᵢ u = 0` and `Eᵢ Fᵢ u = [l] u`, as for a highest vector of an `i`-string of length `l + 1`. Since
`P` on `M` intertwines with `P` on `U`, the vector `P u` has the same two properties for `y`. They
determine `T_y` on the vectors `F_y^(n) P u`, since `[l]` determines `l`. So `P Tᵢ = T_y P`. No
complete reducibility is used.

## Main results

* In the namespace `TauCeti.QuantizedEnvelopingAlgebra`,
  `moduleBraidOperator_quantumDividedPower_f_smul_of_e_smul_f_smul`:
  the string formula for `T_y` on vectors that need not be weight vectors.
* `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator_apply_of_intertwines`: `T_y Θ = Θ Tᵢ` for
  a linear map `Θ` between integrable modules that intertwines `Eᵢ, Fᵢ` with `E_y, F_y`, if
  `dᵢ = d_y`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrableAlong.prod_map_braidWord_eq`: the braid relation
  for `i, j` on a module integrable along `i` and `j`, for generic `qₖ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.isLiftable_moduleBraidOperator`: on an integrable
  module, all the braid relations of `D.coxeterMatrix` hold, for generic `qₖ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 39.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 8.
-/

public section

open CoxeterSystem (braidWord)

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- The string formula for `T_y` on vectors that need not be weight vectors: if `E_y w = 0` and
`E_y F_y w = [n + m] w`, then `T_y (F_y^(n) w) = (-1)^m q_y^(m(n + 1)) F_y^(m) w`, for generic `q_y`
and `M` integrable along `y`. -/
theorem moduleBraidOperator_quantumDividedPower_f_smul_of_e_smul_f_smul {y : ι}
    (hy : IsIntegrableAlong D q M {y}) (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer y))
    {w : M} {n m : ℕ} (he : e D q y • w = 0)
    (hef : e D q y • f D q y • w = quantumInteger (q ^ D.symmetrizer y) (n + m : ℕ) • w) :
    moduleBraidOperator D q M y hy hgen
        (quantumDividedPower (q ^ D.symmetrizer y) (f D q y) n • w) =
      ((-1) ^ m * (q ^ D.symmetrizer y) ^ (m * (n + 1))) •
        quantumDividedPower (q ^ D.symmetrizer y) (f D q y) m • w := by
  classical
  have hw : w ∈ ⨆ mu, weightSpace D q M mu := by
    rw [isTypeOneWeightModule_iff.mp hy.isTypeOneWeightModule]
    exact Submodule.mem_top
  obtain ⟨x, hx⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ _).mp hw
  rw [DFinsupp.sum] at hx
  have hind := iSupIndep_weightSpace (D := D) (M := M) hgen.of_pow
  -- The weight components of `w` have the same two properties.
  have hex (mu : X) (hmu : mu ∈ x.support) : e D q y • (x mu : M) = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (hind.comp (add_left_injective (D.root y))) x.support (fun mu => e D q y • (x mu : M))
      (fun mu _ => e_smul_mem_weightSpace (x mu).property y)
      (by rw [← Finset.smul_sum, hx, he]) mu hmu
  have hstring (mu : X) (hmu : mu ∈ x.support) : e D q y • f D q y • (x mu : M) =
      quantumInteger (q ^ D.symmetrizer y) (D.pairing mu (D.coroot y)) • (x mu : M) := by
    simpa [quantumInteger_one hgen.sub_inv_ne_zero] using
      e_smul_f_pow_succ_smul_of_e_smul_eq_zero y (x mu).property (hex mu hmu) 0
  have hint (mu : X) (hmu : mu ∈ x.support) : e D q y • f D q y • (x mu : M) =
      quantumInteger (q ^ D.symmetrizer y) (n + m : ℕ) • (x mu : M) :=
    (iSupIndep_iff_finsetSum_eq_imp_eq _).mp hind x.support
      (fun mu => e D q y • f D q y • (x mu : M)) (fun mu => quantumInteger _ _ • (x mu : M))
      (fun mu hmu => ⟨by rw [hstring mu hmu]; exact Submodule.smul_mem _ _ (x mu).property,
        Submodule.smul_mem _ _ (x mu).property⟩)
      (by simp only [← Finset.smul_sum, hx, hef]) mu hmu
  -- So all of them have the weight `n + m` for `h_y`, and the string formula applies to each.
  have hpair (mu : X) (hmu : mu ∈ x.support) : D.pairing mu (D.coroot y) = n + m := by
    have hx0 : (x mu : M) ≠ 0 := by simpa using hmu
    have h0 : 0 ≤ D.pairing mu (D.coroot y) := not_lt.mp fun h =>
      hx0 (eq_zero_of_e_smul_eq_zero_of_pairing_neg y hgen (x mu).property (hex mu hmu)
        (hy.exists_pow_f_smul_eq_zero (Set.mem_singleton y) _) h)
    obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le h0
    have h := smul_left_injective K hx0 ((hstring mu hmu).symm.trans (hint mu hmu))
    rw [hl] at h ⊢
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) (hgen.quantumInteger_natCast_injective h)
  rw [← hx]
  simp only [Finset.smul_sum, map_sum]
  exact Finset.sum_congr rfl fun mu hmu =>
    moduleBraidOperator_quantumDividedPower_f_smul hy hgen (x mu).property (hex mu hmu)
      (hpair mu hmu)

/-- **Conjugation of Lusztig's operators by an intertwiner.** Let `M` be integrable along `i` and
`N` integrable along `y`, with `dᵢ = d_y` and `qᵢ = q_y` generic. If `Θ : M → N` is a linear map
with `Θ(Eᵢ m) = E_y Θ(m)` and `Θ(Fᵢ m) = F_y Θ(m)`, then `T_y Θ = Θ Tᵢ`. Nothing is assumed on how
`Θ` moves the weights. -/
theorem moduleBraidOperator_apply_of_intertwines {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N]
    [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N] {i y : ι}
    (hi : IsIntegrableAlong D q M {i}) (hy : IsIntegrableAlong D q N {y})
    (hgi : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hgy : IsGenericQuantumParameter (q ^ D.symmetrizer y)) {Θ : M →ₗ[K] N}
    (he : ∀ m, Θ (e D q i • m) = e D q y • Θ m) (hf : ∀ m, Θ (f D q i • m) = f D q y • Θ m)
    (hd : D.symmetrizer i = D.symmetrizer y) (m : M) :
    moduleBraidOperator D q N y hy hgy (Θ m) = Θ (moduleBraidOperator D q M i hi hgi m) := by
  have hpow (n : ℕ) (v : M) : Θ (f D q i ^ n • v) = f D q y ^ n • Θ v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, hf, ih, pow_succ', mul_smul]
  have hdiv (n : ℕ) (v : M) :
      Θ (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • v) =
        quantumDividedPower (q ^ D.symmetrizer y) (f D q y) n • Θ v := by
    rw [quantumDividedPower_def, quantumDividedPower_def, smul_assoc, map_smul, hpow, smul_assoc,
      hd]
  suffices h : (moduleBraidOperator D q N y hy hgy).toLinearMap ∘ₗ Θ =
      Θ ∘ₗ (moduleBraidOperator D q M i hi hgi).toLinearMap from LinearMap.congr_fun h m
  refine hi.linearMap_ext hgi fun lam u n m hu hu0 hnm => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [moduleBraidOperator_quantumDividedPower_f_smul hi hgi hu hu0 hnm, hdiv,
    LinearMap.map_smul, hdiv,
    moduleBraidOperator_quantumDividedPower_f_smul_of_e_smul_f_smul hy hgy (m := m)
      (by rw [← he, hu0, map_zero]) ?_, hd]
  have h := e_smul_f_pow_succ_smul_of_e_smul_eq_zero i hu hu0 0
  simp only [zero_add, pow_one, pow_zero, one_smul, Nat.cast_zero, sub_zero, hnm,
    quantumInteger_one hgi.sub_inv_ne_zero, one_mul] at h
  rw [← hf, ← he, h, LinearMap.map_smul, hd, Nat.cast_add]

section Word

variable {T : ι → M ≃ₗ[K] M} {w : List ι}
  (hT : ∀ i ∈ w, ∃ hM : IsIntegrableAlong D q M {i}, T i = moduleBraidOperator D q M i hM (hgen i))

include hT

/-- A word in Lusztig's operators on `M` intertwines with the same word in the braid automorphisms
of `U`, for every `qₖ` generic and `M` integrable along the letters of the word. -/
theorem list_prod_map_moduleBraidOperator_smul (u : QuantizedEnvelopingAlgebra D q) (m : M) :
    (w.map T).prod (u • m) = (w.map (braidOperator hgen)).prod u • (w.map T).prod m := by
  induction w with
  | nil => simp
  | cons i w ih =>
    obtain ⟨hM, hi⟩ := hT i List.mem_cons_self
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, AlgEquiv.mul_apply]
    rw [ih fun k hk => hT k (List.mem_cons_of_mem i hk), hi, moduleBraidOperator_smul]

/-- **Conjugation of Lusztig's operators.** If a word `w` in the braid automorphisms of `U` sends
`Eᵢ, Fᵢ` to `E_y, F_y`, and `dᵢ = d_y`, then `T_y w = w Tᵢ` on `M`, for every `qₖ` generic and `M`
integrable along `i`, `y` and the letters of `w`. -/
theorem moduleBraidOperator_list_prod_map {i y : ι} (hi : IsIntegrableAlong D q M {i})
    (hy : IsIntegrableAlong D q M {y})
    (he : (w.map (braidOperator hgen)).prod (e D q i) = e D q y)
    (hf : (w.map (braidOperator hgen)).prod (f D q i) = f D q y)
    (hd : D.symmetrizer i = D.symmetrizer y) (m : M) :
    moduleBraidOperator D q M y hy (hgen y) ((w.map T).prod m) =
      (w.map T).prod (moduleBraidOperator D q M i hi (hgen i) m) := by
  have h := list_prod_map_moduleBraidOperator_smul hgen hT
  exact moduleBraidOperator_apply_of_intertwines hi hy (hgen i) (hgen y)
    (Θ := ((w.map T).prod).toLinearMap)
    (fun m => by rw [LinearEquiv.coe_toLinearMap, h, he])
    (fun m => by rw [LinearEquiv.coe_toLinearMap, h, hf]) hd m

end Word

/-- **The braid relation for Lusztig's operators on modules**: if every `qₖ` is generic and `M` is
integrable along `i` and `j`, the two alternating words of length `mᵢⱼ` in `Tᵢ` and `Tⱼ` are equal
on `M`. If `sᵢ sⱼ` has infinite order, then `mᵢⱼ = 0`, both words are empty and the statement is
trivial. -/
theorem IsIntegrableAlong.prod_map_braidWord_eq {i j : ι} (hM : IsIntegrableAlong D q M {i, j})
    {T : ι → M ≃ₗ[K] M}
    (hi : T i = moduleBraidOperator D q M i (hM.mono (by simp)) (hgen i))
    (hj : T j = moduleBraidOperator D q M j (hM.mono (by simp)) (hgen j)) :
    ((braidWord D.coxeterMatrix i j).map T).prod =
      ((braidWord D.coxeterMatrix j i).map T).prod := by
  by_cases hm : D.coxeterMatrix i j = 0
  · simp only [braidWord, hm, D.coxeterMatrix.symmetric j i]
    rfl
  obtain ⟨P, y, hP, hP', he, hf, -, hd⟩ := exists_braidWord_eq_append_and_eq_cons hgen hm
  have hT (k : ι) (hmem : k ∈ y :: P) : ∃ h : IsIntegrableAlong D q M {k},
      T k = moduleBraidOperator D q M k h (hgen k) := by
    rw [← hP'] at hmem
    rcases eq_or_eq_of_mem_alternatingWord hmem with rfl | rfl
    · exact ⟨_, hi⟩
    · exact ⟨_, hj⟩
  obtain ⟨hy, hTy⟩ := hT y List.mem_cons_self
  rw [hP, hP']
  refine LinearEquiv.ext fun m => ?_
  simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons, List.prod_append,
    List.prod_nil, mul_one, mul_apply_eq_comp]
  rw [hTy, hi]
  exact moduleBraidOperator_list_prod_map hgen (fun k hk => hT k (List.mem_cons_of_mem y hk))
    _ hy he hf hd m

/-- **Lusztig's operators on an integrable module satisfy the braid relations** of
`D.coxeterMatrix`, if every `qₖ` is generic. -/
theorem IsIntegrable.isLiftable_moduleBraidOperator (hM : IsIntegrable D q M) :
    ArtinGroup.IsLiftable D.coxeterMatrix
      fun i => moduleBraidOperator D q M i (hM.isIntegrableAlong {i}) (hgen i) :=
  (ArtinGroup.isLiftable_iff _ _).mpr fun i j =>
    IsIntegrableAlong.prod_map_braidWord_eq hgen (hM.isIntegrableAlong {i, j}) rfl rfl

end TauCeti.QuantizedEnvelopingAlgebra
