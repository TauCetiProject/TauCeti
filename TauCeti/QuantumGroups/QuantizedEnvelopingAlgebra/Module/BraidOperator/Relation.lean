/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.RankTwo
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.BraidOperator.Intertwining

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
determine `T_y` on the vectors `F_y^(n) P u`, since `[l]` determines `l`. So `P Tᵢ = T_y P`
(`moduleBraidOperator_apply_of_intertwines`). No complete reducibility is used.

## Main results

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
