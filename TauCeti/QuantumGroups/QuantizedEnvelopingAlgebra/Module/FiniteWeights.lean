/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight

/-!
# Weight modules with finitely many weights

Let `M` be a type-1 weight module over `U = QuantizedEnvelopingAlgebra D q`. If `M` has only
finitely many weights, then it lies in Kashiwara's category `O_int`: a word of length `l` in the
`Eᵢ` raises weights by a sum of `l` simple roots, the simple roots are linearly independent, so
sums of different lengths are different and a long enough word leaves the set of weights. The same
argument applies to words in the `Fᵢ`. In particular a finite-dimensional type-1 weight module lies
in `O_int` when `q` is generic, because its weight spaces are then independent.

The linear independence of the simple roots is part of `CartanDatum`. Without it the statement
fails: finite-dimensional evaluation modules of quantum affine algebras without the degree
operator are not in `O_int`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.inOint_of_finite`: a type-1 weight
  module with finitely many weights lies in `O_int`, for every `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.inOint`: for generic `q`, a
  finite-dimensional type-1 weight module lies in `O_int`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197.
-/

public section

namespace TauCeti

/-- The sums `μ + αᵢ₁ + ⋯ + αᵢₙ` leave a finite set of weights once `n` is large. -/
theorem CartanDatum.exists_forall_add_sum_map_root_notMem {ι X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] (D : CartanDatum ι X Y) {W : Set X} (hW : W.Finite) (μ : X) :
    ∃ l : ℕ, ∀ w : List ι, l ≤ w.length → μ + (w.map D.root).sum ∉ W := by
  let φ := Finsupp.linearCombination ℤ D.root
  let deg := Finsupp.linearCombination ℤ fun _ : ι => (1 : ℤ)
  have hφ : Function.Injective φ := D.linearIndependent_root
  let c (w : List ι) : ι →₀ ℤ := (w.map fun i => Finsupp.single i 1).sum
  have hc (w : List ι) : φ (c w) = (w.map D.root).sum := by
    simp [c, φ, map_list_sum, Function.comp_def]
  have hd (w : List ι) : deg (c w) = w.length := by
    simp [c, deg, map_list_sum, Function.comp_def]
  obtain ⟨b, hb⟩ := (hW.image fun ν => deg (Function.invFun φ (ν - μ))).bddAbove
  refine ⟨b.toNat + 1, fun w hl hmem => ?_⟩
  have h := hb ⟨_, hmem, rfl⟩
  dsimp only at h
  rw [add_sub_cancel_left, ← hc, Function.leftInverse_invFun hφ, hd] at h
  omega

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- An `E`-word raises weights by the sum of the corresponding simple roots:
`Eᵢ₁ ⋯ Eᵢₙ M_λ ⊆ M_(λ + (αᵢ₁ + ⋯ + αᵢₙ))`. -/
private theorem prod_e_smul_mem_weightSpace {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) (w : List ι) :
    (w.map (e D q)).prod • m ∈ weightSpace D q M (lam + (w.map D.root).sum) := by
  induction w with
  | nil => simpa using hm
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, mul_smul, List.sum_cons]
    rw [add_comm (D.root i), ← add_assoc]
    exact e_smul_mem_weightSpace ih i

/-- If every weight vector is killed by all long words in a family `x : ι → U`, then so is every
vector of a type-1 weight module. -/
private theorem IsTypeOneWeightModule.exists_forall_list_prod_smul_eq_zero
    (hM : IsTypeOneWeightModule D q M) (x : ι → QuantizedEnvelopingAlgebra D q)
    (hx : ∀ lam, ∀ m ∈ weightSpace D q M lam,
      ∃ l : ℕ, ∀ w : List ι, l ≤ w.length → (w.map x).prod • m = 0) (m : M) :
    ∃ l : ℕ, ∀ w : List ι, l ≤ w.length → (w.map x).prod • m = 0 := by
  have hm : m ∈ ⨆ lam, weightSpace D q M lam :=
    (isTypeOneWeightModule_iff.mp hM).symm ▸ Submodule.mem_top
  induction hm using Submodule.iSup_induction' with
  | mem lam m hm => exact hx lam m hm
  | zero => exact ⟨0, fun _ _ => smul_zero _⟩
  | add m n _ _ hm hn =>
    obtain ⟨l, hl⟩ := hm
    obtain ⟨l', hl'⟩ := hn
    exact ⟨max l l', fun w hw => by
      rw [smul_add, hl w (le_of_max_le_left hw), hl' w (le_of_max_le_right hw), add_zero]⟩

/-- **A type-1 weight module with finitely many weights lies in `O_int`**, for every `q`. -/
theorem IsTypeOneWeightModule.inOint_of_finite (hM : IsTypeOneWeightModule D q M)
    (hfin : {lam : X | weightSpace D q M lam ≠ ⊥}.Finite) : InOint D q M := by
  have he := hM.exists_forall_list_prod_smul_eq_zero (e D q) fun lam m hm => by
    obtain ⟨l, hl⟩ := D.exists_forall_add_sum_map_root_notMem hfin lam
    exact ⟨l, fun w hw => (Submodule.eq_bot_iff _).mp (not_not.mp (hl w hw)) _
      (prod_e_smul_mem_weightSpace hm w)⟩
  have hf := hM.exists_forall_list_prod_smul_eq_zero (f D q) fun lam m hm => by
    obtain ⟨l, hl⟩ := D.exists_forall_add_sum_map_root_notMem
      (hfin.preimage neg_injective.injOn) (-lam)
    refine ⟨l, fun w hw => (Submodule.eq_bot_iff _).mp (not_not.mp fun h => hl w hw ?_) _
      (list_prod_f_smul_mem_weightSpace hm w)⟩
    rwa [Set.mem_preimage, neg_add, neg_neg, ← sub_eq_add_neg]
  refine .mk (.mk hM (fun i m => ?_) fun i m => ?_) fun m => ?_
  · obtain ⟨l, hl⟩ := he m
    exact ⟨l, by simpa using hl (List.replicate l i) (by simp)⟩
  · obtain ⟨l, hl⟩ := hf m
    exact ⟨l, by simpa using hl (List.replicate l i) (by simp)⟩
  · obtain ⟨l, hl⟩ := he m
    exact ⟨l, fun w hw => hl w hw.ge⟩

/-- **A finite-dimensional type-1 weight module lies in `O_int`** when `q` is generic. -/
theorem IsTypeOneWeightModule.inOint [Module.Finite K M] (hq : IsGenericQuantumParameter q)
    (hM : IsTypeOneWeightModule D q M) : InOint D q M :=
  hM.inOint_of_finite (WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace hq))

end QuantizedEnvelopingAlgebra

end TauCeti
