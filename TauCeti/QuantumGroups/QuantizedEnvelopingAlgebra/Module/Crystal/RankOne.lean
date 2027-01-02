/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Crystal.Basis
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CompleteReducibility
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Crystal.Isotypic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.RankOne

/-!
# Crystal bases in rank one are direct sums of strings

Let `D` be a Cartan datum with one simple root `i`, let `q` be generic, and let `M` be an integrable
module over `U = QuantizedEnvelopingAlgebra D q`, of any dimension. Then `M` is a direct sum of
modules `V(λ)` with `⟨λ, hᵢ⟩ = n ≥ 0`, and the strings `{fᵢ^(k) u_λ | k ≤ n}`, where `fᵢ = Fᵢ Kᵢ`,
with their `O`-spans are crystal bases of the `V(λ)` for Kashiwara's operators, over every local
ring `O` with fraction field `K` (`IrreducibleIntegrable.isCrystalBasis_kashiwara`).

We show that every crystal basis `(L, B)` of `M` is a direct sum of these: there is an isomorphism
`⨁ V(λ_m) ≃ M` that maps the direct sum of the `O`-spans of the strings onto `L`, and the members of
the strings to the members of `B` modulo `𝔪 L`. The same holds for Lusztig's operators and the
strings `{Fᵢ^(k) u_λ | k ≤ n}`. We assume that `O` is a principal ideal ring and that its quotient
map to the residue field has a ring homomorphism as a section, or that the spaces of highest-weight
vectors of `M` are finite-dimensional. The first assumption holds for the localization of `k[v]` at
`v`, where Kashiwara's crystal bases are defined.

The normalization of the strings matters. If `⟨λ, hᵢ⟩ = 1` and `c ∈ K` is not in `O`, then the
`O`-span of `u_λ` and `c fᵢ u_λ` is not the lattice of a crystal basis for Kashiwara's operators,
since the raising operator maps `c fᵢ u_λ` to `c u_λ`. An example is `c = q⁻¹` if `q` lies in the
maximal ideal of `O`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.exists_directSum_linearEquiv_kashiwara`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.exists_directSum_linearEquiv_lusztig`: crystal
  bases in rank one are direct sums of strings.
* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.kashiwaraE_smul_notMem_span`: a lattice
  in `V(λ)` that is not stable under Kashiwara's raising operator, for any Cartan datum.
* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.not_isCrystalBasis_span_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.not_isCrystalBasis_span_inv_smul`: the
  lattices in `V(λ)` that are not lattices of crystal bases.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.
-/

public section

open _root_.Module IsLocalRing _root_.DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} [Subsingleton ι] (i : ι)

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "V" => IrreducibleIntegrable D q
local notation "F^(" n ")" => quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n
local notation "f^(" n ")" => quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n

section DirectSum

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] [DecidableEq M]
  (hM : IsIntegrable D q M) (hq : IsGenericQuantumParameter q)
  {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O K] [Module O M] [IsScalarTower O K M]
  {L : Submodule O M} {B : Set M}

include hM hq in
/-- The decomposition for the powers `x^(k)` of a lowering element `x`, which is `Fᵢ` or `fᵢ`. -/
private theorem exists_directSum_linearEquiv_of_string (x : U) {F E : ι → End K M}
    (h : IsCrystalBasis F E (weightSpace D q M) L B)
    {F₀ E₀ : ∀ lam : {lam : X // D.IsDominant lam}, ι → End K (V lam.val)}
    (hF : ∀ (lam : {lam : X // D.IsDominant lam}) k (g : V lam.val →ₗ[U] M) (v : V lam.val),
      g (F₀ lam k v) = F k (g v))
    (hE : ∀ (lam : {lam : X // D.IsDominant lam}) k (g : V lam.val →ₗ[U] M) (v : V lam.val),
      g (E₀ lam k v) = E k (g v))
    (hs : ∀ (lam : {lam : X // D.IsDominant lam}) j, IsOperatorString (F₀ lam j) (E₀ lam j)
      (fun k => quantumDividedPower (q ^ D.symmetrizer i) x k • highestVector D q lam.val)
      (D.coweight lam.val i).toNat)
    (β : ∀ lam : {lam : X // D.IsDominant lam},
      Basis (Fin ((D.coweight lam.val i).toNat + 1)) K (V lam.val))
    (hβ : ∀ lam (k : Fin _), β lam k =
      quantumDividedPower (q ^ D.symmetrizer i) x k • highestVector D q lam.val)
    (hwt : ∀ lam (k : Fin _), β lam k ∈ weightSpace D q (V lam.val) (lam.val - (k : ℕ) • D.root i))
    (hO : (IsPrincipalIdealRing O ∧
        ∃ σ : O ⧸ maximalIdeal O →+* O, ∀ a, Ideal.Quotient.mk (maximalIdeal O) (σ a) = a) ∨
      ∀ μ, FiniteDimensional K (highestWeightSpace D q M μ)) :
    ∃ (s : Set M) (lam : s → X) (n : s → ℕ) (_ : ∀ m, D.coweight (lam m) i = n m)
      (Φ : (⨁ m, V (lam m)) ≃ₗ[U] M),
      (∀ m, Φ (lof U s (fun m => V (lam m)) m (highestVector D q (lam m))) = m) ∧
      (∀ v, Φ v ∈ L ↔ v ∈ DirectSum.piSubmodule fun m => Submodule.span O
        (Set.range fun k : Fin (n m + 1) =>
          quantumDividedPower (q ^ D.symmetrizer i) x k • highestVector D q (lam m))) ∧
      (∀ m : s, ∀ k ≤ n m, ∃ b ∈ B,
        quantumDividedPower (q ^ D.symmetrizer i) x k • (m : M) - b ∈ maximalIdeal O • L) ∧
      ∀ b ∈ B, ∃ m : s, ∃ k ≤ n m,
        quantumDividedPower (q ^ D.symmetrizer i) x k • (m : M) - b ∈ maximalIdeal O • L := by
  have hO' := hM.inOint_of_subsingleton
  have := hO'.isSemisimpleModule hq
  have : Nonempty ι := ⟨i⟩
  obtain ⟨s, lam, Φ, hΦ, hL, hB, hB'⟩ := hO'.exists_directSum_linearEquiv_of_isCrystalBasis hq h
    hF hE (shift := fun j μ => μ + D.root j) (u := fun _ => 0)
    (fun lam => (β lam).isRaisingBasis_of_isOperatorString (hs lam) (hβ lam) (fun j k => by
      rw [Subsingleton.elim j i, Fin.val_castSucc, Fin.val_succ, succ_nsmul]
      abel) fun k hk => by
        have h2 := congrArg (fun μ => D.pairing μ (D.coroot i)) hk
        simp only [D.pairing_sub_nsmul_root_coroot_self, Fin.val_zero] at h2
        exact Fin.ext (by rw [Fin.val_zero]; omega))
    hwt (fun lam mu h => Subtype.ext <| by
      simpa only [Fin.val_zero, zero_nsmul, sub_zero] using h) hO
  have hΦk (m : s) (k : Fin ((D.coweight (lam m).val i).toNat + 1)) :
      Φ (lof U s (fun m => V (lam m).val) m (β (lam m) k)) =
        quantumDividedPower (q ^ D.symmetrizer i) x k • (m : M) := by
    rw [hβ, map_smul, map_smul, hΦ]
  refine ⟨s, fun m => (lam m).val, fun m => (D.coweight (lam m).val i).toNat,
    fun m => (Int.toNat_of_nonneg (D.isDominant_iff.mp (lam m).property i)).symm,
    Φ, hΦ, ?_, fun m k hk => ?_,
    fun b hb => ?_⟩
  · simpa only [funext (hβ _)] using hL
  · simpa only [hΦk] using hB m ⟨k, Nat.lt_succ_of_le hk⟩
  · obtain ⟨m, k, hk⟩ := hB' b hb
    exact ⟨m, k, Nat.le_of_lt_succ k.isLt, by rwa [← hΦk]⟩

/-- **Crystal bases in rank one, for Kashiwara's operators, are direct sums of strings.** Let the
Cartan datum have the only simple root `i`, let `q` be generic, let `M` be an integrable module, and
let `(L, B)` be a crystal basis of `M` over a local ring `O` with maximal ideal `𝔪`, for Kashiwara's
operators. Suppose that `O` is a principal ideal ring and the quotient map from `O` to its residue
field has a ring homomorphism as a section, or that the spaces of highest-weight vectors of `M` are
finite-dimensional.

Then there are a set `s` of highest-weight vectors of `M`, where `m ∈ s` has a weight `λ_m` with
`⟨λ_m, hᵢ⟩ = n_m ≥ 0`, and an isomorphism `Φ : ⨁ V(λ_m) ≃ M` that maps the highest vector of the
summand `m` to `m`, such that `L` is the image of the direct sum of the `O`-spans of the
`fᵢ^(k) u_(λ_m)`, `k ≤ n_m`, and such that modulo `𝔪 L` the `fᵢ^(k) m`, `k ≤ n_m`, are the members
of `B`. Here `fᵢ = Fᵢ Kᵢ`. -/
theorem IsIntegrable.exists_directSum_linearEquiv_kashiwara
    (h : IsCrystalBasis
      (fun j => kashiwaraF D q M j (hM.isIntegrableAlong {j}) (hq.pow (D.symmetrizer_pos j)))
      (fun j => kashiwaraE D q M j (hM.isIntegrableAlong {j}) (hq.pow (D.symmetrizer_pos j)))
      (weightSpace D q M) L B)
    (hO : (IsPrincipalIdealRing O ∧
        ∃ σ : O ⧸ maximalIdeal O →+* O, ∀ a, Ideal.Quotient.mk (maximalIdeal O) (σ a) = a) ∨
      ∀ μ, FiniteDimensional K (highestWeightSpace D q M μ)) :
    ∃ (s : Set M) (lam : s → X) (n : s → ℕ) (_ : ∀ m, D.coweight (lam m) i = n m)
      (Φ : (⨁ m, V (lam m)) ≃ₗ[U] M),
      (∀ m, Φ (lof U s (fun m => V (lam m)) m (highestVector D q (lam m))) = m) ∧
      (∀ v, Φ v ∈ L ↔ v ∈ DirectSum.piSubmodule fun m => Submodule.span O
        (Set.range fun k : Fin (n m + 1) => f^(k) • highestVector D q (lam m))) ∧
      (∀ m : s, ∀ k ≤ n m, ∃ b ∈ B, f^(k) • (m : M) - b ∈ maximalIdeal O • L) ∧
      ∀ b ∈ B, ∃ m : s, ∃ k ≤ n m, f^(k) • (m : M) - b ∈ maximalIdeal O • L := by
  have hV (lam : X) := isIntegrable_irreducibleIntegrable (D := D) (lam := lam) hq
  have hn (lam : {lam : X // D.IsDominant lam}) :
      D.coweight lam.val i = (D.coweight lam.val i).toNat :=
    (Int.toNat_of_nonneg (D.isDominant_iff.mp lam.property i)).symm
  refine exists_directSum_linearEquiv_of_string i hM hq _ h
    (fun lam j g v => map_kashiwaraF ((hV lam.val).isIntegrableAlong {j})
      (hq.pow (D.symmetrizer_pos j)) (hM.isIntegrableAlong {j}) g v)
    (fun lam j g v => map_kashiwaraE ((hV lam.val).isIntegrableAlong {j})
      (hq.pow (D.symmetrizer_pos j)) (hM.isIntegrableAlong {j}) g v)
    (fun lam j => ?_) (fun lam => IrreducibleIntegrable.normalizedDividedPowerBasisOfSubsingleton hq
      i (hn lam)) (fun lam k => by simp) (fun lam k => ?_) hO
  · obtain rfl := Subsingleton.elim i j
    exact ((hV lam.val).isIntegrableAlong {i}).isOperatorString_kashiwara _
      highestVector_mem_weightSpace (e_smul_highestVector i) (by rw [← D.coweight_def, ← hn])
  · rw [IrreducibleIntegrable.normalizedDividedPowerBasisOfSubsingleton_apply,
      quantumDividedPower_normalizedF_smul i highestVector_mem_weightSpace]
    exact Submodule.smul_mem _ _
      (quantumDividedPower_f_smul_mem_weightSpace highestVector_mem_weightSpace i k _)

/-- **Crystal bases in rank one, for Lusztig's operators, are direct sums of strings.** Let the
Cartan datum have the only simple root `i`, let `q` be generic, let `M` be an integrable module, and
let `(L, B)` be a crystal basis of `M` over a local ring `O` with maximal ideal `𝔪`, for Lusztig's
operators. Suppose that `O` is a principal ideal ring and the quotient map from `O` to its residue
field has a ring homomorphism as a section, or that the spaces of highest-weight vectors of `M` are
finite-dimensional.

Then there are a set `s` of highest-weight vectors of `M`, where `m ∈ s` has a weight `λ_m` with
`⟨λ_m, hᵢ⟩ = n_m ≥ 0`, and an isomorphism `Φ : ⨁ V(λ_m) ≃ M` that maps the highest vector of the
summand `m` to `m`, such that `L` is the image of the direct sum of the `O`-spans of the
`Fᵢ^(k) u_(λ_m)`, `k ≤ n_m`, and such that modulo `𝔪 L` the `Fᵢ^(k) m`, `k ≤ n_m`, are the members
of `B`. -/
theorem IsIntegrable.exists_directSum_linearEquiv_lusztig
    (h : IsCrystalBasis
      (fun j => lusztigF D q M j (hM.isIntegrableAlong {j}) (hq.pow (D.symmetrizer_pos j)))
      (fun j => lusztigE D q M j (hM.isIntegrableAlong {j}) (hq.pow (D.symmetrizer_pos j)))
      (weightSpace D q M) L B)
    (hO : (IsPrincipalIdealRing O ∧
        ∃ σ : O ⧸ maximalIdeal O →+* O, ∀ a, Ideal.Quotient.mk (maximalIdeal O) (σ a) = a) ∨
      ∀ μ, FiniteDimensional K (highestWeightSpace D q M μ)) :
    ∃ (s : Set M) (lam : s → X) (n : s → ℕ) (_ : ∀ m, D.coweight (lam m) i = n m)
      (Φ : (⨁ m, V (lam m)) ≃ₗ[U] M),
      (∀ m, Φ (lof U s (fun m => V (lam m)) m (highestVector D q (lam m))) = m) ∧
      (∀ v, Φ v ∈ L ↔ v ∈ DirectSum.piSubmodule fun m => Submodule.span O
        (Set.range fun k : Fin (n m + 1) => F^(k) • highestVector D q (lam m))) ∧
      (∀ m : s, ∀ k ≤ n m, ∃ b ∈ B, F^(k) • (m : M) - b ∈ maximalIdeal O • L) ∧
      ∀ b ∈ B, ∃ m : s, ∃ k ≤ n m, F^(k) • (m : M) - b ∈ maximalIdeal O • L := by
  have hV (lam : X) := isIntegrable_irreducibleIntegrable (D := D) (lam := lam) hq
  have hn (lam : {lam : X // D.IsDominant lam}) :
      D.coweight lam.val i = (D.coweight lam.val i).toNat :=
    (Int.toNat_of_nonneg (D.isDominant_iff.mp lam.property i)).symm
  refine exists_directSum_linearEquiv_of_string i hM hq _ h
    (fun lam j g v => map_lusztigF ((hV lam.val).isIntegrableAlong {j})
      (hq.pow (D.symmetrizer_pos j)) (hM.isIntegrableAlong {j}) g v)
    (fun lam j g v => map_lusztigE ((hV lam.val).isIntegrableAlong {j})
      (hq.pow (D.symmetrizer_pos j)) (hM.isIntegrableAlong {j}) g v)
    (fun lam j => ?_)
    (fun lam => IrreducibleIntegrable.dividedPowerBasisOfSubsingleton hq i (hn lam))
    (fun lam k => by simp) (fun lam k => ?_) hO
  · obtain rfl := Subsingleton.elim i j
    exact ((hV lam.val).isIntegrableAlong {i}).isOperatorString_lusztig _
      highestVector_mem_weightSpace (e_smul_highestVector i) (by rw [← D.coweight_def, ← hn])
  · rw [IrreducibleIntegrable.dividedPowerBasisOfSubsingleton_apply]
    exact quantumDividedPower_f_smul_mem_weightSpace highestVector_mem_weightSpace i k _

end DirectSum

/-! ### Other normalizations -/

section Normalization

omit [Subsingleton ι] in
/-- Let `q` be generic and `λ` dominant with `⟨λ, hᵢ⟩ > 0`, for any Cartan datum, and let `K` be an
algebra over a ring `O`. If `c ∈ K` does not lie in the image of `O`, then the `O`-span of `u_λ` and
`c fᵢ u_λ`, where `fᵢ = Fᵢ Kᵢ`, is not stable under Kashiwara's raising operator: this operator maps
`c fᵢ u_λ` to `c u_λ`, which does not lie in the span. -/
theorem IrreducibleIntegrable.kashiwaraE_smul_notMem_span {lam : X}
    (hq : IsGenericQuantumParameter q) (hlam : D.IsDominant lam) (hn : 0 < D.coweight lam i)
    {O : Type*} [CommRing O] [Algebra O K] {c : K} (hc : c ∉ Set.range (algebraMap O K)) :
    kashiwaraE D q (V lam) i ((isIntegrable_irreducibleIntegrable hq).isIntegrableAlong {i})
        (hq.pow (D.symmetrizer_pos i)) (c • normalizedF D q i • highestVector D q lam) ∉
      Submodule.span O
        {highestVector D q lam, c • normalizedF D q i • highestVector D q lam} := by
  intro hmem
  have hqi := (hq.pow (D.symmetrizer_pos i)).sub_inv_ne_zero
  have hs := ((isIntegrable_irreducibleIntegrable (D := D) (lam := lam) hq).isIntegrableAlong
    {i}).isOperatorString_kashiwara (hq.pow (D.symmetrizer_pos i)) highestVector_mem_weightSpace
      (e_smul_highestVector i) (n := (D.coweight lam i).toNat)
      (by rw [← D.coweight_def, Int.toNat_of_nonneg hn.le])
  have hE0 := hs.right_apply_zero
  have hE := hs.right_apply_succ 0 (by omega)
  simp only [zero_add, quantumDividedPower_one hqi, quantumDividedPower_zero, one_smul] at hE0 hE
  rw [map_smul, hE] at hmem
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
  rw [← algebraMap_smul K a, ← algebraMap_smul K b, smul_smul] at hab
  -- The raising operator kills `u_λ`, so the coefficient of `fᵢ u_λ` is zero.
  have hb := congrArg (kashiwaraE D q (V lam) i
    ((isIntegrable_irreducibleIntegrable hq).isIntegrableAlong {i})
    (hq.pow (D.symmetrizer_pos i))) hab
  simp only [map_add, map_smul, hE, hE0, smul_zero, zero_add] at hb
  rw [smul_comm _ (normalizedF D q i), hb, smul_zero, add_zero] at hab
  exact hc ⟨a, smul_left_injective K (highestVector_ne_zero hq.ne_zero hlam) hab⟩

variable {lam : X} (hq : IsGenericQuantumParameter q) (hn : D.coweight lam i = 1)
  {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O K]
include hn

/-- **The normalization of the string matters.** Let the Cartan datum have the only simple root `i`,
let `q` be generic and `⟨λ, hᵢ⟩ = 1`, and let `O` be a local ring in `K`. If `c ∈ K` does not lie in
the image of `O`, then the `O`-span of `u_λ` and `c fᵢ u_λ`, where `fᵢ = Fᵢ Kᵢ`, is not the lattice
of a crystal basis of `V(λ)` for Kashiwara's operators: it is not stable under the raising operator,
which maps `c fᵢ u_λ` to `c u_λ`. -/
theorem IrreducibleIntegrable.not_isCrystalBasis_span_smul {c : K}
    (hc : c ∉ Set.range (algebraMap O K)) (B : Set (V lam)) :
    ¬ IsCrystalBasis
      (fun j => kashiwaraF D q (V lam) j
        ((isIntegrable_irreducibleIntegrable hq).isIntegrableAlong {j})
        (hq.pow (D.symmetrizer_pos j)))
      (fun j => kashiwaraE D q (V lam) j
        ((isIntegrable_irreducibleIntegrable hq).isIntegrableAlong {j})
        (hq.pow (D.symmetrizer_pos j)))
      (weightSpace D q (V lam))
      (Submodule.span O {highestVector D q lam, c • normalizedF D q i • highestVector D q lam})
      B :=
  have hlam : D.IsDominant lam := D.isDominant_iff.mpr fun j => by
    rw [Subsingleton.elim j i, hn]
    exact zero_le_one
  fun h => kashiwaraE_smul_notMem_span i hq hlam (hn ▸ zero_lt_one) hc <|
    h.E_mem i _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- For `⟨λ, hᵢ⟩ = 1` in rank one and `q` generic in the maximal ideal of the local ring `O ⊆ K`,
the `O`-span of `u_λ` and `q⁻¹ fᵢ u_λ`, where `fᵢ = Fᵢ Kᵢ`, is not the lattice of a crystal basis of
`V(λ)` for Kashiwara's operators. -/
theorem IrreducibleIntegrable.not_isCrystalBasis_span_inv_smul
    (hqO : q ∈ algebraMap O K '' maximalIdeal O) (B : Set (V lam)) :
    ¬ IsCrystalBasis
      (fun j => kashiwaraF D q (V lam) j
        ((isIntegrable_irreducibleIntegrable hq).isIntegrableAlong {j})
        (hq.pow (D.symmetrizer_pos j)))
      (fun j => kashiwaraE D q (V lam) j
        ((isIntegrable_irreducibleIntegrable hq).isIntegrableAlong {j})
        (hq.pow (D.symmetrizer_pos j)))
      (weightSpace D q (V lam))
      (Submodule.span O {highestVector D q lam, q⁻¹ • normalizedF D q i • highestVector D q lam})
      B := by
  intro h
  have := h.isFractionRing
  refine not_isCrystalBasis_span_smul i hq hn ?_ B h
  rintro ⟨r, hr⟩
  obtain ⟨a, ha, haq⟩ := hqO
  refine (mem_maximalIdeal a).mp ha (.of_mul_eq_one r (IsFractionRing.injective O K ?_))
  rw [map_mul, haq, hr, map_one, mul_inv_cancel₀ hq.ne_zero]

end Normalization

end TauCeti.QuantizedEnvelopingAlgebra
