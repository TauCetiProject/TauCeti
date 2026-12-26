/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Crystal.Operators
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable
public import TauCeti.RepresentationTheory.Crystal.Basis.StrictIso
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.RankOne

/-!
# Crystal bases of integrable modules, and the rank-one module

Let `M` be an integrable module over `U = QuantizedEnvelopingAlgebra D q`, for `q` generic (nonzero
and not a root of unity) in a field `K`. A vector `u ∈ M_λ` with `Eᵢ u = 0` and `⟨λ, hᵢ⟩ = n` gives
two strings of length `n`: the vectors `Fᵢ^(k) u` for Lusztig's operators, and the vectors
`fᵢ^(k) u`, where `fᵢ = Fᵢ Kᵢ`, for Kashiwara's operators. Every weight vector of `M` is a sum of
members of such strings. So a crystal basis `(L, B)` of `M`, over any local ring `O` with fraction
field `K`, makes `B` a seminormal crystal.

If `D` has one simple root and `⟨λ, hᵢ⟩ = n ≥ 0`, then `{Fᵢ^(k) u_λ | k ≤ n}` is a crystal basis of
the `(n + 1)`-dimensional module `V(λ)` for Lusztig's operators, and `{fᵢ^(k) u_λ | k ≤ n}` is one
for Kashiwara's operators. In both cases the crystal is the string `B(n)`. These statements hold for
every `O`. In the theory of crystal bases, `K` is a field of rational functions in `q`; Kashiwara's
operators are used with the local ring at `q = 0` and Lusztig's operators with the one at `q = ∞`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.lusztigCrystal`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.kashiwaraCrystal`: the crystal of a crystal basis
  of an integrable module.
* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.stringIsoLusztigCrystal`,
  `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.stringIsoKashiwaraCrystal`: in rank one,
  the crystal of `V(λ)` is `B(n)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrableAlong.isOperatorString_lusztig`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrableAlong.isOperatorString_kashiwara`: the strings of
  `u`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.isStringSum_lusztig`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.isStringSum_kashiwara`: weight vectors are sums
  of members of strings.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.isSeminormal_lusztigCrystal`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.isSeminormal_kashiwaraCrystal`: the crystals are
  seminormal.
* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.isCrystalBasis_lusztig`,
  `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.isCrystalBasis_kashiwara`: the crystal
  bases of `V(λ)` in rank one.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 16 and 20.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] {i : ι}

local notation "F^(" n ")" => quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n
local notation "f^(" n ")" => quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n

/-! ### The strings of a vector killed by `Eᵢ` -/

section OperatorString

variable (hM : IsIntegrableAlong D q M {i})
  (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {lam : X} {u : M}
  (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0) {n : ℕ}
  (hn : D.pairing lam (D.coroot i) = n)
include hu he hn

/-- For `u ∈ M_λ` with `Eᵢ u = 0` and `⟨λ, hᵢ⟩ = n`, the vectors `Fᵢ^(k) u` are a string of length
`n` for Lusztig's operators. -/
theorem IsIntegrableAlong.isOperatorString_lusztig :
    IsOperatorString (lusztigF D q M i hM hgen) (lusztigE D q M i hM hgen) (fun k => F^(k) • u)
      n where
  left_apply k _ := lusztigF_quantumDividedPower_smul hM hgen he k
  right_apply_succ k hk := lusztigE_quantumDividedPower_succ_smul hM hgen hu he (by omega)
  right_apply_zero := by simpa using lusztigE_eq_zero_of_e_smul_eq_zero hM hgen he
  eq_zero k hk := quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero i hgen hu he
    (hM.exists_pow_f_smul_eq_zero rfl u) (by omega) _

/-- For `u ∈ M_λ` with `Eᵢ u = 0` and `⟨λ, hᵢ⟩ = n`, the vectors `fᵢ^(k) u`, where `fᵢ = Fᵢ Kᵢ`, are
a string of length `n` for Kashiwara's operators. -/
theorem IsIntegrableAlong.isOperatorString_kashiwara :
    IsOperatorString (kashiwaraF D q M i hM hgen) (kashiwaraE D q M i hM hgen)
      (fun k => f^(k) • u) n where
  left_apply k _ := kashiwaraF_quantumDividedPower_smul hM hgen he k
  right_apply_succ k hk := kashiwaraE_quantumDividedPower_succ_smul hM hgen hu he (by omega)
  right_apply_zero := by simpa using kashiwaraE_eq_zero_of_e_smul_eq_zero hM hgen he
  eq_zero k hk := by
    rw [quantumDividedPower_normalizedF_smul i hu,
      (hM.isOperatorString_lusztig hgen hu he hn).eq_zero k hk, smul_zero]

end OperatorString

/-- A vector with a string decomposition `Σ x^(n) uₙ` is a sum of members of strings in the class
`C`, if for each `uₙ ≠ 0` the sequence `k ↦ x^(k) uₙ` is in `C` with a length `N ≥ n`. -/
theorem IsStringDecomposition.isStringSum {x : QuantizedEnvelopingAlgebra D q} {mu : X} {u : M}
    {us : ℕ →₀ M} (h : IsStringDecomposition D q i x mu u us) {C : (ℕ → M) → ℕ → Prop}
    (hC : ∀ n, us n ≠ 0 →
      ∃ N, C (fun k => quantumDividedPower (q ^ D.symmetrizer i) x k • us n) N ∧ n ≤ N) :
    IsStringSum C u := by
  choose! N hN using hC
  refine isStringSum_iff.mpr ⟨us.support.sup id + 1,
    fun n k => quantumDividedPower (q ^ D.symmetrizer i) x k • us n, N, fun n => ?_, ?_⟩
  · by_cases h0 : us n = 0
    · exact .inl (funext fun k => by simp [h0])
    · exact .inr (hN n h0)
  · rw [h.eq_sum]
    exact Finsupp.sum_of_support_subset _ us.support.subset_range_sup_succ _ (by simp)

/-! ### The crystal of a crystal basis -/

section Integrable

variable (hM : IsIntegrable D q M) (hq : IsGenericQuantumParameter q)

local notation "𝐅" => fun j =>
  lusztigF D q M j (hM.isIntegrableAlong (singleton j)) (hq.pow (D.symmetrizer_pos j))
local notation "𝐄" => fun j =>
  lusztigE D q M j (hM.isIntegrableAlong (singleton j)) (hq.pow (D.symmetrizer_pos j))
local notation "𝐟" => fun j =>
  kashiwaraF D q M j (hM.isIntegrableAlong (singleton j)) (hq.pow (D.symmetrizer_pos j))
local notation "𝐞" => fun j =>
  kashiwaraE D q M j (hM.isIntegrableAlong (singleton j)) (hq.pow (D.symmetrizer_pos j))

section WeightString

variable {lam : X} {u : M} (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0) {n : ℕ}
  (hn : D.pairing lam (D.coroot i) = n)
include hu he hn

/-- Let `M` be integrable and `q` generic. For `u ∈ M_λ` with `Eᵢ u = 0` and `⟨λ, hᵢ⟩ = n`, the
string `Fᵢ^(k) u` for Lusztig's operators has the weights of an `sl₂`-string. -/
theorem IsIntegrable.isWeightString_lusztig :
    IsWeightString D 𝐅 𝐄 (weightSpace D q M) i (fun k => F^(k) • u) n where
  isOperatorString := (hM.isIntegrableAlong {i}).isOperatorString_lusztig _ hu he hn
  exists_mem k _ := ⟨lam - k • D.root i, quantumDividedPower_f_smul_mem_weightSpace hu i k _, by
    rw [D.pairing_sub_nsmul_root_coroot_self, hn]⟩

/-- Let `M` be integrable and `q` generic. For `u ∈ M_λ` with `Eᵢ u = 0` and `⟨λ, hᵢ⟩ = n`, the
string `fᵢ^(k) u` for Kashiwara's operators has the weights of an `sl₂`-string. -/
theorem IsIntegrable.isWeightString_kashiwara :
    IsWeightString D 𝐟 𝐞 (weightSpace D q M) i (fun k => f^(k) • u) n where
  isOperatorString := (hM.isIntegrableAlong {i}).isOperatorString_kashiwara _ hu he hn
  exists_mem k _ := ⟨lam - k • D.root i, by
    rw [quantumDividedPower_normalizedF_smul i hu]
    exact Submodule.smul_mem _ _ (quantumDividedPower_f_smul_mem_weightSpace hu i k _), by
    rw [D.pairing_sub_nsmul_root_coroot_self, hn]⟩

end WeightString

variable {mu : X} {u : M}

/-- For Lusztig's operators and generic `q`, every weight vector of an integrable module is a sum
of members of strings with the weights of an `sl₂`-string. -/
theorem IsIntegrable.isStringSum_lusztig (i : ι) (hu : u ∈ weightSpace D q M mu) :
    IsStringSum (IsWeightString D 𝐅 𝐄 (weightSpace D q M) i) u := by
  obtain ⟨us, h, -⟩ := hM.existsUnique_isStringDecomposition_f i (hq.pow (D.symmetrizer_pos i)) hu
  refine h.isStringSum fun n hn => ?_
  obtain ⟨m, hm⟩ := Int.le.dest (h.le_pairing hn)
  exact ⟨n + m, hM.isWeightString_lusztig hq (h.mem_weightSpace n) (h.e_smul_eq_zero n)
    (by rw [← hm, Nat.cast_add]), n.le_add_right m⟩

/-- For Kashiwara's operators and generic `q`, every weight vector of an integrable module is a sum
of members of strings with the weights of an `sl₂`-string. -/
theorem IsIntegrable.isStringSum_kashiwara (i : ι) (hu : u ∈ weightSpace D q M mu) :
    IsStringSum (IsWeightString D 𝐟 𝐞 (weightSpace D q M) i) u := by
  obtain ⟨us, h, -⟩ :=
    hM.existsUnique_isStringDecomposition_normalizedF i (hq.pow (D.symmetrizer_pos i)) hu
  refine h.isStringSum fun n hn => ?_
  obtain ⟨m, hm⟩ := Int.le.dest (h.le_pairing hn)
  exact ⟨n + m, hM.isWeightString_kashiwara hq (h.mem_weightSpace n) (h.e_smul_eq_zero n)
    (by rw [← hm, Nat.cast_add]), n.le_add_right m⟩

variable {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O K] [Module O M] [IsScalarTower O K M]
  {L : Submodule O M} {B : Set M}

/-- The crystal of a crystal basis of an integrable module for Lusztig's operators, for generic
`q`. -/
noncomputable abbrev IsIntegrable.lusztigCrystal
    (h : IsCrystalBasis 𝐅 𝐄 (weightSpace D q M) L B) :
    KashiwaraCrystal D B :=
  h.crystal (iSupIndep_weightSpace hq) (fun _ _ _ hx => lusztigE_mem_weightSpace _ _ hx)
    fun i b hb => (hM.isStringSum_lusztig hq i (h.exists_mem b hb).choose_spec).exists_pow_E_mem _

/-- The crystal of a crystal basis of an integrable module for Kashiwara's operators, for generic
`q`. -/
noncomputable abbrev IsIntegrable.kashiwaraCrystal
    (h : IsCrystalBasis 𝐟 𝐞 (weightSpace D q M) L B) :
    KashiwaraCrystal D B :=
  h.crystal (iSupIndep_weightSpace hq) (fun _ _ _ hx => kashiwaraE_mem_weightSpace _ _ hx)
    fun i b hb => (hM.isStringSum_kashiwara hq i (h.exists_mem b hb).choose_spec).exists_pow_E_mem _

/-- The crystal of a crystal basis of an integrable module for Lusztig's operators, for generic `q`,
is seminormal. -/
theorem IsIntegrable.isSeminormal_lusztigCrystal
    (h : IsCrystalBasis 𝐅 𝐄 (weightSpace D q M) L B) :
    (hM.lusztigCrystal hq h).IsSeminormal :=
  h.isSeminormal_crystal _ _ fun i b hb =>
    hM.isStringSum_lusztig hq i (h.exists_mem b hb).choose_spec

/-- The crystal of a crystal basis of an integrable module for Kashiwara's operators,
for generic `q`, is seminormal. -/
theorem IsIntegrable.isSeminormal_kashiwaraCrystal
    (h : IsCrystalBasis 𝐟 𝐞 (weightSpace D q M) L B) :
    (hM.kashiwaraCrystal hq h).IsSeminormal :=
  h.isSeminormal_crystal _ _ fun i b hb =>
    hM.isStringSum_kashiwara hq i (h.exists_mem b hb).choose_spec

end Integrable

/-! ### The module `V(λ)` in rank one -/

namespace IrreducibleIntegrable

variable {lam : X} (hq : IsGenericQuantumParameter q) {n : ℕ}
  (O : Type*) [CommRing O] [IsLocalRing O] [Algebra O K] [IsFractionRing O K]

local notation "hV" => isIntegrable_irreducibleIntegrable (D := D) (lam := lam) hq

section Subsingleton

variable [Subsingleton ι] (i) (hn : D.coweight lam i = n)
include hn

/-- **The crystal basis of `V(λ)` in rank one for Lusztig's operators.** Let the Cartan datum have
the only simple root `i`, let `q` be generic and `⟨λ, hᵢ⟩ = n ≥ 0`. For every local ring `O` with
fraction field `K`, the vectors `Fᵢ^(k) u_λ` with `k ≤ n` and their `O`-span are a crystal basis of
`V(λ)`. -/
theorem isCrystalBasis_lusztig :
    IsCrystalBasis
      (fun j => lusztigF D q _ j ((hV).isIntegrableAlong {j}) (hq.pow (D.symmetrizer_pos j)))
      (fun j => lusztigE D q _ j ((hV).isIntegrableAlong {j}) (hq.pow (D.symmetrizer_pos j)))
      (weightSpace D q (IrreducibleIntegrable D q lam))
      (Submodule.span O (Set.range fun k : Fin (n + 1) => F^(k) • highestVector D q lam))
      (Set.range fun k : Fin (n + 1) => F^(k) • highestVector D q lam) := by
  have hb : ⇑(dividedPowerBasisOfSubsingleton hq i hn) =
      fun k : Fin (n + 1) => F^(k) • highestVector D q lam :=
    funext (dividedPowerBasisOfSubsingleton_apply hq i hn)
  rw [← hb]
  refine (dividedPowerBasisOfSubsingleton hq i hn).isCrystalBasis_of_isOperatorString
    (v := fun k => F^(k) • highestVector D q lam) (fun j => ?_) (congrFun hb)
    fun k => ⟨lam - (k : ℕ) • D.root i, ?_⟩
  · obtain rfl := Subsingleton.elim i j
    exact ((hV).isIntegrableAlong {i}).isOperatorString_lusztig _ highestVector_mem_weightSpace
      (e_smul_highestVector i) (by rw [← D.coweight_def, hn])
  · rw [congrFun hb]
    exact quantumDividedPower_f_smul_mem_weightSpace highestVector_mem_weightSpace i k _

/-- **The crystal basis of `V(λ)` in rank one for Kashiwara's operators.** Let the Cartan datum have
the only simple root `i`, let `q` be generic and `⟨λ, hᵢ⟩ = n ≥ 0`. For every local ring `O` with
fraction field `K`, the vectors `fᵢ^(k) u_λ` with `k ≤ n`, where `fᵢ = Fᵢ Kᵢ`, and their `O`-span
are a crystal basis of `V(λ)`. -/
theorem isCrystalBasis_kashiwara :
    IsCrystalBasis
      (fun j => kashiwaraF D q _ j ((hV).isIntegrableAlong {j}) (hq.pow (D.symmetrizer_pos j)))
      (fun j => kashiwaraE D q _ j ((hV).isIntegrableAlong {j}) (hq.pow (D.symmetrizer_pos j)))
      (weightSpace D q (IrreducibleIntegrable D q lam))
      (Submodule.span O (Set.range fun k : Fin (n + 1) => f^(k) • highestVector D q lam))
      (Set.range fun k : Fin (n + 1) => f^(k) • highestVector D q lam) := by
  have hqi := hq.pow (D.symmetrizer_pos i)
  have hs (k : ℕ) : f^(k) • highestVector D q lam =
      stringScalar D q i (lam - k • D.root i) k • F^(k) • highestVector D q lam :=
    quantumDividedPower_normalizedF_smul_eq_stringScalar i (by simp)
  -- The vectors `fᵢ^(k) u_λ` are nonzero multiples of the basis vectors `Fᵢ^(k) u_λ`.
  let b := (dividedPowerBasisOfSubsingleton hq i hn).isUnitSMul fun k =>
    (stringScalar_ne_zero (lam := lam - (k : ℕ) • D.root i) i hqi.ne_zero k).isUnit
  have hb : ⇑b = fun k : Fin (n + 1) => f^(k) • highestVector D q lam := funext fun k => by
    rw [Basis.isUnitSMul_apply, dividedPowerBasisOfSubsingleton_apply, hs]
  rw [← hb]
  refine b.isCrystalBasis_of_isOperatorString
    (v := fun k => f^(k) • highestVector D q lam) (fun j => ?_) (congrFun hb)
    fun k => ⟨lam - (k : ℕ) • D.root i, ?_⟩
  · obtain rfl := Subsingleton.elim i j
    exact ((hV).isIntegrableAlong {i}).isOperatorString_kashiwara _ highestVector_mem_weightSpace
      (e_smul_highestVector i) (by rw [← D.coweight_def, hn])
  · rw [congrFun hb, hs]
    exact Submodule.smul_mem _ _
      (quantumDividedPower_f_smul_mem_weightSpace highestVector_mem_weightSpace i k _)

end Subsingleton

section Unique

variable [Unique ι] (hn : D.coweight lam default = n)

/-- **The crystal of `V(λ)` in rank one, for Lusztig's operators, is the string `B(n)`**, for
generic `q` and `n = ⟨λ, h⟩ ≥ 0`. The isomorphism maps `bₖ` to `F^(k) u_λ`. -/
noncomputable def stringIsoLusztigCrystal :
    KashiwaraCrystal.StrictIso
      (KashiwaraCrystal.string D lam (n := n) (by rw [← D.coweight_def, hn]))
      ((hV).lusztigCrystal hq (isCrystalBasis_lusztig default hq O hn)) :=
  (isCrystalBasis_lusztig default hq O hn).strictIsoOfString
    (v := fun k => quantumDividedPower (q ^ D.symmetrizer default) (f D q default) k •
      highestVector D q lam) (iSupIndep_weightSpace hq)
    (fun _ _ _ hx => lusztigE_mem_weightSpace _ _ hx)
    (((hV).isIntegrableAlong {default}).isOperatorString_lusztig _ highestVector_mem_weightSpace
      (e_smul_highestVector default) (by rw [← D.coweight_def, hn]))
    (by simp) _

@[simp]
theorem coe_stringIsoLusztigCrystal_apply (k : Fin (n + 1)) :
    (stringIsoLusztigCrystal hq O hn k : IrreducibleIntegrable D q lam) =
      quantumDividedPower (q ^ D.symmetrizer default) (f D q default) k •
        highestVector D q lam := by
  rw [stringIsoLusztigCrystal, IsCrystalBasis.coe_strictIsoOfString_apply]

/-- **The crystal of `V(λ)` in rank one, for Kashiwara's operators, is the string `B(n)`**, for
generic `q` and `n = ⟨λ, h⟩ ≥ 0`. The isomorphism maps `bₖ` to `f^(k) u_λ`, where `f = F K`. -/
noncomputable def stringIsoKashiwaraCrystal :
    KashiwaraCrystal.StrictIso
      (KashiwaraCrystal.string D lam (n := n) (by rw [← D.coweight_def, hn]))
      ((hV).kashiwaraCrystal hq (isCrystalBasis_kashiwara default hq O hn)) :=
  (isCrystalBasis_kashiwara default hq O hn).strictIsoOfString
    (v := fun k => quantumDividedPower (q ^ D.symmetrizer default) (normalizedF D q default) k •
      highestVector D q lam) (iSupIndep_weightSpace hq)
    (fun _ _ _ hx => kashiwaraE_mem_weightSpace _ _ hx)
    (((hV).isIntegrableAlong {default}).isOperatorString_kashiwara _ highestVector_mem_weightSpace
      (e_smul_highestVector default) (by rw [← D.coweight_def, hn]))
    (by simp) _

@[simp]
theorem coe_stringIsoKashiwaraCrystal_apply (k : Fin (n + 1)) :
    (stringIsoKashiwaraCrystal hq O hn k : IrreducibleIntegrable D q lam) =
      quantumDividedPower (q ^ D.symmetrizer default) (normalizedF D q default) k •
        highestVector D q lam := by
  rw [stringIsoKashiwaraCrystal, IsCrystalBasis.coe_strictIsoOfString_apply]

end Unique

end IrreducibleIntegrable

end TauCeti.QuantizedEnvelopingAlgebra
