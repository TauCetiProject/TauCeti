/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct.Bilinear
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Crystal.Basis
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.TensorProduct
public import TauCeti.RepresentationTheory.Crystal.Basis.TensorProduct
import TauCeti.QuantumGroups.QuantumInteger.TensorString.LeadingTerm

/-!
# Tensor products of crystal bases of modules over a quantized enveloping algebra

Let `M` and `N` be integrable modules over `U = QuantizedEnvelopingAlgebra D q`, for `q` generic in
a field `K`. Let `(L₁, B₁)` and `(L₂, B₂)` be crystal bases of `M` and `N` for Kashiwara's
operators, over a local ring `O` with fraction field `K` whose maximal ideal `𝔪` contains `q`. This
file proves **Kashiwara's tensor product theorem**: `(L₁ ⊗ L₂, B₁ ⊗ B₂)` is a crystal basis of
`M ⊗ N`, and its crystal is the tensor product of the two crystals. So modulo `𝔪 (L₁ ⊗ L₂)` the
operator `f = kashiwaraF` at `i` maps `b₁ ⊗ b₂` to `f b₁ ⊗ b₂` if `εᵢ b₂ < φᵢ b₁`, and to
`b₁ ⊗ f b₂` otherwise.

The modules can be any integrable ones, for instance modules in `O_int`, and the Cartan datum is
arbitrary. The action on `M ⊗ N` is the one by the coproduct with
`fᵢ (x ⊗ y) = fᵢ x ⊗ y + Kᵢ x ⊗ fᵢ y` for Kashiwara's generator `fᵢ = Fᵢ Kᵢ`.

On the products `fᵢ^(b) x ⊗ fᵢ^(a) y` of the members of two strings, `fᵢ` and `eᵢ` act by the
formulas in `TauCeti.IsTensorStringF` and `TauCeti.IsTensorStringE` with the parameter `qᵢ⁻¹`. The
rule follows from the leading terms of the strings in their span,
`TauCeti.IsTensorStringF.lowering_apply_sub_ite_mem` and
`TauCeti.IsTensorStringF.raising_apply_sub_ite_mem`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.tensorKashiwaraCrystalIso`: the crystal of
  `M ⊗ N` is the tensor product of the crystals of `M` and `N`.

## Main results

* `TauCeti.IsCrystalBasis.tensor_kashiwara`: the crystal basis of `M ⊗ N`.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.3, Theorem 4.1.
-/

public section

open Module IsLocalRing TauCeti.BialgebraModule
open scoped TauCeti.BialgebraModule.Tensor.RestrictScalars

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {i : ι}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "qᵢ" => q ^ D.symmetrizer i
local notation "f^(" n ")" => quantumDividedPower qᵢ (normalizedF D q i) n

/-! ### The products of two strings -/

section Strings

variable {lam mu : X} {x : M} {y : N} {l m : ℕ}

variable (hq : IsGenericQuantumParameter (q ^ D.symmetrizer i)) (hx : x ∈ weightSpace D q M lam)
  (hm : D.pairing lam (D.coroot i) = m) (hex : e D q i • x = 0) (hy : y ∈ weightSpace D q N mu)
  (hl : D.pairing mu (D.coroot i) = l) (hey : e D q i • y = 0)

include hq hx hm in
/-- `fᵢ` acts on the products `fᵢ^(b) x ⊗ fᵢ^(a) y` by the formula in `IsTensorStringF` with
parameter `qᵢ⁻¹`, for `qᵢ` generic and `x` of a weight `λ` with `⟨λ, hᵢ⟩ = m`. -/
private theorem isTensorStringF_normalizedF : IsTensorStringF qᵢ⁻¹ m
    (fun a b => tmul K U (f^(b) • x) (f^(a) • y))
    (Algebra.lsmul K K (Tensor K U M N) (normalizedF D q i)) := by
  refine isTensorStringF_iff.2 fun a b => ?_
  rw [Algebra.lsmul_coe]
  dsimp only
  have hf (n : ℕ) := mul_quantumDividedPower_self (normalizedF D q i)
    (quantumFactorial_ne_zero hq (n + 1))
  rw [normalizedF_smul_tmul, ← mul_smul (normalizedF D q i), ← mul_smul (normalizedF D q i), hf, hf,
    smul_assoc, smul_assoc, simpleK_smul_quantumDividedPower_normalizedF_smul i hx, hm]
  simp only [← smul_tmul', tmul_smul, smul_smul, inv_zpow', neg_neg, quantumInteger_inv]
  rw [add_comm (_ • tmul K U _ _), mul_comm (quantumInteger _ _)]

include hq hx hm hex hy hl hey in
/-- `eᵢ` acts on the products `fᵢ^(b) x ⊗ fᵢ^(a) y` by the formula in `IsTensorStringE` with
parameter `qᵢ⁻¹`, for `qᵢ` generic and weight vectors `x` and `y` killed by `Eᵢ` whose weights have
the pairings `m` and `l` with `hᵢ`. -/
private theorem isTensorStringE_normalizedE : IsTensorStringE qᵢ⁻¹ l m
    (fun a b => tmul K U (f^(b) • x) (f^(a) • y))
    (Algebra.lsmul K K (Tensor K U M N) (normalizedE D q i)) := by
  refine isTensorStringE_iff.2 fun a b => ?_
  rw [Algebra.lsmul_coe]
  dsimp only
  rw [normalizedE_smul_tmul, add_comm (tmul K U (normalizedE D q i • _) _),
    simpleKInv_smul_quantumDividedPower_normalizedF_smul i hy, hl]
  congr 1
  · cases a with
    | zero => simp [normalizedE_def, mul_smul, hey]
    | succ a =>
      rw [normalizedE_smul_quantumDividedPower_normalizedF_succ_smul i hy hey
        (quantumFactorial_ne_zero hq _), hl]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        tmul_smul, quantumInteger_inv]
      congr 2
      push_cast
      ring
  · cases b with
    | zero => simp [normalizedE_def, mul_smul, hex]
    | succ b =>
      rw [normalizedE_smul_quantumDividedPower_normalizedF_succ_smul i hx hex
        (quantumFactorial_ne_zero hq _), hm]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        tmul_smul, ← smul_tmul', smul_smul, quantumInteger_inv, inv_zpow']
      congr 3
      push_cast
      ring

include hq hx hm hex hy hl hey in
/-- Let `qᵢ` be generic, and let `x` and `y` be weight vectors killed by `Eᵢ` whose weights have the
pairings `m` and `l` with `hᵢ`. For Kashiwara's operators on `M ⊗ N`, the divided powers of `fᵢ` on
the highest vector `w_k` of the products `fᵢ^(b) x ⊗ fᵢ^(a) y` form a string of length `l + m - 2k`,
if `k ≤ l` and `k ≤ m`. -/
private theorem isOperatorString_tensorHighestVector
    (hT : IsIntegrableAlong D q (Tensor K U M N) {i}) {k : ℕ} (hkl : k ≤ l) (hkm : k ≤ m) :
    IsOperatorString (kashiwaraF D q (Tensor K U M N) i hT hq)
      (kashiwaraE D q (Tensor K U M N) i hT hq)
      (fun n => quantumDividedPower qᵢ⁻¹
        (Algebra.lsmul K K (Tensor K U M N) (normalizedF D q i)) n
          (tensorHighestVector qᵢ⁻¹ l m k fun a b => tmul K U (f^(b) • x) (f^(a) • y)))
      (l + m - 2 * k) := by
  simp only [quantumDividedPower_inv, ← map_quantumDividedPower, Algebra.lsmul_coe]
  refine hT.isOperatorString_kashiwara hq (lam := lam + mu - k • D.root i) ?_ ?_ ?_
  · rw [tensorHighestVector_def]
    refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
    have hbk := Finset.mem_range_succ_iff.1 hb
    convert tmul_mem_weightSpace (quantumDividedPower_normalizedF_smul_mem_weightSpace i hx b)
      (quantumDividedPower_normalizedF_smul_mem_weightSpace i hy (k - b)) using 2
    rw [sub_add_sub_comm, ← add_smul, Nat.add_sub_cancel' hbk]
  · have h := (isTensorStringE_normalizedE hq hx hm hex hy hl hey).apply_tensorHighestVector
      (quantumFactorial_ne_zero hq.inv m) hkl hkm
    rw [Algebra.lsmul_coe] at h
    simpa [normalizedE_def, smul_smul] using congrArg (simpleK D q i • ·) h
  · rw [D.pairing_sub_nsmul_root_coroot_self, map_add, LinearMap.add_apply, hm, hl]
    push_cast [show 2 * k ≤ l + m by omega]
    ring

end Strings

/-! ### The crystal basis -/

variable (hM : IsIntegrable D q M) (hN : IsIntegrable D q N) (hq : IsGenericQuantumParameter q)

local notation "𝐟[" h "]" => fun j =>
  kashiwaraF D q _ j (IsIntegrable.isIntegrableAlong h (singleton j)) (hq.pow (D.symmetrizer_pos j))
local notation "𝐞[" h "]" => fun j =>
  kashiwaraE D q _ j (IsIntegrable.isIntegrableAlong h (singleton j)) (hq.pow (D.symmetrizer_pos j))

variable {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O K] [Module O M] [IsScalarTower O K M]
  [Module O N] [IsScalarTower O K N] {t : O} {L₁ : Submodule O M} {B₁ : Set M}
  {L₂ : Submodule O N} {B₂ : Set N}

omit [Module O M] [IsScalarTower O K M] [Module O N] [IsScalarTower O K N] [IsLocalRing O] in
include hq in
private theorem IsKashiwaraString.isTensorStringF {v : ℕ → M} {u : ℕ → N} {l m : ℕ}
    (hv : IsKashiwaraString D q M i v m) (hu : IsKashiwaraString D q N i u l) {s : O}
    (hs : algebraMap O K s = q ^ D.symmetrizer i) :
    IsTensorStringF (algebraMap O K s)⁻¹ m (fun a b => tmul K U (v b) (u a))
      (Algebra.lsmul K K (Tensor K U M N) (normalizedF D q i)) := by
  obtain ⟨hx, -, hm⟩ := hv
  obtain ⟨-, -, -⟩ := hu
  rw [hs]
  exact isTensorStringF_normalizedF (hq.pow (D.symmetrizer_pos i)) hx hm

omit [Module O M] [IsScalarTower O K M] [Module O N] [IsScalarTower O K N] [IsLocalRing O] in
private theorem IsKashiwaraString.isOperatorString_tensorHighestVector {v : ℕ → M} {u : ℕ → N}
    {l m : ℕ} (hv : IsKashiwaraString D q M i v m) (hu : IsKashiwaraString D q N i u l) {s : O}
    (hs : algebraMap O K s = q ^ D.symmetrizer i) (k : ℕ) (hkl : k ≤ l) (hkm : k ≤ m) :
    IsOperatorString (𝐟[hM.tensor hN] i) (𝐞[hM.tensor hN] i)
      (fun n => quantumDividedPower (algebraMap O K s)⁻¹
        (Algebra.lsmul K K (Tensor K U M N) (normalizedF D q i)) n
          (tensorHighestVector (algebraMap O K s)⁻¹ l m k fun a b => tmul K U (v b) (u a)))
      (l + m - 2 * k) := by
  obtain ⟨hx, hex, hm⟩ := hv
  obtain ⟨hy, hey, hl⟩ := hu
  rw [hs]
  exact QuantizedEnvelopingAlgebra.isOperatorString_tensorHighestVector
    (hq.pow (D.symmetrizer_pos i)) hx hm hex hy hl hey _ hkl hkm

/-- If `q` is generic and lies in the maximal ideal of `O`, then the products `v b ⊗ u a` of the
members of two strings satisfy Kashiwara's rule. -/
private theorem satisfiesTensorRule_kashiwara (htq : algebraMap O K t = q) (ht : t ∈ maximalIdeal O)
    (h₁ : IsCrystalBasis 𝐟[hM] 𝐞[hM] (weightSpace D q M) L₁ B₁)
    (h₂ : IsCrystalBasis 𝐟[hN] 𝐞[hN] (weightSpace D q N) L₂ B₂) :
    SatisfiesTensorRule (Tensor.mk K U M N) L₁ L₂ (IsKashiwaraString D q M)
      (IsKashiwaraString D q N) 𝐟[hM] 𝐞[hM] 𝐟[hN] 𝐞[hN] 𝐟[hM.tensor hN] 𝐞[hM.tensor hN] := by
  -- The parameter of the tensor ladder is the inverse of the image of `t ^ dᵢ ∈ 𝔪`.
  have hs (i : ι) : algebraMap O K (t ^ D.symmetrizer i) = q ^ D.symmetrizer i := by
    rw [map_pow, htq]
  have hs0 (i : ι) : algebraMap O K (t ^ D.symmetrizer i) ≠ 0 :=
    hs i ▸ (hq.pow (D.symmetrizer_pos i)).ne_zero
  have hsm (i : ι) : t ^ D.symmetrizer i ∈ maximalIdeal O :=
    Ideal.pow_mem_of_mem _ ht _ (D.symmetrizer_pos i)
  refine ⟨fun i v m u l hv' hu' hv₀ hu₀ b _ a _ => ?_,
    fun i v m u l hv' hu' hv₀ hu₀ b hb a ha => ?_⟩
  all_goals
    have hv := (hv'.isWeightString hM hq).isOperatorString
    have hu := (hu'.isWeightString hN hq).isOperatorString
    have hle : Submodule.span O (Set.range fun r : ℕ × ℕ => tmul K U (v r.2) (u r.1)) ≤
        Submodule.map₂ (LinearMap.restrictScalars₁₂ O O (Tensor.mk K U M N)) L₁ L₂ := by
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun r => ?_)
      simpa using Submodule.apply_mem_map₂ (LinearMap.restrictScalars₁₂ O O (Tensor.mk K U M N))
        (h₁.string_mem hv hv₀ r.2) (h₂.string_mem hu hu₀ r.1)
    have hp (a b : ℕ) (hab : l < a ∨ m < b) : tmul K U (v b) (u a) = 0 := by
      rcases hab with h | h
      · rw [hu.eq_zero a h, tmul_zero]
      · rw [hv.eq_zero b h, zero_tmul]
    have hF := hv'.isTensorStringF hq hu' (hs i)
    have hGH := hv'.isOperatorString_tensorHighestVector hM hN hq hu' (hs i)
    simp only [Tensor.mk_apply]
    refine Submodule.smul_mono le_rfl hle ?_
  · rw [hv.left_apply_eq, hu.left_apply_eq]
    exact hF.lowering_apply_sub_ite_mem hp (hs0 i) (hsm i)
      (fun k hkl hkm => (hGH k hkl hkm).left_apply_eq) a b
  · convert hF.raising_apply_sub_ite_mem hp (hs0 i) (hsm i)
      (fun k hkl hkm => by simpa using (hGH k hkl hkm).right_apply_zero)
      (fun k hkl hkm => (hGH k hkl hkm).right_apply_succ) ha b using 2
    split_ifs with hab hb0
    · rw [hb0, hv.right_apply_zero, zero_tmul]
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
      rw [hv.right_apply_succ b hb, Nat.succ_sub_one]
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      rw [hu.right_apply_succ a ha, Nat.succ_sub_one]

/-- **Kashiwara's tensor product theorem.** Let `O` be a local ring with fraction field `K` and
`q` generic and in the maximal ideal of `O`. If `(L₁, B₁)` and `(L₂, B₂)` are crystal bases of the
integrable modules `M` and `N` for Kashiwara's operators, then the `O`-span `L₁ ⊗ L₂` of the
products `x ⊗ y` with `x ∈ L₁` and `y ∈ L₂`, together with the set of all `b₁ ⊗ b₂`, is a crystal
basis of `M ⊗ N`. -/
theorem _root_.TauCeti.IsCrystalBasis.tensor_kashiwara (htq : algebraMap O K t = q)
    (ht : t ∈ maximalIdeal O)
    (h₁ : IsCrystalBasis 𝐟[hM] 𝐞[hM] (weightSpace D q M) L₁ B₁)
    (h₂ : IsCrystalBasis 𝐟[hN] 𝐞[hN] (weightSpace D q N) L₂ B₂) :
    IsCrystalBasis 𝐟[hM.tensor hN] 𝐞[hM.tensor hN] (weightSpace D q (Tensor K U M N))
      (Submodule.map₂ ((Tensor.mk K U M N).restrictScalars₁₂ O O) L₁ L₂)
      (Set.image2 (tmul K U) B₁ B₂) := by
  have h := h₁.tensor (fun _ _ _ hv => (hv.isWeightString hM hq).isOperatorString)
    (fun i _ _ hx => hM.isStringSum_isKashiwaraString hq i hx) h₂
    (fun _ _ _ hv => (hv.isWeightString hN hq).isOperatorString)
    (fun i _ _ hx => hN.isStringSum_isKashiwaraString hq i hx)
    (satisfiesTensorRule_kashiwara hM hN hq htq ht h₁ h₂) (Tensor.isTensorProduct_mk K U M N)
    (P := weightSpace D q (Tensor K U M N))
    (fun _ _ _ hx _ hy => by simpa using tmul_mem_weightSpace hx hy)
  simpa only [Tensor.mk_apply] using h

/-- **The crystal of `M ⊗ N` is the tensor product of the crystals of `M` and `N`**, for integrable
modules `M` and `N` with crystal bases for Kashiwara's operators, over a local ring `O` with
fraction field `K`, and `q` generic and in the maximal ideal of `O`. The isomorphism maps `(b₁, b₂)`
to `b₁ ⊗ b₂`. -/
noncomputable def IsIntegrable.tensorKashiwaraCrystalIso (htq : algebraMap O K t = q)
    (ht : t ∈ maximalIdeal O)
    (h₁ : IsCrystalBasis 𝐟[hM] 𝐞[hM] (weightSpace D q M) L₁ B₁)
    (h₂ : IsCrystalBasis 𝐟[hN] 𝐞[hN] (weightSpace D q N) L₂ B₂) :
    KashiwaraCrystal.StrictIso ((hM.kashiwaraCrystal hq h₁).tensor (hN.kashiwaraCrystal hq h₂))
      ((hM.tensor hN).kashiwaraCrystal hq (h₁.tensor_kashiwara hM hN hq htq ht h₂)) :=
  (h₁.tensorStrictIso (D := D) (iSupIndep_weightSpace hq)
    (fun _ _ _ hx => kashiwaraE_mem_weightSpace _ _ hx)
    (fun _ _ _ hv => hv.isWeightString hM hq)
    (fun i _ _ hx => hM.isStringSum_isKashiwaraString hq i hx) h₂ (iSupIndep_weightSpace hq)
    (fun _ _ _ hx => kashiwaraE_mem_weightSpace _ _ hx)
    (fun _ _ _ hv => hv.isWeightString hN hq)
    (fun i _ _ hx => hN.isStringSum_isKashiwaraString hq i hx)
    (satisfiesTensorRule_kashiwara hM hN hq htq ht h₁ h₂) (Tensor.isTensorProduct_mk K U M N)
    (iSupIndep_weightSpace hq) (fun _ _ _ hx => kashiwaraE_mem_weightSpace _ _ hx)
    (fun _ _ _ hx _ hy => by simpa using tmul_mem_weightSpace hx hy)).trans <|
  -- The two descriptions of the set `B₁ ⊗ B₂`, by `Tensor.mk` and by `tmul`, are equal.
  IsCrystalBasis.strictIso _ (iSupIndep_weightSpace hq)
    (fun _ _ _ hx => kashiwaraE_mem_weightSpace _ _ hx) _ _ (iSupIndep_weightSpace hq)
    (fun _ _ _ hx => kashiwaraE_mem_weightSpace _ _ hx)
    (Set.equivOfEq (Set.image2_congr' (Tensor.mk_apply K U M N))) (fun _ _ hb => by simpa using hb)
    fun _ _ _ => by simp

/-- The isomorphism `tensorKashiwaraCrystalIso` maps `(b₁, b₂)` to `b₁ ⊗ b₂`. -/
@[simp]
theorem IsIntegrable.coe_tensorKashiwaraCrystalIso_apply (htq : algebraMap O K t = q)
    (ht : t ∈ maximalIdeal O)
    (h₁ : IsCrystalBasis 𝐟[hM] 𝐞[hM] (weightSpace D q M) L₁ B₁)
    (h₂ : IsCrystalBasis 𝐟[hN] 𝐞[hN] (weightSpace D q N) L₂ B₂) (b : B₁ × B₂) :
    (hM.tensorKashiwaraCrystalIso hN hq htq ht h₁ h₂ b : Tensor K U M N) =
      tmul K U (b.1 : M) (b.2 : N) := by
  rw [IsIntegrable.tensorKashiwaraCrystalIso, KashiwaraCrystal.StrictIso.trans_apply,
    IsCrystalBasis.strictIso_apply, Set.equivOfEq_apply, IsCrystalBasis.coe_tensorStrictIso_apply,
    Tensor.mk_apply]

end TauCeti.QuantizedEnvelopingAlgebra
