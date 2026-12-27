/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ChevalleyTwist
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Crystal.Basis
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Dual

/-!
# Lusztig's operators and crystal bases of the Chevalley twist

Let `M` be a module over the quantized enveloping algebra `U`, integrable along `i`, with `qᵢ`
generic, and let `^ωM` be its twist by the Chevalley involution `ω`, which exchanges `Eᵢ` with `Fᵢ`
and `K_y` with `K_(-y)`. Lusztig's operators `lusztigF` and `lusztigE` of `^ωM` are the operators
`lusztigE` and `lusztigF` of `M`: if `Eᵢ u = 0` for a vector `u` of weight `λ`, and `p = ⟨λ, hᵢ⟩`,
then `Fᵢ^(n) u = Eᵢ^(p-n) (Fᵢ^(p) u)` for `n ≤ p`, so the strings of `^ωM` are those of `M` read
from the lowest vectors.

So a crystal basis of `M` for Lusztig's operators is the same as one of `^ωM`, and for integrable
`M` the crystal of `^ωM` is the dual of the crystal of `M`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.chevalleyTwistStrictIso`: the strict isomorphism
  from the dual of the crystal of `M` to the crystal of `^ωM`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.lusztigF_chevalleyTwist`,
  `TauCeti.QuantizedEnvelopingAlgebra.lusztigE_chevalleyTwist`: Lusztig's operators of `^ωM`.
* `TauCeti.QuantizedEnvelopingAlgebra.isCrystalBasis_chevalleyTwist_lusztig_iff`: crystal bases of
  `^ωM` and of `M`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  3.1.3 and Chapter 16.
* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §7.4.
-/

public section

open _root_.Module IsLocalRing

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

local notation "ω" => chevalleyTwist D q M

/-! ### The operators -/

section Operators

variable {i : ι} (hM : IsIntegrableAlong D q M {i})
  (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
  (hM' : IsIntegrableAlong D q (ChevalleyTwist D q M) {i})

local notation "F^(" n ")" => quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n

section String

variable {lam : X} {u : M} {p : ℕ} (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0)
  (hp : D.pairing lam (D.coroot i) = p)
include hgen hu he hp

/-- Let `w = Fᵢ^(p) u` be the lowest vector of the string of `u`. In the twist,
`Fᵢ^(m) w = Fᵢ^(n) u` for `n + m = p`, where the right side is formed in `M`. -/
private theorem quantumDividedPower_f_smul_lowest {n m : ℕ} (hnm : n + m = p) :
    F^(m) • ω (F^(p) • u) = ω (F^(n) • u) := by
  obtain rfl : m = p - n := by omega
  rw [smul_chevalleyTwist, map_quantumDividedPower, chevalleyInvolution_f,
    quantumDividedPower_e_sub_smul_quantumDividedPower_f_smul i hu he hp
      (quantumFactorial_ne_zero hgen p) (by omega)]

include hM in
/-- In the twist, the lowest vector `w = Fᵢ^(p) u` of the string of `u` is killed by `Eᵢ` and has a
weight `μ` with `⟨μ, hᵢ⟩ = p`. So the `Fᵢ^(k) w` are a string for the operators of the twist. -/
private theorem isOperatorString_lowest :
    IsOperatorString (lusztigF D q (ChevalleyTwist D q M) i hM' hgen)
      (lusztigE D q (ChevalleyTwist D q M) i hM' hgen) (fun k => F^(k) • ω (F^(p) • u)) p := by
  refine hM'.isOperatorString_lusztig hgen (lam := -(lam - p • D.root i)) ?_ ?_ ?_
  · rw [chevalleyTwist_mem_weightSpace_iff, neg_neg]
    exact quantumDividedPower_f_smul_mem_weightSpace hu i p _
  · have h := f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen hu he (hM.exists_pow_f_smul_eq_zero rfl u)
    rw [hp, show ((p : ℤ) + 1).toNat = p + 1 by omega] at h
    rw [smul_chevalleyTwist, chevalleyInvolution_e, quantumDividedPower_def, smul_assoc, smul_comm,
      ← mul_smul, ← pow_succ', h, smul_zero, map_zero]
  · rw [map_neg, LinearMap.neg_apply, D.pairing_sub_nsmul_root_coroot_self, hp]
    ring

end String

/-- **Lusztig's lowering operator of the twist** is the raising operator of `M`, for `M` and its
twist integrable along `i` and generic `qᵢ`. -/
theorem lusztigF_chevalleyTwist (x : M) :
    lusztigF D q (ChevalleyTwist D q M) i hM' hgen (ω x) = ω (lusztigE D q M i hM hgen x) := by
  refine LinearMap.congr_fun (hM.linearMap_ext hgen (g := lusztigF D q _ i hM' hgen ∘ₗ
    (ω).toLinearMap) (h := (ω).toLinearMap ∘ₗ lusztigE D q M i hM hgen)
    fun lam u n m hu he hnm => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hp : D.pairing lam (D.coroot i) = (n + m : ℕ) := by exact_mod_cast hnm
  have hs := isOperatorString_lowest hM hgen hM' hu he hp
  rw [← quantumDividedPower_f_smul_lowest hgen hu he hp rfl]
  refine (hs.left_apply_eq m).trans ?_
  cases n with
  | zero =>
    rw [quantumDividedPower_zero, one_smul, lusztigE_eq_zero_of_e_smul_eq_zero hM hgen he, map_zero]
    exact hs.eq_zero (m + 1) (by omega)
  | succ n =>
    rw [lusztigE_quantumDividedPower_succ_smul hM hgen hu he (by omega)]
    exact quantumDividedPower_f_smul_lowest hgen hu he hp (by omega)

/-- **Lusztig's raising operator of the twist** is the lowering operator of `M`, for `M` and its
twist integrable along `i` and generic `qᵢ`. -/
theorem lusztigE_chevalleyTwist (x : M) :
    lusztigE D q (ChevalleyTwist D q M) i hM' hgen (ω x) = ω (lusztigF D q M i hM hgen x) := by
  refine LinearMap.congr_fun (hM.linearMap_ext hgen (g := lusztigE D q _ i hM' hgen ∘ₗ
    (ω).toLinearMap) (h := (ω).toLinearMap ∘ₗ lusztigF D q M i hM hgen)
    fun lam u n m hu he hnm => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hp : D.pairing lam (D.coroot i) = (n + m : ℕ) := by exact_mod_cast hnm
  have hs := isOperatorString_lowest hM hgen hM' hu he hp
  rw [lusztigF_quantumDividedPower_smul hM hgen he,
    ← quantumDividedPower_f_smul_lowest hgen hu he hp rfl]
  cases m with
  | zero =>
    refine hs.right_apply_zero.trans ?_
    rw [quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero i hgen hu he
      (hM.exists_pow_f_smul_eq_zero rfl u) (by omega), map_zero]
  | succ m =>
    exact (hs.right_apply_succ m (by omega)).trans
      (quantumDividedPower_f_smul_lowest hgen hu he hp (by omega))

end Operators

/-! ### Crystal bases -/

section CrystalBasis

variable {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O K] [Module O M] [IsScalarTower O K M]
  [Module O (ChevalleyTwist D q M)] [IsScalarTower O K (ChevalleyTwist D q M)]
  {L : Submodule O M} {B : Set M}

/-- **Crystal bases of the twist.** Let `M` and its twist be integrable along the simple roots
`g k`, with `q_(g k)` generic. Then `(L, B)` is a crystal basis of the twist for Lusztig's operators
at the `g k` if and only if it is one of `M`. Here `L` and `B` are transported along the identity
map from `M` to its twist. -/
theorem isCrystalBasis_chevalleyTwist_lusztig_iff {κ : Type*} {g : κ → ι}
    (hM : ∀ k, IsIntegrableAlong D q M {g k})
    (hM' : ∀ k, IsIntegrableAlong D q (ChevalleyTwist D q M) {g k})
    (hgen : ∀ k, IsGenericQuantumParameter (q ^ D.symmetrizer (g k))) :
    IsCrystalBasis (fun k => lusztigF D q (ChevalleyTwist D q M) (g k) (hM' k) (hgen k))
        (fun k => lusztigE D q (ChevalleyTwist D q M) (g k) (hM' k) (hgen k))
        (weightSpace D q (ChevalleyTwist D q M))
        (L.map ((ω).restrictScalars O).toLinearMap) (ω '' B) ↔
      IsCrystalBasis (fun k => lusztigF D q M (g k) (hM k) (hgen k))
        (fun k => lusztigE D q M (g k) (hM k) (hgen k)) (weightSpace D q M) L B := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (h.symm.of_forall_exists_le
      (P' := fun mu => weightSpace D q (ChevalleyTwist D q M) (-mu))
      fun mu => ⟨-mu, by rw [neg_neg]⟩).map (ω).symm
        (F' := fun k => lusztigF D q M (g k) (hM k) (hgen k))
        (E' := fun k => lusztigE D q M (g k) (hM k) (hgen k)) (P' := weightSpace D q M)
        (fun k x => by
          obtain ⟨x, rfl⟩ := (ω).surjective x
          rw [lusztigE_chevalleyTwist (hM k), LinearEquiv.symm_apply_apply,
            LinearEquiv.symm_apply_apply])
        (fun k x => by
          obtain ⟨x, rfl⟩ := (ω).surjective x
          rw [lusztigF_chevalleyTwist (hM k), LinearEquiv.symm_apply_apply,
            LinearEquiv.symm_apply_apply])
        fun mu x hx => by
          obtain ⟨x, rfl⟩ := (ω).surjective x
          rw [chevalleyTwist_mem_weightSpace_iff, neg_neg] at hx
          rwa [LinearEquiv.symm_apply_apply]
    have hL : (L.map ((ω).restrictScalars O).toLinearMap).map
        ((ω).symm.restrictScalars O).toLinearMap = L := by
      ext x
      simp [Submodule.mem_map]
    have hB : (ω).symm '' (ω '' B) = B := by simp [Set.image_image]
    rwa [hL, hB] at h1
  · exact (h.symm.of_forall_exists_le (P' := fun mu => weightSpace D q M (-mu))
      fun mu => ⟨-mu, by rw [neg_neg]⟩).map ω
        (fun k x => (lusztigF_chevalleyTwist (hM k) (hgen k) (hM' k) x).symm)
        (fun k x => (lusztigE_chevalleyTwist (hM k) (hgen k) (hM' k) x).symm)
        fun _ _ hx => chevalleyTwist_mem_weightSpace_iff.mpr hx

/-! ### The crystal of the twist -/

section Crystal

variable (hM : IsIntegrable D q M) (hq : IsGenericQuantumParameter q)
  (h : IsCrystalBasis
    (fun j => lusztigF D q M j (hM.isIntegrableAlong {j}) (hq.pow (D.symmetrizer_pos j)))
    (fun j => lusztigE D q M j (hM.isIntegrableAlong {j}) (hq.pow (D.symmetrizer_pos j)))
    (weightSpace D q M) L B)
  {L' : Submodule O (ChevalleyTwist D q M)} {B' : Set (ChevalleyTwist D q M)}
  (h' : IsCrystalBasis
    (fun j => lusztigF D q (ChevalleyTwist D q M) j (hM.chevalleyTwist.isIntegrableAlong {j})
      (hq.pow (D.symmetrizer_pos j)))
    (fun j => lusztigE D q (ChevalleyTwist D q M) j (hM.chevalleyTwist.isIntegrableAlong {j})
      (hq.pow (D.symmetrizer_pos j)))
    (weightSpace D q (ChevalleyTwist D q M)) L' B')

/-- **The crystal of the twist is the dual crystal.** Let `M` be integrable and `q` generic, let
`(L, B)` be a crystal basis of `M` for Lusztig's operators, and let `(L', B')` be a crystal basis of
the twist, equal to `(L, B)` under the identity map from `M` to its twist. This map is a strict
isomorphism from the dual of the crystal of `(L, B)` to the crystal of `(L', B')`. -/
noncomputable def IsIntegrable.chevalleyTwistStrictIso
    (hL : L.map ((ω).restrictScalars O).toLinearMap = L') (hB : ∀ x, x ∈ B ↔ ω x ∈ B') :
    KashiwaraCrystal.StrictIso (hM.lusztigCrystal hq h).dual
      (hM.chevalleyTwist.lusztigCrystal hq h') :=
  (hM.isSeminormal_lusztigCrystal hq h).dual.isUpperSeminormal.strictIso
    (hM.chevalleyTwist.isSeminormal_lusztigCrystal hq h').isUpperSeminormal
    ((ω).toEquiv.subtypeEquiv hB)
    (fun b => h'.crystal_wt_eq _ _ _ <| chevalleyTwist_mem_weightSpace_iff.mpr <| by
      rw [KashiwaraCrystal.dual_wt, neg_neg]
      exact h.mem_crystal_wt _ _ _ b)
    fun i b => by
      have hmem (x : M) : ω x ∈ maximalIdeal O • L' ↔ x ∈ maximalIdeal O • L := by
        rw [← hL, ← Submodule.map_smul'', Submodule.mem_map]
        exact ⟨fun ⟨y, hy, hyx⟩ => (ω).injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
      refine Option.ext fun c => ?_
      obtain ⟨c, rfl⟩ := ((ω).toEquiv.subtypeEquiv hB).surjective c
      rw [h'.crystal_e_eq_some_iff, KashiwaraCrystal.dual_e, Option.map_eq_some_iff]
      simp only [EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
      have key := hmem (lusztigF D q M i (hM.isIntegrableAlong {i})
        (hq.pow (D.symmetrizer_pos i)) b - c)
      rw [map_sub, ← lusztigE_chevalleyTwist _ _ (hM.chevalleyTwist.isIntegrableAlong {i})] at key
      -- The values of the bijection `B ≃ B'` are the images under `ω`, by definition.
      exact key.trans (h.crystal_f_eq_some_iff _ _ _).symm

/-- The strict isomorphism is the identity map from `M` to its twist. -/
@[simp]
theorem IsIntegrable.chevalleyTwistStrictIso_apply
    (hL : L.map ((ω).restrictScalars O).toLinearMap = L') (hB : ∀ x, x ∈ B ↔ ω x ∈ B') (b : B) :
    (hM.chevalleyTwistStrictIso hq h h' hL hB b : ChevalleyTwist D q M) = ω b := by
  rw [IsIntegrable.chevalleyTwistStrictIso, KashiwaraCrystal.IsUpperSeminormal.strictIso_apply]
  rfl

end Crystal

end CrystalBasis

end TauCeti.QuantizedEnvelopingAlgebra
