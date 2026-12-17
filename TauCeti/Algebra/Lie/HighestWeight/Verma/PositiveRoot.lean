/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Verma.SimpleRoot
public import TauCeti.Algebra.Lie.Weights.Integrality
public import TauCeti.LinearAlgebra.RootSystem.Positive
-- Non-public: the remaining imports are used only in proofs.
import TauCeti.Algebra.Lie.HighestWeight.Integrability
import TauCeti.Algebra.Lie.Submodule.LocallyFinite
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import Mathlib.RingTheory.Finiteness.Nilpotent

/-!
# Verma's theorem for integral weights

Let `lam` be a weight of a split semisimple Lie algebra and `α` a positive root such that
`⟨lam + ρ, α^∨⟩ = n` is a natural number, so that the dot reflection `sα ⬝ lam = lam - n α` lies
below `lam`. **Verma's theorem** says that the Verma module `M(sα ⬝ lam)` then embeds in `M(lam)`.
For a simple root this is the embedding of
`TauCeti/Algebra/Lie/HighestWeight/Verma/SimpleRoot.lean`. This file proves the theorem for every
positive root when `lam` is integral.

The proof moves `α` to a simple root along simple reflections. Two facts about a simple root `αᵢ`
drive it.

* If `w ∈ M(lam)` is a highest weight vector of weight `mu` and `⟨mu + ρ, αᵢ^∨⟩ = s` is a natural
  number, then `fᵢ^s w` is a highest weight vector of weight `sᵢ ⬝ mu`
  (`TauCeti.IsHighestWeightVector.pow_toEnd_dotAction_ofIdx`). Lowering is injective on a Verma
  module, because `U(n⁻)` is a domain (`TauCeti.VermaModule.pow_toEnd_apply_ne_zero`).
* Then `M(sᵢ ⬝ lam)` also has a highest weight vector of weight `sᵢ ⬝ mu`
  (`TauCeti.IsHighestWeightVector.exists_isHighestWeightVector_dotAction_ofIdx`). If `lam (αᵢ^∨)`
  is a natural number, `M(sᵢ ⬝ lam)` embeds in `M(lam)` and `fᵢ^s w` lies in its image: some power
  `fᵢ^t w` does, since `fᵢ` acts locally nilpotently on the quotient, and the raising operator
  `eᵢ` lowers the exponent `t` down to `s`. Otherwise `M(lam)` embeds in `M(sᵢ ⬝ lam)`.

A positive root `α` that is not simple is reflected by a simple root `αᵢ` on which `sα (lam + ρ)`
pairs negatively. This lowers the number of positive roots on which `sα (lam + ρ)` pairs
negatively. The two facts above carry the embedding back from `sᵢ ⬝ lam` to `lam`.

Verma's theorem also holds for weights that are not integral, but that case needs a density
argument over the weights and is not proved here.

## Main results

* `TauCeti.IsHighestWeightVector.pow_toEnd_dotAction_ofIdx`: lowering a highest weight vector of a
  Verma module along a simple root.
* `TauCeti.IsHighestWeightVector.exists_isHighestWeightVector_dotAction_ofIdx`: highest weight
  vectors move along a simple reflection.
* `TauCeti.exists_isHighestWeightVector_dotAction_ofIdx`: **Verma's theorem for integral weights**,
  as a highest weight vector of weight `sα ⬝ lam` in `M(lam)`.
* `TauCeti.exists_injective_dotAction_ofIdx`: the same, as an embedding `M(sα ⬝ lam) ↪ M(lam)`.

## References

* D.-N. Verma, *Structure of certain induced representations of complex semisimple Lie algebras*,
  Bull. Amer. Math. Soc. 74 (1968), 160–166.
* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  Proposition 4.5 and Theorem 4.6.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module RootPairing

universe u v w

/-! ### Simple reflections and positive roots -/

section RootPairing

variable {ι R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] {P : _root_.RootPairing ι R V W} {b : P.Base} [CharZero R] [Finite ι] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced]

open scoped Classical in
/-- Reflecting `x` in a simple root `β` with `⟨x, β^∨⟩ ∉ ℕ` and `⟨sβ x, β^∨⟩ ∈ ℕ` removes `β` from
the positive roots whose coroots pair with `x` outside `ℕ`, and permutes the others. -/
private theorem card_filter_reflection_add_one {β : ι} (hβ : β ∈ b.support) {x : V}
    (hx : ∀ m : ℕ, P.coroot' β x ≠ m) {m : ℕ} (hm : P.coroot' β (P.reflection β x) = m) :
    ((posRootsFinset P b).filter fun γ ↦ ∀ m : ℕ, P.coroot' γ (P.reflection β x) ≠ m).card + 1 =
      ((posRootsFinset P b).filter fun γ ↦ ∀ m : ℕ, P.coroot' γ x ≠ m).card := by
  have hβpos : β ∈ posRootsFinset P b :=
    (mem_posRootsFinset P b β).mpr (support_subset_posRoots P b hβ)
  simp only [Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ hβpos, ← Finset.add_sum_erase _ _ hβpos,
    ite_eq_right fun h ↦ h m hm, ite_eq_left hx]
  simp_rw [coroot'_reflection]
  rw [sum_posRootsFinset_erase_comp_reflectionPerm P b hβ
    fun γ ↦ if ∀ m : ℕ, P.coroot' γ x ≠ m then 1 else 0]
  ring

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
variable [Invertible (2 : R)] in
/-- The dot reflection in any root, on the `ρ`-shift: `sα ⬝ x + ρ = sα (x + ρ)`. -/
private theorem dotAction_ofIdx_add_weylVector (α : ι) (x : V) :
    dotAction P b (RootPairing.weylGroup.ofIdx P α) x + weylVector P b =
      P.reflection α (x + weylVector P b) := by
  rw [dotAction_add_weylVector, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul]

end RootPairing

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base} {lam mu : Dual K H}

/-! ### Lowering along a simple root -/

section Module

variable {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] {v : M}

/-- **Lowering past a Lie submodule.** Let `v` be a highest weight vector of weight `mu` with
`mu (αᵢ^∨) + 1 = s` a natural number, and let `(h, e, f)` be an `sl₂`-triple of the positive root
`αᵢ`. If `f^{s+k} v` lies in a Lie submodule `N`, then so does `f^s v`: the raising operator `e`
carries `f^{t+1} v` to a nonzero multiple of `f^t v` for every `t ≥ s`. -/
private theorem pow_toEnd_mem_of_pow_toEnd_add_mem (N : LieSubmodule K L M)
    (hv : IsHighestWeightVector b mu v) {i : H.root}
    (hi : i ∈ posRoots (IsKilling.rootSystem H) b) {s : ℕ}
    (hs : mu ((IsKilling.rootSystem H).coroot i) + 1 = s) {h e f : L} (ht : IsSl2Triple h e f)
    (he : e ∈ rootSpace H ((i : Weight K H L) : H → K))
    (hf : f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) (k : ℕ)
    (hk : ((toEnd K L M f) ^ (s + k)) v ∈ N) : ((toEnd K L M f) ^ s) v ∈ N := by
  have hP := hv.hasPrimitiveVectorWith hi ht he hf
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    apply ih
    have h1 := N.lie_mem (x := e) hk
    rw [← add_assoc, hP.lie_e_pow_succ_toEnd_f] at h1
    refine (Submodule.smul_mem_iff (N : Submodule K M) (mul_ne_zero ?_ ?_)).mp h1
    · exact_mod_cast (s + k).succ_ne_zero
    · rw [show mu ((IsKilling.rootSystem H).coroot i) = (s : K) - 1 by linear_combination hs]
      push_cast
      intro h0
      have hk1 : ((k : ℕ) : K) + 1 = 0 := by linear_combination -h0
      exact_mod_cast k.succ_ne_zero (by exact_mod_cast hk1)

end Module

/-! ### Highest weight vectors of Verma modules -/

/-- Highest weight vectors of Verma modules compose: if `M(lam)` has a highest weight vector of
weight `mu` and `M(mu)` has one of weight `nu`, then `M(lam)` has one of weight `nu`. -/
private theorem exists_isHighestWeightVector_trans {nu : Dual K H}
    (h₁ : ∃ w : VermaModule b lam, IsHighestWeightVector b mu w)
    (h₂ : ∃ u : VermaModule b mu, IsHighestWeightVector b nu u) :
    ∃ w : VermaModule b lam, IsHighestWeightVector b nu w := by
  obtain ⟨w, hw⟩ := h₁
  obtain ⟨u, hu⟩ := h₂
  exact ⟨_, hu.map _ fun h ↦ hu.ne_zero (hw.injective_lift (h.trans (map_zero _).symm))⟩

/-- **The singular vector below a highest weight vector of a Verma module.** Let `w ∈ M(lam)` be a
highest weight vector of weight `mu`, let `αᵢ` be a simple root with `⟨mu + ρ, αᵢ^∨⟩ = s` a natural
number, and let `f` be a nonzero vector of the root space of `-αᵢ`. Then `f^s w` is a highest
weight vector of weight `sᵢ ⬝ mu`. -/
theorem IsHighestWeightVector.pow_toEnd_dotAction_ofIdx {w : VermaModule b lam}
    (hw : IsHighestWeightVector b mu w) {i : H.root} (hi : i ∈ b.support) {s : ℕ}
    (hs : (IsKilling.rootSystem H).coroot' i (mu + weylVector (IsKilling.rootSystem H) b) = s)
    {f : L} (hf : f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K)) (hf0 : f ≠ 0) :
    IsHighestWeightVector b (dotAction (IsKilling.rootSystem H) b
        (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) i) mu)
      (((toEnd K L (VermaModule b lam) f) ^ s) w) := by
  rw [coroot'_add_weylVector _ b hi] at hs
  rcases s with _ | k
  · rw [(dotAction_ofIdx_eq_self_iff _ b hi mu).mpr (by push_cast at hs; linear_combination hs),
      pow_zero, one_apply_eq_self]
    exact hw
  have hk : mu ((IsKilling.rootSystem H).coroot i) = (k : K) := by
    rw [← rootSystem_coroot'_apply]
    push_cast at hs
    linear_combination hs
  have hfneg : f ∈ negativeNilradical H b :=
    mem_negativeNilradical_of_mem_rootSpace H b (neg_mem_negRoots_of_mem_posRoots b
      (support_subset_posRoots (IsKilling.rootSystem H) b hi)) hf
  rw [dotAction_ofIdx _ b hi, rootSystem_coroot'_apply, hk, ← Nat.cast_add_one,
    Nat.cast_smul_eq_nsmul]
  exact hw.pow_toEnd_of_ne_zero hi hk hf
    (VermaModule.pow_toEnd_apply_ne_zero hfneg hf0 hw.ne_zero _)

/-- Some power of a lowering vector `f` of a simple root `αᵢ` carries every vector of `M(lam)` into
the image of `M(sᵢ ⬝ lam)`. The quotient is generated by the image of `v_lam`, which `f^{n+1}`
kills, and `f` acts locally nilpotently on `L`. -/
private theorem exists_pow_toEnd_mem_range_simpleRootVermaHom {i : H.root} (hi : i ∈ b.support)
    {n : ℕ} (hn : lam ((IsKilling.rootSystem H).coroot i) = (n : K)) {f : L}
    (hf : f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K))
    (m : VermaModule b lam) :
    ∃ t : ℕ, ((toEnd K L (VermaModule b lam) f) ^ t) m ∈ (simpleRootVermaHom hi hn f hf).range := by
  set N := (simpleRootVermaHom hi hn f hf).range
  have had : IsNilpotent (ad K L f) := LieAlgebra.isNilpotent_ad_of_mem_rootSpace H
    (χ := ⇑(-(i : Weight K H L))) (H.isNonZero_coe_root i).neg hf
  have hgen :
      LieSubmodule.lieSpan K L {LieSubmodule.Quotient.mk' N (vermaGenerator b lam)} = ⊤ := by
    rw [← Set.image_singleton, ← LieSubmodule.map_lieSpan,
      show LieSubmodule.lieSpan K L {vermaGenerator b lam} = ⊤ from
        UniversalEnvelopingAlgebra.lieSpan_cyclicGenerator_eq_top _,
      LieModuleHom.map_top, LieSubmodule.Quotient.range_mk']
  have hk₀ :
      ((toEnd K L _ f) ^ (n + 1)) (LieSubmodule.Quotient.mk' N (vermaGenerator b lam)) = 0 := by
    rw [LieModule.toEnd_pow_apply_map, LieSubmodule.Quotient.mk_eq_zero,
      ← simpleRootVermaHom_apply_vermaGenerator hi hn f hf]
    exact (LieModuleHom.mem_range _ _).mpr ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := exists_pow_toEnd_eq_zero_of_lieSpan_singleton_eq_top
    (Module.End.isNilpotent_iff_of_finite.mp had) hgen hk₀ (LieSubmodule.Quotient.mk' N m)
  exact ⟨t, by rwa [LieModule.toEnd_pow_apply_map, LieSubmodule.Quotient.mk_eq_zero] at ht⟩

/-- Highest weight vectors move along a simple reflection `sᵢ` when `lam (αᵢ^∨) = n` is a natural
number: `M(sᵢ ⬝ lam)` then embeds in `M(lam)`, and the lowered vector lies in its image. -/
private theorem exists_isHighestWeightVector_dotAction_ofIdx_of_natCast
    {w : VermaModule b lam} (hw : IsHighestWeightVector b mu w) {i : H.root} (hi : i ∈ b.support)
    {n : ℕ} (hn : lam ((IsKilling.rootSystem H).coroot i) = (n : K)) {s : ℕ}
    (hs : (IsKilling.rootSystem H).coroot' i (mu + weylVector (IsKilling.rootSystem H) b) = s) :
    ∃ u : VermaModule b (dotAction (IsKilling.rootSystem H) b
        (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) i) lam),
      IsHighestWeightVector b (dotAction (IsKilling.rootSystem H) b
        (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) i) mu) u := by
  obtain ⟨h₀, e₀, f₀, ht, he₀, hf₀⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root i)
  set ψ := simpleRootVermaHom hi hn f₀ hf₀
  obtain ⟨t, x, hx⟩ := exists_pow_toEnd_mem_range_simpleRootVermaHom hi hn hf₀ w
  have hs' : mu ((IsKilling.rootSystem H).coroot i) + 1 = s := by
    rwa [coroot'_add_weylVector _ b hi, rootSystem_coroot'_apply] at hs
  have hmem : ((toEnd K L _ f₀) ^ s) w ∈ ψ.range := by
    refine pow_toEnd_mem_of_pow_toEnd_add_mem ψ.range hw
      (support_subset_posRoots (IsKilling.rootSystem H) b hi) hs' ht he₀ hf₀ t ?_
    rw [pow_add, mul_apply_eq_comp, ← hx, LieModule.toEnd_pow_apply_map]
    exact (LieModuleHom.mem_range _ _).mpr ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := (LieModuleHom.mem_range _ _).mp hmem
  refine ⟨u, IsHighestWeightVector.of_map (f := ψ) ?_
    (injective_simpleRootVermaHom hi hn f₀ hf₀ ht.f_ne_zero)⟩
  rw [hu]
  exact hw.pow_toEnd_dotAction_ofIdx hi hs hf₀ ht.f_ne_zero

/-- For a simple root `αᵢ` with `⟨lam + ρ, αᵢ^∨⟩` a natural number, `M(lam)` has a highest weight
vector of weight `sᵢ ⬝ lam`. -/
private theorem exists_isHighestWeightVector_dotAction_ofIdx_of_mem_support {i : H.root}
    (hi : i ∈ b.support) {s : ℕ}
    (hs : (IsKilling.rootSystem H).coroot' i (lam + weylVector (IsKilling.rootSystem H) b) = s) :
    ∃ w : VermaModule b lam, IsHighestWeightVector b (dotAction (IsKilling.rootSystem H) b
      (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) i) lam) w := by
  obtain ⟨h₀, e₀, f₀, ht, -, hf₀⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root i)
  exact ⟨_, (isHighestWeightVector_vermaGenerator b lam).pow_toEnd_dotAction_ofIdx hi hs hf₀
    ht.f_ne_zero⟩

/-- **Highest weight vectors move along a simple reflection.** Let `αᵢ` be a simple root and let
`w ∈ M(lam)` be a highest weight vector of weight `mu` with `⟨mu + ρ, αᵢ^∨⟩` a natural number. Then
`M(sᵢ ⬝ lam)` has a highest weight vector of weight `sᵢ ⬝ mu`. -/
theorem IsHighestWeightVector.exists_isHighestWeightVector_dotAction_ofIdx
    {w : VermaModule b lam} (hw : IsHighestWeightVector b mu w) {i : H.root} (hi : i ∈ b.support)
    {s : ℕ}
    (hs : (IsKilling.rootSystem H).coroot' i (mu + weylVector (IsKilling.rootSystem H) b) = s) :
    ∃ u : VermaModule b (dotAction (IsKilling.rootSystem H) b
        (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) i) lam),
      IsHighestWeightVector b (dotAction (IsKilling.rootSystem H) b
        (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) i) mu) u := by
  -- `⟨lam + ρ, αᵢ^∨⟩` is an integer `z`, since `lam - mu` lies in the positive root cone
  obtain ⟨z, hz⟩ : ∃ z : ℤ,
      (IsKilling.rootSystem H).coroot' i (lam + weylVector (IsKilling.rootSystem H) b) = z := by
    obtain ⟨m, hm⟩ := exists_intCast_eq_coroot'_of_mem_posRootCone _ b
      (sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
        (isHighestWeightVector_vermaGenerator b lam)
        (UniversalEnvelopingAlgebra.lieSpan_cyclicGenerator_eq_top _) hw.genWeightSpace_ne_bot) i
    refine ⟨m + s, ?_⟩
    rw [map_add] at hs ⊢
    rw [map_sub] at hm
    push_cast
    linear_combination hm + hs
  rw [coroot'_add_weylVector _ b hi] at hz
  rcases le_or_gt z 0 with hz0 | hz0
  · -- `M(lam)` embeds in `M(sᵢ ⬝ lam)`, in which `fᵢ^s` lowers the image of `w`
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, z = -(a : ℤ) := ⟨(-z).toNat, by omega⟩
    push_cast at hz
    have hlam := exists_isHighestWeightVector_dotAction_ofIdx_of_mem_support hi (s := a)
      (lam := dotAction (IsKilling.rootSystem H) b
        (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) i) lam)
      (by
        rw [coroot'_add_weylVector _ b hi, coroot'_dotAction_ofIdx _ b hi]
        linear_combination -hz)
    rw [dotAction_ofIdx_involutive] at hlam
    obtain ⟨w', hw'⟩ := exists_isHighestWeightVector_trans hlam ⟨w, hw⟩
    obtain ⟨h₀, e₀, f₀, ht, -, hf₀⟩ :=
      IsKilling.exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root i)
    exact ⟨_, hw'.pow_toEnd_dotAction_ofIdx hi hs hf₀ ht.f_ne_zero⟩
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = ((n + 1 : ℕ) : ℤ) := ⟨(z - 1).toNat, by omega⟩
    push_cast at hz
    exact exists_isHighestWeightVector_dotAction_ofIdx_of_natCast hw hi (n := n)
      (by rw [← rootSystem_coroot'_apply]; linear_combination hz) hs

/-! ### Verma's theorem for integral weights -/

/-- Let `x` pair integrally with every coroot, and let `α` be a positive root with `⟨x, α^∨⟩` a
nonzero natural number. Then some simple root `β` pairs with `sα x` outside `ℕ`, and with
`sβ sα x` inside `ℕ`. -/
private theorem exists_mem_support_coroot'_reflection {x : Dual K H}
    (hint : ∀ j, ∃ z : ℤ, (IsKilling.rootSystem H).coroot' j x = z) {α : H.root}
    (hα : α ∈ posRoots (IsKilling.rootSystem H) b) {n : ℕ}
    (hn : (IsKilling.rootSystem H).coroot' α x = n) (hn0 : n ≠ 0) :
    ∃ β ∈ b.support,
      (∀ m : ℕ, (IsKilling.rootSystem H).coroot' β ((IsKilling.rootSystem H).reflection α x) ≠ m) ∧
      ∃ m : ℕ, (IsKilling.rootSystem H).coroot' β ((IsKilling.rootSystem H).reflection β
        ((IsKilling.rootSystem H).reflection α x)) = m := by
  -- `sα x` pairs with `α^∨` to `-n`, so it is not dominant integral
  obtain ⟨β, hβ, hyβ⟩ : ∃ β ∈ b.support, ∀ m : ℕ,
      (IsKilling.rootSystem H).coroot' β ((IsKilling.rootSystem H).reflection α x) ≠ m := by
    by_contra! h
    obtain ⟨m, hm⟩ := (isDominantIntegral_iff_forall_coroot'.mpr h).exists_nat_apply_coroot hα
    rw [← rootSystem_coroot'_apply, coroot'_reflection_self, hn] at hm
    have h0 : ((n + m : ℕ) : K) = 0 := by push_cast; linear_combination -hm
    exact hn0 (by have := Nat.cast_eq_zero.mp h0; omega)
  obtain ⟨z, hz⟩ := hint ((IsKilling.rootSystem H).reflectionPerm α β)
  rw [← coroot'_reflection] at hz
  have hz0 : z < 0 := by
    by_contra! h
    lift z to ℕ using h
    exact hyβ z (by exact_mod_cast hz)
  refine ⟨β, hβ, hyβ, (-z).toNat, ?_⟩
  rw [coroot'_reflection_self, hz]
  exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -z)).symm

open scoped Classical in
/-- Verma's theorem for integral weights, by induction on the number of positive roots on whose
coroots `sα (lam + ρ)` pairs outside `ℕ`. -/
private theorem exists_isHighestWeightVector_dotAction_ofIdx_aux (k : ℕ) {lam : Dual K H}
    {α : H.root} (hα : α ∈ posRoots (IsKilling.rootSystem H) b)
    (hint : ∀ j, ∃ z : ℤ,
      (IsKilling.rootSystem H).coroot' j (lam + weylVector (IsKilling.rootSystem H) b) = z)
    {n : ℕ}
    (hn : (IsKilling.rootSystem H).coroot' α (lam + weylVector (IsKilling.rootSystem H) b) = n)
    (hk : ((posRootsFinset (IsKilling.rootSystem H) b).filter fun γ ↦ ∀ m : ℕ,
      (IsKilling.rootSystem H).coroot' γ ((IsKilling.rootSystem H).reflection α
        (lam + weylVector (IsKilling.rootSystem H) b)) ≠ m).card = k) :
    ∃ w : VermaModule b lam, IsHighestWeightVector b (dotAction (IsKilling.rootSystem H) b
      (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) lam) w := by
  induction k using Nat.strong_induction_on generalizing lam α n with
  | _ k ih =>
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨vermaGenerator b lam, ?_⟩
    convert isHighestWeightVector_vermaGenerator b lam using 1
    apply add_right_cancel (b := weylVector (IsKilling.rootSystem H) b)
    rw [dotAction_ofIdx_add_weylVector, RootPairing.reflection_apply, hn, Nat.cast_zero,
      zero_smul, sub_zero]
  by_cases hαs : α ∈ b.support
  · exact exists_isHighestWeightVector_dotAction_ofIdx_of_mem_support hαs hn
  -- a simple root `β` on whose coroot `sα (lam + ρ)` pairs outside `ℕ`
  obtain ⟨β, hβ, hyβ, m, hm⟩ := exists_mem_support_coroot'_reflection hint hα hn hn0
  have hαβ : α ≠ β := fun h ↦ hαs (h ▸ hβ)
  -- the data at `sβ ⬝ lam` and the positive root `sβ α`
  have hx' := dotAction_ofIdx_add_weylVector (b := b) β lam
  have hα' : (IsKilling.rootSystem H).reflectionPerm β α ∈ posRoots (IsKilling.rootSystem H) b :=
    ((reflectionPerm_mem_posRoots_diff_singleton_iff _ b hβ α).mpr ⟨hα, hαβ⟩).1
  have hy' : (IsKilling.rootSystem H).reflection ((IsKilling.rootSystem H).reflectionPerm β α)
      (dotAction (IsKilling.rootSystem H) b (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) β)
        lam + weylVector (IsKilling.rootSystem H) b) =
      (IsKilling.rootSystem H).reflection β ((IsKilling.rootSystem H).reflection α
        (lam + weylVector (IsKilling.rootSystem H) b)) := by
    rw [hx', reflection_reflectionPerm, mul_apply_eq_comp, mul_apply_eq_comp, reflection_same]
  have hcard := card_filter_reflection_add_one hβ hyβ hm
  have hIH := ih _ (by rw [hy', ← hk, ← hcard]; exact Nat.lt_succ_self _) hα'
    (fun j ↦ by rw [hx', coroot'_reflection]; exact hint _)
    (by rw [hx', coroot'_reflection, reflectionPerm_self, hn]) rfl
  have hμ : dotAction (IsKilling.rootSystem H) b (RootPairing.weylGroup.ofIdx
      (IsKilling.rootSystem H) ((IsKilling.rootSystem H).reflectionPerm β α))
        (dotAction (IsKilling.rootSystem H) b (RootPairing.weylGroup.ofIdx
          (IsKilling.rootSystem H) β) lam) =
      dotAction (IsKilling.rootSystem H) b (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) β)
        (dotAction (IsKilling.rootSystem H) b (RootPairing.weylGroup.ofIdx
          (IsKilling.rootSystem H) α) lam) := by
    apply add_right_cancel (b := weylVector (IsKilling.rootSystem H) b)
    rw [dotAction_ofIdx_add_weylVector, hy', dotAction_ofIdx_add_weylVector,
      dotAction_ofIdx_add_weylVector]
  rw [hμ] at hIH
  obtain ⟨w, hw⟩ := hIH
  have hu := hw.exists_isHighestWeightVector_dotAction_ofIdx hβ (s := m)
    (by rw [dotAction_ofIdx_add_weylVector, dotAction_ofIdx_add_weylVector]; exact hm)
  rwa [dotAction_ofIdx_involutive, dotAction_ofIdx_involutive] at hu

/-- **Verma's theorem for integral weights.** Let `lam` be an integral weight and `α` a positive
root with `⟨lam + ρ, α^∨⟩` a natural number. Then the Verma module `M(lam)` has a highest weight
vector of weight `sα ⬝ lam`. -/
theorem exists_isHighestWeightVector_dotAction_ofIdx (hlam : IsIntegralWeight lam) {α : H.root}
    (hα : α ∈ posRoots (IsKilling.rootSystem H) b) {n : ℕ}
    (hn : (IsKilling.rootSystem H).coroot' α (lam + weylVector (IsKilling.rootSystem H) b) = n) :
    ∃ w : VermaModule b lam, IsHighestWeightVector b (dotAction (IsKilling.rootSystem H) b
      (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) lam) w := by
  refine exists_isHighestWeightVector_dotAction_ofIdx_aux _ hα (fun j ↦ ?_) hn rfl
  refine RootPairing.exists_intCast_eq_coroot'_of_forall_mem_support _ b (fun i hi ↦ ?_) j
  obtain ⟨z, hz⟩ := hlam.exists_int_apply_coroot (i : Weight K H L)
  refine ⟨z + 1, ?_⟩
  rw [coroot'_add_weylVector _ b hi, rootSystem_coroot'_apply, IsKilling.rootSystem_coroot_apply,
    hz, Int.cast_add, Int.cast_one]

/-- **Verma's theorem for integral weights**, as an embedding: for an integral weight `lam` and a
positive root `α` with `⟨lam + ρ, α^∨⟩` a natural number, the Verma module `M(sα ⬝ lam)` embeds in
`M(lam)`. -/
theorem exists_injective_dotAction_ofIdx (hlam : IsIntegralWeight lam) {α : H.root}
    (hα : α ∈ posRoots (IsKilling.rootSystem H) b) {n : ℕ}
    (hn : (IsKilling.rootSystem H).coroot' α (lam + weylVector (IsKilling.rootSystem H) b) = n) :
    ∃ φ : VermaModule b (dotAction (IsKilling.rootSystem H) b
        (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) lam) →ₗ⁅K,L⁆ VermaModule b lam,
      Function.Injective φ := by
  obtain ⟨w, hw⟩ := exists_isHighestWeightVector_dotAction_ofIdx hlam hα hn
  exact ⟨_, hw.injective_lift⟩

end TauCeti
