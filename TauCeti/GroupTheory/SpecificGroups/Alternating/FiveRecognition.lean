/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Transfer

import Mathlib.Tactic

/-!
# An order-sixty recognition theorem for the alternating group on five letters

We recognize an abstract finite group `Γ` of order `60` as `A₅` from two intrinsic hypotheses:
every nontrivial normal subgroup has at least `16` elements, and no element of order five
centralizes a subgroup of order four.  A Sylow two-subgroup has order four.  Its normalizer has
order twelve: order four is excluded by Burnside transfer, order twenty by the centralizer
hypothesis, and order sixty by the normal-subgroup bound.  The faithful action on the five cosets
of that normalizer then identifies `Γ` with `A₅`.

This is the abstract group-theory part of the icosahedral case in Klein's classification.  The
proof is modified from Fedor K. Popov's Apache-2.0 Lean_VOA source, commit
`72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`, file
`VOA/Maintained/Foundations/Dependencies/Classification/COne/FiniteRotationGroups.lean`.
-/

public section

namespace TauCeti

namespace AlternatingFiveRecognition

variable {Γ : Type*} [Group Γ] [Finite Γ]

/-- A Sylow two-subgroup of a group of order sixty has order four. -/
lemma card_sylow_two (hΓ : Nat.card Γ = 60) (V : Sylow 2 Γ) : Nat.card V = 4 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp V.isPGroup
  have hnd := V.not_dvd_index
  have hmul := (V : Subgroup Γ).index_mul_card
  rw [hk, hΓ] at hmul
  have hk5 : k ≤ 5 := by
    by_contra hlt
    have h64 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h60 : 2 ^ k ≤ 60 := Nat.le_of_dvd (by norm_num) ⟨_, by rw [← hmul, mul_comm]⟩
    omega
  rw [hk]
  interval_cases k <;> omega

/-- A subgroup of order twelve in a group of order sixty without nontrivial normal subgroups of
order below sixteen yields an isomorphism with `A₅`, through the action on its five cosets. -/
theorem nonempty_mulEquiv_alternatingGroup_fin_five_of_subgroup_card_twelve
    (hΓ : Nat.card Γ = 60)
    (hsmall : ∀ K : Subgroup Γ, K.Normal → K ≠ ⊥ → 16 ≤ Nat.card K)
    (N : Subgroup Γ) (hN : Nat.card N = 12) :
    Nonempty (Γ ≃* alternatingGroup (Fin 5)) := by
  have hidx : N.index = 5 := by
    have h := N.index_mul_card
    rw [hN, hΓ] at h
    omega
  let ψ0 := MulAction.toPermHom Γ (Γ ⧸ N)
  have hle : ψ0.ker ≤ N := by
    intro g hg
    have h1 : ψ0 g ((1 : Γ) : Γ ⧸ N) = ((1 : Γ) : Γ ⧸ N) := by
      rw [MonoidHom.mem_ker.mp hg]
      rfl
    change g • ((1 : Γ) : Γ ⧸ N) = ((1 : Γ) : Γ ⧸ N) at h1
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq] at h1
    simpa using h1
  have hker : ψ0.ker = ⊥ := by
    by_contra hne
    have h16 := hsmall _ inferInstance hne
    have hcard := Subgroup.card_le_of_le hle
    omega
  have hinj : Function.Injective ψ0 := (MonoidHom.ker_eq_bot_iff _).mp hker
  let e : Γ ⧸ N ≃ Fin 5 := Finite.equivFinOfCardEq hidx
  let ψ : Γ →* Equiv.Perm (Fin 5) := (Equiv.permCongrHom e).toMonoidHom.comp ψ0
  have hψ : Function.Injective ψ := (Equiv.permCongrHom e).injective.comp hinj
  have hcard : Nat.card ψ.range = 60 := by
    rw [← hΓ]
    exact (Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv).symm
  have hidx2 : ψ.range.index = 2 := by
    have h := ψ.range.index_mul_card
    rw [hcard, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    have h120 : Nat.factorial 5 = 120 := rfl
    omega
  exact ⟨(MonoidHom.ofInjective hψ).trans
    (MulEquiv.subgroupCongr (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hidx2))⟩

omit [Finite Γ] in
/-- The normalizer of a Sylow two-subgroup of order four is not the subgroup itself: otherwise
Burnside transfer supplies a normal complement of order fifteen. -/
lemma normalizer_card_ne_four (hΓ : Nat.card Γ = 60)
    (hsmall : ∀ K : Subgroup Γ, K.Normal → K ≠ ⊥ → 16 ≤ Nat.card K)
    (V : Sylow 2 Γ) (hV : Nat.card V = 4)
    (hN : Nat.card (Subgroup.normalizer ((V : Subgroup Γ) : Set Γ)) = 4) : False := by
  let _ : Finite Γ := Nat.finite_of_card_ne_zero (by rw [hΓ]; norm_num)
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hVN : (V : Subgroup Γ) ≤ Subgroup.normalizer ((V : Subgroup Γ) : Set Γ) :=
    Subgroup.le_normalizer
  have hNV : Subgroup.normalizer ((V : Subgroup Γ) : Set Γ) = V :=
    (Subgroup.eq_of_le_of_card_ge hVN (by rw [hV, hN])).symm
  have hP : Subgroup.normalizer ((V : Subgroup Γ) : Set Γ) ≤
      Subgroup.centralizer ((V : Subgroup Γ) : Set Γ) := by
    intro x hx
    rw [hNV] at hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hcomm : IsMulCommutative V :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [hV]; norm_num)
    have hxy := mul_comm' (⟨y, hy⟩ : V) (⟨x, hx⟩ : V)
    exact congrArg Subtype.val hxy
  have hc := (MonoidHom.ker_transferSylow_isComplement' V hP).card_mul_card
  rw [hV, hΓ] at hc
  have hK : MonoidHom.ker (MonoidHom.transferSylow V hP) ≠ ⊥ := fun h => by
    rw [h, Subgroup.card_bot] at hc
    norm_num at hc
  have h16 := hsmall _ inferInstance hK
  omega

omit [Finite Γ] in
/-- An element of order five normalizing a subgroup of order four centralizes it. -/
lemma commute_of_normalizer_order_five (V : Subgroup Γ) (hV : Nat.card V = 4)
    (ρ : Subgroup.normalizer (V : Set Γ)) (hρ : orderOf ρ = 5) :
    ∀ v ∈ V, (ρ : Γ) * v * (ρ : Γ)⁻¹ = v := by
  have hVN : V ≤ Subgroup.normalizer (V : Set Γ) := Subgroup.le_normalizer
  let _ : Finite V := Nat.finite_of_card_ne_zero (by rw [hV]; norm_num)
  let _ : Finite (V.subgroupOf (Subgroup.normalizer (V : Set Γ))) :=
    Finite.of_equiv V (Subgroup.subgroupOfEquivOfLe hVN).toEquiv.symm
  let f : Subgroup.normalizer (V : Set Γ) →*
      Equiv.Perm (V.subgroupOf (Subgroup.normalizer (V : Set Γ))) :=
    MonoidHom.comp (MulAut.toPerm _) MulAut.conjNormal
  have hVsub : Nat.card (V.subgroupOf (Subgroup.normalizer (V : Set Γ))) = 4 := by
    rw [← hV]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hVN).toEquiv
  have hord1 : orderOf (f ρ) ∣ 5 := hρ ▸ orderOf_map_dvd f ρ
  have hord2 : orderOf (f ρ) ∣ 24 := by
    have h := orderOf_dvd_natCard (f ρ)
    rwa [Nat.card_perm, hVsub] at h
  have hf1 : f ρ = 1 :=
    orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by norm_num : Nat.Coprime 5 24)
      hord1 hord2)
  intro v hv
  set x : V.subgroupOf (Subgroup.normalizer (V : Set Γ)) :=
    ⟨⟨v, hVN hv⟩, by simpa [Subgroup.mem_subgroupOf] using hv⟩
  have key : (MulAut.conjNormal ρ : MulAut (V.subgroupOf (Subgroup.normalizer (V : Set Γ)))) x =
      x := by
    have h := congrArg (fun σ : Equiv.Perm _ => σ x) hf1
    exact h
  have h := congrArg (fun y : V.subgroupOf (Subgroup.normalizer (V : Set Γ)) =>
    (((y : Subgroup.normalizer (V : Set Γ))) : Γ)) key
  simp only [MulAut.conjNormal_apply] at h
  simpa [x] using h

/-- **Order-sixty recognition of `A₅`.** If every nontrivial normal subgroup of `Γ` has at least
sixteen elements and no element of order five centralizes a subgroup of order four, then an
order-sixty `Γ` is isomorphic to `A₅`. -/
theorem nonempty_mulEquiv_alternatingGroup_fin_five (hΓ : Nat.card Γ = 60)
    (hsmall : ∀ K : Subgroup Γ, K.Normal → K ≠ ⊥ → 16 ≤ Nat.card K)
    (hnot5 : ∀ V : Subgroup Γ, Nat.card V = 4 → ∀ ρ : Γ, orderOf ρ = 5 →
      (∀ v ∈ V, ρ * v * ρ⁻¹ = v) → False) :
    Nonempty (Γ ≃* alternatingGroup (Fin 5)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨V⟩ := (inferInstance : Nonempty (Sylow 2 Γ))
  have hV := card_sylow_two hΓ V
  have hVN : (V : Subgroup Γ) ≤ Subgroup.normalizer ((V : Subgroup Γ) : Set Γ) :=
    Subgroup.le_normalizer
  have hVne : (V : Subgroup Γ) ≠ ⊥ := fun h => by
    rw [h, Subgroup.card_bot] at hV
    norm_num at hV
  have h4 : 4 ∣ Nat.card (Subgroup.normalizer ((V : Subgroup Γ) : Set Γ)) :=
    hV ▸ Subgroup.card_dvd_of_le hVN
  have h60 : Nat.card (Subgroup.normalizer ((V : Subgroup Γ) : Set Γ)) ∣ 60 :=
    hΓ ▸ Subgroup.card_subgroup_dvd_card _
  obtain ⟨j, hj⟩ := h4
  have hj15 : j ∣ 15 := by
    rw [hj] at h60
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4)
      (by rw [show (60 : ℕ) = 4 * 15 from rfl] at h60; exact h60)
  have hjle : j ≤ 15 := Nat.le_of_dvd (by norm_num : 0 < 15) hj15
  interval_cases j <;> norm_num at hj15
  · exact (normalizer_card_ne_four hΓ hsmall V hV (by omega)).elim
  · exact nonempty_mulEquiv_alternatingGroup_fin_five_of_subgroup_card_twelve hΓ hsmall _
      (by omega)
  · exfalso
    obtain ⟨ρ, hρ⟩ := exists_prime_orderOf_dvd_card'
      (G := Subgroup.normalizer ((V : Subgroup Γ) : Set Γ)) 5 (by rw [hj]; norm_num)
    have hc := commute_of_normalizer_order_five (V : Subgroup Γ) hV ρ hρ
    have hρ' : orderOf (ρ : Γ) = 5 := by rw [Subgroup.orderOf_coe, hρ]
    exact hnot5 (V : Subgroup Γ) hV (ρ : Γ) hρ' hc
  · exfalso
    have hNtop : Subgroup.normalizer ((V : Subgroup Γ) : Set Γ) = ⊤ :=
      (Subgroup.card_eq_iff_eq_top _).mp (by rw [hj, hΓ])
    have h16 := hsmall _ (Subgroup.normalizer_eq_top_iff.mp hNtop) hVne
    omega

/-- The chosen `A₅` isomorphism supplied by the order-sixty recognition theorem. -/
noncomputable def alternatingGroupFinFiveMulEquiv (hΓ : Nat.card Γ = 60)
    (hsmall : ∀ K : Subgroup Γ, K.Normal → K ≠ ⊥ → 16 ≤ Nat.card K)
    (hnot5 : ∀ V : Subgroup Γ, Nat.card V = 4 → ∀ ρ : Γ, orderOf ρ = 5 →
      (∀ v ∈ V, ρ * v * ρ⁻¹ = v) → False) :
    Γ ≃* alternatingGroup (Fin 5) :=
  Classical.choice (nonempty_mulEquiv_alternatingGroup_fin_five hΓ hsmall hnot5)

end AlternatingFiveRecognition

end TauCeti
