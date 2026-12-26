/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.OddOrder.FiniteFieldComparison.NormOne

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic

/-!
# The Appendix C prime comparison theorem

This file proves Bender and Glauberman, Appendix C, Theorem C (`appendixC_prime_le`): for primes
`p` and `q` with `gcd((p ^ q - 1) / (p - 1), p - 1) = 1`, if a finite group `G` contains `P ⋊ U`
with `P ≃ (F, +)` for a field `F` of order `p ^ q` and `U ≃ rootsOfUnity ((p ^ q - 1) / (p - 1)) F`
acting by scalar multiplication, together with an abelian `p'`-subgroup `Q` normalized by
`P₀ = Pe(GF(p))` and `y ∈ Q` conjugating `P₀` into `N_G(U)`, then `p ≤ q`.

## Main results

* `TauCeti.GroupTheory.OddOrder.appendixC_prime_le`: Bender-Glauberman, Appendix C, Theorem C.

## References

* H. Bender and G. Glauberman, *Local Analysis for the Odd Order Theorem*, LMS Lecture Note
  Series 188, Cambridge University Press, 1994, Appendix C, Lemma C.3 and Theorem C.
-/

namespace TauCeti.GroupTheory.OddOrder

noncomputable section

open scoped BigOperators

/-! ### Coprime splitting of the abelian `p'`-subgroup `Q` -/

private theorem conj_pow {G : Type*} [Group G] (g a : G) (n : ℕ) :
    g⁻¹ * a ^ n * g = (g⁻¹ * a * g) ^ n := by
  induction n with | zero => simp | succ k ih => rw [pow_succ, pow_succ, ← ih]; group

private theorem coprime_norm_hom {G : Type*} [Group G] {Q : Subgroup G} {p : ℕ}
    (hQab : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a)
    {x : G} (hx : x ∈ Subgroup.normalizer (Q : Set G)) (hxp : x ^ p = 1) :
    ∃ (α : Monoid.End Q) (θ : Q →* Q), (∀ g : Q, (α g : G) = x⁻¹ * (g : G) * x) ∧
      (∀ g : Q, (α ^ p) g = g) ∧ (∀ g : Q, α (θ g) = θ g) ∧
      (∀ g : Q, α g = g → θ g = g ^ p) ∧ (∀ g : Q, θ (α g) = α (θ g)) := by
  let : CommGroup Q := { (inferInstance : Group Q) with
    mul_comm := fun a b ↦ Subtype.ext (hQab a a.prop b b.prop) }
  let α : Monoid.End Q :=
    ⟨⟨fun g ↦ ⟨x⁻¹ * (g : G) * x, (Subgroup.mem_normalizer_iff''.mp hx g).mp g.prop⟩,
      Subtype.ext (by simp)⟩, fun _ _ ↦ Subtype.ext (by simp [mul_assoc])⟩
  have hαp : ∀ g : Q, (α ^ p) g = g := fun g ↦ Subtype.ext <| by
    have hαn : ∀ n, (((α ^ n) g : Q) : G) = (x ^ n)⁻¹ * (g : G) * x ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']; change x⁻¹ * (((α ^ k) g : Q) : G) * x = _; rw [ih, pow_succ]; group
    rw [hαn p, hxp, inv_one, one_mul, mul_one]
  let θ : Q →* Q :=
    ⟨⟨fun g ↦ ∏ i ∈ Finset.range p, (α ^ i) g, Finset.prod_eq_one fun _ _ ↦ map_one _⟩,
      fun _ _ ↦ by simp [Finset.prod_mul_distrib]⟩
  refine ⟨α, θ, fun _ ↦ rfl, hαp, fun g ↦ ?_, fun g hg ↦ ?_, fun g ↦ ?_⟩
  · change α (∏ i ∈ Finset.range p, (α ^ i) g) = ∏ i ∈ Finset.range p, (α ^ i) g
    rw [map_prod, show ∏ i ∈ Finset.range p, α ((α ^ i) g) = ∏ i ∈ Finset.range p, (α ^ (i + 1)) g
      from Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ']; rfl]
    have h1 := Finset.prod_range_succ' (fun i ↦ (α ^ i) g) p
    have h2 := Finset.prod_range_succ (fun i ↦ (α ^ i) g) p
    rw [pow_zero] at h1; change _ = _ * g at h1; rw [hαp] at h2
    exact mul_right_cancel (h1.symm.trans h2)
  · have hi : ∀ n, (α ^ n) g = g := fun n ↦ by
      induction n with | zero => rfl | succ k ih => rw [pow_succ']; exact (congrArg α ih).trans hg
    change (∏ i ∈ Finset.range p, (α ^ i) g) = g ^ p; simp [hi]
  · change (∏ i ∈ Finset.range p, (α ^ i) (α g)) = α (∏ i ∈ Finset.range p, (α ^ i) g)
    rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by
      change ((α ^ i) * α) g = (α * (α ^ i)) g; rw [← pow_succ, ← pow_succ']

private theorem coprime_norm_ker_normal {G : Type*} [Group G] {Q : Subgroup G} {p : ℕ} (hp : 1 < p)
    {x : G} {α : Monoid.End Q} {θ : Q →* Q} (hα : ∀ g : Q, (α g : G) = x⁻¹ * (g : G) * x)
    (hαp : ∀ g : Q, (α ^ p) g = g) (hθcomm : ∀ g : Q, θ (α g) = α (θ g)) :
    x ∈ Subgroup.normalizer ((Subgroup.map Q.subtype θ.ker : Subgroup G) : Set G) := by
  have hker : ∀ n (g : Q), g ∈ θ.ker → (α ^ n) g ∈ θ.ker := fun n g hg ↦ by
    induction n with
    | zero => exact hg
    | succ k ih => rw [pow_succ']; exact (MonoidHom.mem_ker.mpr <| by
        change θ (α ((α ^ k) g)) = 1; rw [hθcomm, MonoidHom.mem_ker.mp ih, map_one])
  refine Subgroup.mem_normalizer_iff''.mpr fun g ↦ ⟨fun ⟨q, hq, hqg⟩ ↦
    ⟨α q, by simpa using hker 1 q hq, by rw [← hqg]; exact hα q⟩, fun ⟨q, hq, hqg⟩ ↦ ?_⟩
  have h1 : x⁻¹ * ((α ^ (p - 1)) q : G) * x = (q : G) :=
    (hα _).symm.trans <| congrArg Subtype.val <| by
      change (α * α ^ (p - 1)) q = q; rw [← pow_succ', Nat.sub_add_cancel (by omega), hαp]
  change (q : G) = x⁻¹ * g * x at hqg
  exact ⟨(α ^ (p - 1)) q, hker (p - 1) q hq, by
    calc ((α ^ (p - 1)) q : G) = x * (x⁻¹ * ((α ^ (p - 1)) q : G) * x) * x⁻¹ := by group
      _ = g := by rw [h1, hqg]; group⟩

private theorem exists_coprime_norm_ker_conj {G : Type*} [Group G] {Q : Subgroup G} [Finite Q]
    {p : ℕ} (hp : 1 < p) (hQab : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a)
    (hQp : Nat.Coprime (Nat.card Q) p) {x : G} (hx : x ∈ Subgroup.normalizer (Q : Set G))
    (hxp : x ^ p = 1) (y : Q) :
    ∃ Q₁ : Subgroup G, Q₁ ≤ Q ∧ x ∈ Subgroup.normalizer (Q₁ : Set G) ∧
      (∀ g ∈ Q₁, x⁻¹ * g * x = g → g = 1) ∧
      ∃ y₁ ∈ Q₁, y₁⁻¹ * x * y₁ = (y : G)⁻¹ * x * y := by
  obtain ⟨α, θ, hα, hαp, hθα, hθfix, hθcomm⟩ := coprime_norm_hom hQab hx hxp
  let := Fintype.ofFinite Q; have : NeZero (Nat.card Q) := ⟨Nat.card_pos.ne'⟩
  have hqcard : ∀ g : Q, g ^ Nat.card Q = 1 := fun _ ↦
    (Nat.card_eq_fintype_card (α := Q)).symm ▸ pow_card_eq_one
  let k : ℕ := (((ZMod.unitOfCoprime p hQp.symm)⁻¹ : (ZMod (Nat.card Q))ˣ) : ZMod (Nat.card Q)).val
  have hk : p * k % Nat.card Q = 1 % Nat.card Q := by
    change p * k ≡ 1 [MOD Nat.card Q]
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]; simp
  let c : Q := (θ y) ^ k; have hcα : α c = c := by rw [map_pow, hθα]
  have hθc : θ c = θ y := by
    have hmod : ∀ a : ℕ, (θ y) ^ a = (θ y) ^ (a % Nat.card Q) := fun a ↦ by
      conv_lhs => rw [← Nat.div_add_mod a (Nat.card Q), pow_add, pow_mul, hqcard, one_pow, one_mul]
    rw [hθfix c hcα, show c ^ p = (θ y) ^ (p * k) by rw [← pow_mul, mul_comm], hmod (p * k), hk,
      ← hmod 1, pow_one]
  refine ⟨Subgroup.map Q.subtype θ.ker, Subgroup.map_subtype_le _,
    coprime_norm_ker_normal hp hα hαp hθcomm, ?_, (c⁻¹ * y : Q),
    ⟨c⁻¹ * y, by change c⁻¹ * y ∈ θ.ker
                 rw [MonoidHom.mem_ker, map_mul, map_inv, hθc, inv_mul_cancel], rfl⟩, ?_⟩
  · rintro g ⟨q, hq, rfl⟩ hfix
    have hqp : q ^ p = 1 :=
      (hθfix q (Subtype.ext ((hα q).trans hfix))).symm.trans (MonoidHom.mem_ker.mp hq)
    have hdvd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hqcard q)) (orderOf_dvd_of_pow_eq_one hqp)
    rw [hQp.gcd_eq_one, Nat.dvd_one] at hdvd
    exact congrArg Subtype.val (orderOf_eq_one_iff.mp hdvd)
  · have hcx : (c : G) * x = x * (c : G) := by
      calc (c : G) * x = x * (x⁻¹ * (c : G) * x) := by group
        _ = x * (c : G) := by rw [(hα c).symm.trans (congrArg Subtype.val hcα)]
    change ((c⁻¹ * y : Q) : G)⁻¹ * x * ((c⁻¹ * y : Q) : G) = (y : G)⁻¹ * x * (y : G)
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_inv_rev, inv_inv]
    calc _ = (y : G)⁻¹ * ((c : G) * x) * (c : G)⁻¹ * (y : G) := by group
      _ = (y : G)⁻¹ * x * (y : G) := by rw [hcx]; group

/-! ### Group-theoretic structure and Lemma C.3 -/

private abbrev appendixCm (p q : ℕ) : ℕ := (p ^ q - 1) / (p - 1)

private structure Ctx (G F : Type*) [Group G] [Field F] [Finite F] (p q : ℕ)
    [CharP F p] [Algebra (ZMod p) F] where
  hp : p.Prime
  hp5 : 5 ≤ p
  hq3 : 3 ≤ q
  hpod : Odd p
  hcard : Nat.card F = p ^ q
  hcop : Nat.Coprime (appendixCm p q) (p - 1)
  P : Subgroup G
  U : Subgroup G
  Q : Subgroup G
  hQfin : Finite Q
  Pe : Multiplicative F ≃* P
  Ue : rootsOfUnity (appendixCm p q) F ≃* U
  hPU : P ⊓ U = ⊥
  hact : ∀ (z : F) (w : rootsOfUnity (appendixCm p q) F),
    (Ue w : G)⁻¹ * (Pe (Multiplicative.ofAdd z) : G) * (Ue w : G) =
      (Pe (Multiplicative.ofAdd (z * ((w : Fˣ) : F))) : G)
  hQab : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a
  hQp : Nat.Coprime (Nat.card Q) p
  hQnorm : ∀ r : ZMod p,
    (Pe (Multiplicative.ofAdd (algebraMap (ZMod p) F r)) : G) ∈ Subgroup.normalizer (Q : Set G)
  hQfix : ∀ g ∈ Q,
    (Pe (Multiplicative.ofAdd (1 : F)) : G)⁻¹ * g * (Pe (Multiplicative.ofAdd (1 : F)) : G) = g →
      g = 1
  y : Q
  hUnorm : ∀ r : ZMod p,
    (y : G)⁻¹ * (Pe (Multiplicative.ofAdd (algebraMap (ZMod p) F r)) : G) * (y : G) ∈
      Subgroup.normalizer (U : Set G)

namespace Ctx

variable {G F : Type*} [Group G] [Field F] [Finite F] {p q : ℕ}
  [CharP F p] [Algebra (ZMod p) F] (c : Ctx G F p q)

private def pe (z : F) : G := (c.Pe (Multiplicative.ofAdd z) : G)
private def s (r : ZMod p) : G := c.pe (algebraMap (ZMod p) F r)
private def t (r : ZMod p) : G := (c.y : G)⁻¹ * c.s r * (c.y : G)
private def ψ (u : c.U) : F := ((c.Ue.symm u : rootsOfUnity (appendixCm p q) F) : Fˣ)
private def H : Subgroup G := c.P ⊔ c.U
private def conjQ (r : ZMod p) : c.Q →* c.Q :=
  ⟨⟨fun g ↦ ⟨(c.s r)⁻¹ * (g : G) * c.s r,
    (Subgroup.mem_normalizer_iff''.mp (c.hQnorm r) g).mp g.prop⟩,
    Subtype.ext (by simp)⟩, fun _ _ ↦ Subtype.ext (by simp [mul_assoc])⟩
private def yc (r : ZMod p) : c.Q := c.conjQ r c.y
@[instance_reducible] private def commQ : CommGroup c.Q :=
  { (inferInstance : Group c.Q) with mul_comm := fun a b ↦ Subtype.ext (c.hQab a a.prop b b.prop) }
@[instance_reducible] private def commU : CommGroup c.U :=
  { (inferInstance : Group c.U) with
    mul_comm := fun a b ↦ c.Ue.symm.injective (Subtype.ext (Units.ext (by simp [mul_comm]))) }

private theorem pe_inj {x y : F} (h : c.pe x = c.pe y) : x = y := by
  simpa [pe] using congrArg Multiplicative.toAdd (c.Pe.injective (Subtype.ext h))
private theorem exists_pe {g : G} (hg : g ∈ c.P) : ∃ z : F, g = c.pe z := by
  obtain ⟨z, hz⟩ := c.Pe.surjective ⟨g, hg⟩
  exact ⟨Multiplicative.toAdd z, by simpa [pe] using (congrArg Subtype.val hz).symm⟩
private theorem pe_add (x y : F) : c.pe (x + y) = c.pe x * c.pe y := by simp [pe, ofAdd_add]
private theorem s_add (a b : ZMod p) : c.s (a + b) = c.s a * c.s b := by simp [s, map_add, c.pe_add]
private theorem s_neg (a : ZMod p) : c.s (-a) = (c.s a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← c.s_add, add_neg_cancel]; simp [s, pe])
private theorem s_eq_one (a : ZMod p) : c.s a = 1 ↔ a = 0 := by
  have : Fact p.Prime := ⟨c.hp⟩
  exact ⟨fun h ↦ (algebraMap (ZMod p) F).injective (c.pe_inj (by simpa [s, pe] using h)),
    fun h ↦ by simp [h, s, pe]⟩
private theorem t_add (a b : ZMod p) : c.t (a + b) = c.t a * c.t b := by
  simp [t, c.s_add, mul_assoc]
private theorem t_neg (a : ZMod p) : c.t (-a) = (c.t a)⁻¹ := by
  simp [t, c.s_neg, mul_inv_rev, mul_assoc]
private theorem t_nsmul (n : ℕ) (a : ZMod p) : c.t (n • a) = c.t a ^ n := by
  induction n with | zero => simp [t, s, pe] | succ k ih => rw [succ_nsmul, c.t_add, ih, pow_succ]
private theorem ψ_act (z : F) (u : c.U) : (u : G)⁻¹ * c.pe z * (u : G) = c.pe (z * c.ψ u) := by
  simpa [pe, ψ] using c.hact z (c.Ue.symm u)
private theorem U_norm_P (u : c.U) {g : G} (hg : g ∈ c.P) : (u : G)⁻¹ * g * (u : G) ∈ c.P := by
  obtain ⟨z, rfl⟩ := c.exists_pe hg; rw [c.ψ_act]; exact (c.Pe _).prop
private theorem pe_pow_p {g : G} (hg : g ∈ c.P) : g ^ p = 1 := by
  obtain ⟨z, rfl⟩ := c.exists_pe hg
  rw [pe, ← SubgroupClass.coe_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, CharP.cast_eq_zero,
    zero_mul, ofAdd_zero, map_one, OneMemClass.coe_one]
private theorem U_pow_m (u : c.U) : u ^ appendixCm p q = 1 := by
  have h1 : (c.Ue.symm u) ^ appendixCm p q = 1 :=
    Subtype.ext (by simpa using (mem_rootsOfUnity _ (c.Ue.symm u : Fˣ)).mp (c.Ue.symm u).prop)
  simpa using congrArg c.Ue h1
private theorem sH (r : ZMod p) : c.s r ∈ c.H := Subgroup.mem_sup_left (c.Pe _).prop
private theorem uH (u : c.U) : (u : G) ∈ c.H := Subgroup.mem_sup_right u.prop
private theorem t_conj_U (r : ZMod p) (a : c.U) : (c.t r)⁻¹ * (a : G) * c.t r ∈ c.U :=
  (Subgroup.mem_normalizer_iff''.mp (c.hUnorm r) a).mp a.prop
private theorem conjQ_yc (a b : ZMod p) : c.conjQ b (c.yc a) = c.yc (a + b) :=
  Subtype.ext (by simp [yc, conjQ, c.s_add, mul_inv_rev, mul_assoc])
private theorem mul_sq (a b : ZMod p) (q₁ q₂ : c.Q) :
    (c.s a * (q₁ : G)) * (c.s b * (q₂ : G)) = c.s (a + b) * ((c.conjQ b q₁ * q₂ : c.Q) : G) := by
  simp only [c.s_add, Subgroup.coe_mul, conjQ, MonoidHom.coe_mk, OneHom.coe_mk]; group
private theorem t_sq (r : ZMod p) : c.t r = c.s r * (((c.yc r)⁻¹ * c.yc 0 : c.Q) : G) := by
  simp only [t, yc, conjQ, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul, InvMemClass.coe_inv,
    s, pe, map_zero, ofAdd_zero, map_one, OneMemClass.coe_one, inv_one, one_mul, mul_one]; group

private theorem mem_H_iff {g : G} : g ∈ c.H ↔ ∃ z : F, ∃ u : c.U, g = c.pe z * (u : G) := by
  refine ⟨fun hg ↦ ?_, fun ⟨z, u, h⟩ ↦ h ▸ mul_mem (Subgroup.mem_sup_left (c.Pe _).prop) (c.uH u)⟩
  let PU : Subgroup G :=
    { carrier := {x | ∃ a ∈ c.P, ∃ u : c.U, x = a * (u : G)}
      one_mem' := ⟨1, one_mem _, 1, by simp⟩
      mul_mem' := fun ⟨a₁, ha₁, u₁, h₁⟩ ⟨a₂, ha₂, u₂, h₂⟩ ↦
        ⟨a₁ * ((u₁ : G) * a₂ * (u₁ : G)⁻¹), mul_mem ha₁ (by simpa using c.U_norm_P u₁⁻¹ ha₂),
          u₁ * u₂, by rw [h₁, h₂, Subgroup.coe_mul]; group⟩
      inv_mem' := fun ⟨a, ha, u, h⟩ ↦ ⟨(u : G)⁻¹ * a⁻¹ * (u : G), c.U_norm_P u (inv_mem ha), u⁻¹,
        by rw [h, InvMemClass.coe_inv]; group⟩ }
  obtain ⟨x, hx, u, rfl⟩ := (sup_le (fun a ha ↦ ⟨a, ha, 1, by simp⟩)
    (fun u hu ↦ ⟨1, one_mem _, ⟨u, hu⟩, by simp⟩) : c.H ≤ PU) hg
  obtain ⟨z, rfl⟩ := c.exists_pe hx; exact ⟨z, u, rfl⟩

private theorem Q_inf_P : c.Q ⊓ c.P = ⊥ := by
  ext g; simp only [Subgroup.mem_inf, Subgroup.mem_bot]
  refine ⟨fun ⟨hgQ, hgP⟩ ↦ ?_, fun h ↦ h ▸ ⟨one_mem _, one_mem _⟩⟩
  have : Finite c.Q := c.hQfin; let := Fintype.ofFinite c.Q
  have hdvd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (n := Nat.card c.Q) (by
      rw [Nat.card_eq_fintype_card]
      exact congrArg Subtype.val (pow_card_eq_one (x := (⟨g, hgQ⟩ : c.Q)))))
    (orderOf_dvd_of_pow_eq_one (c.pe_pow_p hgP))
  rw [c.hQp.gcd_eq_one, Nat.dvd_one] at hdvd; exact orderOf_eq_one_iff.mp hdvd

private theorem splitH {h : G} (hh : h ∈ c.H) :
    ∃ u : c.U, ∃ r : ZMod p, ∃ v : c.U, h = (u : G) * c.s r * (v : G) := by
  obtain ⟨z, v₀, rfl⟩ := c.mem_H_iff.mp hh
  by_cases hz : z = 0
  · exact ⟨1, 0, v₀, by simp [hz, s, pe]⟩
  · obtain ⟨⟨r, w⟩, hzw, _⟩ := exists_unique_zmod_mul_rootsOfUnity c.hp c.hcard c.hcop hz
    have hzu : c.pe z = (c.Ue w : G)⁻¹ * c.s (r : ZMod p) * (c.Ue w : G) := by
      rw [s, c.ψ_act]; congr 1; rw [ψ, MulEquiv.symm_apply_apply]; exact hzw.symm
    exact ⟨(c.Ue w)⁻¹, (r : ZMod p), c.Ue w * v₀, by rw [hzu]; simp [mul_assoc]⟩

private theorem not_splitU {r₁ r₂ : ZMod p} {u : c.U} (hmem : c.s r₁ * (u : G) * c.s r₂ ∈ c.U) :
    (r₁ = 0 ∧ r₂ = 0) ∨ (u = 1 ∧ r₁ + r₂ = 0) := by
  have : Fact p.Prime := ⟨c.hp⟩
  by_cases hr1 : r₁ = 0
  · subst hr1; exact Or.inl ⟨rfl, (c.s_eq_one r₂).mp (Subgroup.mem_bot.mp (c.hPU ▸
      ⟨(c.Pe _).prop, by simpa [s, pe, mul_assoc] using mul_mem (inv_mem u.prop) hmem⟩))⟩
  · by_cases hu : u = 1
    · subst hu; rw [OneMemClass.coe_one, mul_one, ← c.s_add] at hmem
      exact Or.inr ⟨rfl, (c.s_eq_one _).mp (Subgroup.mem_bot.mp (c.hPU ▸ ⟨(c.Pe _).prop, hmem⟩))⟩
    · exfalso
      have h1 : (u : G)⁻¹ * c.s r₁ * (u : G) * c.s r₂ = 1 :=
        Subgroup.mem_bot.mp (c.hPU ▸ ⟨mul_mem (c.U_norm_P u (c.Pe _).prop) (c.Pe _).prop,
          by simpa [mul_assoc] using mul_mem (inv_mem u.prop) hmem⟩)
      rw [s, s, c.ψ_act, ← c.pe_add] at h1
      have hF0 : algebraMap (ZMod p) F r₁ * c.ψ u + algebraMap (ZMod p) F r₂ = 0 :=
        c.pe_inj (by simpa [pe] using h1)
      have hψ : algebraMap (ZMod p) F (-r₂ / r₁) = c.ψ u := by
        rw [map_div₀, map_neg]; field_simp [show algebraMap (ZMod p) F r₁ ≠ 0 by simp [hr1]]
        linear_combination -hF0
      have hr0 : -r₂ / r₁ ≠ 0 := fun h0 ↦
        (c.Ue.symm u : Fˣ).ne_zero (by change c.ψ u = 0; rw [← hψ, h0, map_zero])
      exact hu (c.Ue.symm.injective (by
        rw [map_one]
        exact (zmod_inter_rootsOfUnity_eq_one c.hp c.hcop
          (r := Units.mk0 _ hr0) (u := c.Ue.symm u) hψ).right))

private theorem U_irr_P {V : Subgroup G} (hVP : V ≤ c.P)
    (hVU : ∀ u : c.U, ∀ x ∈ V, (u : G)⁻¹ * x * (u : G) ∈ V) (hVne : V ≠ ⊥) : V = c.P := by
  have : Fact p.Prime := ⟨c.hp⟩
  apply le_antisymm hVP; intro g hgP
  by_cases hg1 : g = 1
  · exact hg1 ▸ one_mem V
  · obtain ⟨x, hxV, hx1⟩ : ∃ x ∈ V, x ≠ 1 := by
      by_contra h; push Not at h
      exact hVne (by ext x; simp only [Subgroup.mem_bot]; exact ⟨h x, fun hx ↦ hx ▸ one_mem V⟩)
    obtain ⟨zg, rfl⟩ := c.exists_pe hgP; obtain ⟨zx, rfl⟩ := c.exists_pe (hVP hxV)
    have hzx0 : zx ≠ 0 := fun h0 ↦ hx1 (by simp [pe, h0])
    obtain ⟨⟨r, w⟩, hrw, _⟩ := exists_unique_zmod_mul_rootsOfUnity c.hp c.hcard c.hcop
      (div_ne_zero (fun (h0 : zg = 0) ↦ hg1 (by simp [pe, h0])) hzx0)
    rw [show c.pe zg = ((c.Ue w : G)⁻¹ * c.pe zx * (c.Ue w : G)) ^ (r : ZMod p).val by
      rw [pe, pe, c.hact, ← SubgroupClass.coe_pow, ← map_pow, ← ofAdd_nsmul]
      congr 3; rw [nsmul_eq_mul, show ((r : ZMod p).val : F) = algebraMap (ZMod p) F (r : ZMod p)
        by rw [← map_natCast (algebraMap (ZMod p) F), ZMod.natCast_zmod_val]]
      have hmul := congrArg (zx * ·) hrw; rw [mul_div_cancel₀ _ hzx0] at hmul
      linear_combination -hmul]
    exact pow_mem (hVU (c.Ue w) _ hxV) _

private theorem U_nontriv (c : Ctx G F p q) : Nontrivial (rootsOfUnity (appendixCm p q) F) := by
  refine Finite.one_lt_card_iff_nontrivial.mp ?_
  rw [appendixCm, natCard_rootsOfUnity_norm c.hp c.hcard, ← Nat.geomSum_eq c.hp.two_le q]
  have hle : p ^ 1 ≤ ∑ i ∈ Finset.range q, p ^ i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by have := c.hq3; omega))
  rw [pow_one] at hle; have := c.hp5; omega

private theorem t_not_norm_P {r : ZMod p} (hr : r ≠ 0) :
    c.t r ∉ Subgroup.normalizer (c.P : Set G) := by
  have : Fact p.Prime := ⟨c.hp⟩; intro hnorm
  have ht1 : c.t 1 ∈ Subgroup.normalizer (c.P : Set G) := by
    rw [show c.t 1 = c.t r ^ (r⁻¹).val by
      rw [← c.t_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hr]]
    exact pow_mem hnorm _
  have hstQ : (c.s 1)⁻¹ * c.t 1 ∈ c.Q := by
    rw [show (c.s 1)⁻¹ * c.t 1 = ((c.yc 1)⁻¹ * c.yc 0 : c.Q) by rw [c.t_sq 1]; simp]
    exact Subtype.prop _
  have hcomm1 : (c.s 1)⁻¹ * (c.t 1)⁻¹ * c.s 1 * c.t 1 = 1 := Subgroup.mem_bot.mp <| c.Q_inf_P ▸
    ⟨by have h1 := (Subgroup.mem_normalizer_iff''.mp (c.hQnorm 1) _).mp
          (by simpa [mul_inv_rev] using inv_mem hstQ : (c.t 1)⁻¹ * c.s 1 ∈ c.Q)
        change (c.s 1)⁻¹ * ((c.t 1)⁻¹ * c.s 1) * c.s 1 ∈ c.Q at h1
        simpa [mul_assoc] using mul_mem h1 hstQ,
     by have hsP : c.s 1 ∈ c.P := (c.Pe _).prop
        simpa [mul_assoc] using mul_mem (inv_mem hsP)
          ((Subgroup.mem_normalizer_iff''.mp ht1 _).mp hsP)⟩
  have hst1 : (c.s 1)⁻¹ * c.t 1 = 1 := c.hQfix _ hstQ <| by
    have hts : c.t 1 * c.s 1 = c.s 1 * c.t 1 := by
      calc _ = c.t 1 * c.s 1 * ((c.s 1)⁻¹ * (c.t 1)⁻¹ * c.s 1 * c.t 1) := by rw [hcomm1, mul_one]
        _ = _ := by group
    rw [show (c.Pe (Multiplicative.ofAdd (1 : F)) : G) = c.s 1 by simp [s, pe]]
    calc _ = (c.s 1)⁻¹ * (c.s 1)⁻¹ * (c.t 1 * c.s 1) := by group
      _ = _ := by rw [hts]; group
  have := c.U_nontriv
  have hsU : c.s 1 ∈ Subgroup.normalizer (c.U : Set G) := by
    rw [inv_mul_eq_one.mp hst1]; exact c.hUnorm 1
  exact appendixC_not_mem_normalizer_U c.Pe c.Ue c.hPU c.hact (by simpa [s, pe] using hsU)

private theorem mem_P_of_pow_p {g : G} (hgH : g ∈ c.H) (hgp : g ^ p = 1) : g ∈ c.P := by
  obtain ⟨z, u, rfl⟩ := c.mem_H_iff.mp hgH
  have hPpow : ∀ n : ℕ, ∃ w ∈ c.P, (c.pe z * (u : G)) ^ n = w * (u : G) ^ n := fun n ↦ by
    induction n with
    | zero => exact ⟨1, one_mem _, by simp⟩
    | succ k ih =>
      obtain ⟨w, hwP, hw⟩ := ih
      exact ⟨w * ((u : G) ^ k * c.pe z * ((u : G) ^ k)⁻¹),
        mul_mem hwP (by simpa [pe, inv_pow] using c.U_norm_P (u⁻¹ ^ k) (c.Pe _).prop),
        by rw [pow_succ, hw, pow_succ]; group⟩
  obtain ⟨w, hwP, hw⟩ := hPpow p; rw [hgp] at hw
  have hu_pow : (u : G) ^ p = 1 := Subgroup.mem_bot.mp <| c.hPU ▸
    ⟨by rw [show (u : G) ^ p = w⁻¹ * (w * (u : G) ^ p) by group, ← hw, mul_one]
        exact c.P.inv_mem hwP,
      pow_mem u.prop p⟩
  have hm_cop_p : Nat.Coprime (appendixCm p q) p := (c.hp.coprime_iff_not_dvd.mpr fun hd ↦ by
    rw [appendixCm, ← Nat.geomSum_eq c.hp.two_le q, show q = (q - 1) + 1 by have := c.hq3; omega,
      Finset.sum_range_succ', pow_zero] at hd
    exact c.hp.not_dvd_one ((Nat.dvd_add_right (Finset.dvd_sum fun k _ ↦ by
      rw [pow_succ]; exact dvd_mul_left p _)).mp hd)).symm
  have hu_ord := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val (c.U_pow_m u)))
    (orderOf_dvd_of_pow_eq_one hu_pow)
  rw [hm_cop_p.gcd_eq_one, Nat.dvd_one] at hu_ord
  rw [orderOf_eq_one_iff.mp hu_ord, mul_one]; exact (c.Pe _).prop

private theorem tiH_P1 {r : ZMod p} (hr : r ≠ 0) {h : G}
    (hh : h ∈ c.H) (hconj : c.t r * h * (c.t r)⁻¹ ∈ c.H) : h ∈ c.U := by
  let X : Subgroup G :=
    { carrier := {g : G | g ∈ c.H ∧ c.t r * g * (c.t r)⁻¹ ∈ c.H}
      one_mem' := ⟨one_mem _, by simp⟩
      mul_mem' := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ↦ ⟨mul_mem a1 b1, by simpa [mul_assoc] using mul_mem a2 b2⟩
      inv_mem' := fun ⟨a1, a2⟩ ↦ ⟨inv_mem a1, by simpa [mul_assoc] using inv_mem a2⟩ }
  have hUX : c.U ≤ X := fun u hu ↦
    ⟨Subgroup.mem_sup_right hu,
      Subgroup.mem_sup_right ((Subgroup.mem_normalizer_iff.mp (c.hUnorm r) u).mp hu)⟩
  by_cases hPX : c.P ⊓ X = ⊥
  · obtain ⟨z, u, rfl⟩ := c.mem_H_iff.mp hh
    have hPmem : c.pe z ∈ c.P ⊓ X := ⟨(c.Pe _).prop, by
      simpa [mul_assoc] using mul_mem (show _ ∈ X from ⟨hh, hconj⟩) (inv_mem (hUX u.prop))⟩
    have hpe1 : c.pe z = 1 := Subgroup.mem_bot.mp (hPX ▸ hPmem)
    rw [hpe1, one_mul]; exact u.prop
  · exfalso
    have hPleX : c.P ≤ X := by
      rw [← c.U_irr_P inf_le_left (fun u x ⟨hxP, hxX⟩ ↦
        ⟨c.U_norm_P u hxP, mul_mem (mul_mem (inv_mem (hUX u.prop) : (u : G)⁻¹ ∈ X) hxX)
          (hUX u.prop)⟩) hPX]; exact inf_le_right
    have hsub : ∀ x ∈ c.P, c.t r * x * (c.t r)⁻¹ ∈ c.P := fun x hx ↦
      c.mem_P_of_pow_p (hPleX hx).right (by
        have hcp := (conj_pow (c.t r)⁻¹ x p).symm; simp only [inv_inv] at hcp
        rw [hcp, c.pe_pow_p hx, mul_one, mul_inv_cancel])
    refine c.t_not_norm_P hr (Subgroup.mem_normalizer_iff.mpr fun x ↦ ⟨hsub x, fun hx ↦ ?_⟩)
    have : Finite c.P := Finite.of_equiv _ c.Pe.toEquiv
    let φ : c.P → c.P := fun g ↦ ⟨c.t r * (g : G) * (c.t r)⁻¹, hsub g g.prop⟩
    have hinj : Function.Injective φ := fun _ _ hab ↦ Subtype.ext <| by
      simpa [φ, mul_assoc] using congrArg (fun g ↦ (c.t r)⁻¹ * g * c.t r) (congrArg Subtype.val hab)
    obtain ⟨⟨g, hgP⟩, hg⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨_, hx⟩
    exact (by simpa [φ, mul_assoc] using
      congrArg (fun z ↦ (c.t r)⁻¹ * z * c.t r) (congrArg Subtype.val hg) : g = x) ▸ hgP

private def IsSplit (a : c.U) (m₁ j n : ZMod p) (u : c.U) (r : ZMod p) (v : c.U) : Prop :=
  c.s m₁ * ((c.t j)⁻¹ * (a : G) * c.t j) * (c.s n)⁻¹ = (u : G) * c.s r * (v : G)

private theorem split_sUs (a : c.U) (m₁ j n : ZMod p) :
    ∃ u : c.U, ∃ r : ZMod p, ∃ v : c.U, c.IsSplit a m₁ j n u r v :=
  c.splitH <|
    mul_mem (mul_mem (c.sH m₁) (Subgroup.mem_sup_right (c.t_conj_U j a))) (inv_mem (c.sH n))

private theorem nt_sUs {a u v : c.U} {m₁ j n r : ZMod p}
    (hmn : m₁ ≠ n) (h : c.IsSplit a m₁ j n u r v) : r ≠ 0 := by
  rintro rfl
  rw [IsSplit, show c.s 0 = 1 by simp [s, pe], mul_one, ← c.s_neg] at h
  rcases c.not_splitU (u := ⟨(c.t j)⁻¹ * (a : G) * c.t j, c.t_conj_U j a⟩)
    (by rw [h]; exact mul_mem u.prop v.prop) with ⟨hm, hn⟩ | ⟨_, hs⟩
  · exact hmn (hm.trans (neg_eq_zero.mp hn).symm)
  · exact hmn (by linear_combination hs)

private theorem sUs_modP {a u v : c.U} {m₁ j n r : ZMod p} (h : c.IsSplit a m₁ j n u r v) :
    (c.t j)⁻¹ * (a : G) * c.t j = (u : G) * (v : G) := by
  let a' : c.U := ⟨(c.t j)⁻¹ * (a : G) * c.t j, c.t_conj_U j a⟩
  have hq : ((u : G) * (v : G))⁻¹ * (a' : G) = ((v : G)⁻¹ * c.s r * (v : G)) *
      ((a' : G)⁻¹ * c.s m₁ * (a' : G) * (c.s n)⁻¹)⁻¹ := by
    calc _ = ((u : G) * (v : G))⁻¹ * (c.s m₁ * (a' : G) * (c.s n)⁻¹) *
          ((a' : G)⁻¹ * c.s m₁ * (a' : G) * (c.s n)⁻¹)⁻¹ := by group
      _ = _ := by rw [show c.s m₁ * (a' : G) * (c.s n)⁻¹ = (u : G) * c.s r * (v : G) from h]; group
  exact (inv_mul_eq_one.mp (Subgroup.mem_bot.mp (c.hPU ▸
    ⟨hq ▸ c.P.mul_mem (c.U_norm_P v (c.Pe _).prop) (c.P.inv_mem (c.P.mul_mem
      (c.U_norm_P a' (c.Pe _).prop) (c.P.inv_mem (c.Pe _).prop))),
     c.U.mul_mem (c.U.inv_mem (c.U.mul_mem u.prop v.prop)) a'.prop⟩))).symm

private theorem sUs_pow_p {a u v : c.U} {m₁ j n r : ZMod p} (h : c.IsSplit a m₁ j n u r v) :
    c.IsSplit (a ^ p) m₁ j n (u ^ p) r (v ^ p) := by
  have : Fact p.Prime := ⟨c.hp⟩; let : CommGroup c.U := c.commU
  let a' : c.U := ⟨(c.t j)⁻¹ * (a : G) * c.t j, c.t_conj_U j a⟩
  have ha'eq : a' = u * v := Subtype.ext (c.sUs_modP h)
  have hPeq : (a' : G)⁻¹ * c.s m₁ * (a' : G) * (c.s n)⁻¹ = (v : G)⁻¹ * c.s r * (v : G) := by
    refine mul_left_cancel (a := (a' : G)) ?_
    calc _ = c.s m₁ * (a' : G) * (c.s n)⁻¹ := by group
      _ = (u : G) * c.s r * (v : G) := h
      _ = (a' : G) * ((v : G)⁻¹ * c.s r * (v : G)) := by rw [ha'eq, Subgroup.coe_mul]; group
  rw [← c.s_neg, s, s, s, c.ψ_act, c.ψ_act, ← c.pe_add] at hPeq
  have hFp : algebraMap (ZMod p) F m₁ * c.ψ (a' ^ p) + algebraMap (ZMod p) F (-n) =
      algebraMap (ZMod p) F r * c.ψ (v ^ p) := by
    have h1 := congrArg (frobenius F p) (c.pe_inj hPeq)
    simp only [map_add, map_mul, frobenius_def, ← map_pow, ZMod.pow_card] at h1; simpa [ψ] using h1
  have hPeq' : ((a' ^ p : c.U) : G)⁻¹ * c.s m₁ * ((a' ^ p : c.U) : G) * (c.s n)⁻¹ =
      ((v ^ p : c.U) : G)⁻¹ * c.s r * ((v ^ p : c.U) : G) := by
    rw [← c.s_neg, s, s, s, c.ψ_act, c.ψ_act, ← c.pe_add, hFp]
  rw [IsSplit, show (c.t j)⁻¹ * ((a ^ p : c.U) : G) * c.t j = ((a' ^ p : c.U) : G) by
    simp [a', conj_pow]]
  calc _ = ((a' ^ p : c.U) : G) *
        (((a' ^ p : c.U) : G)⁻¹ * c.s m₁ * ((a' ^ p : c.U) : G) * (c.s n)⁻¹) := by group
    _ = ((u ^ p : c.U) : G) * ((v ^ p : c.U) : G) *
        (((v ^ p : c.U) : G)⁻¹ * c.s r * ((v ^ p : c.U) : G)) := by
      rw [hPeq', show ((a' ^ p : c.U) : G) = ((u ^ p : c.U) : G) * ((v ^ p : c.U) : G) by
        rw [ha'eq, mul_pow, Subgroup.coe_mul]]
    _ = _ := by group

private theorem word_e123 :
    c.s 2 * c.t (-1) = c.t 1 * c.s 1 * c.t (-2) * c.s 1 ∧
    c.t 1 * c.s (-3) * c.t 2 * c.s 1 * c.t (-3) = c.s (-2) ∧
    c.t 3 * c.s (-2) = c.s 1 * c.t 2 * c.s (-3) * c.t 1 := by
  let : CommGroup c.Q := c.commQ
  have hsp : ∀ r : ZMod p, c.s r = c.s r * ((1 : c.Q) : G) := fun _ ↦ by simp
  have hQ : ∀ a (q₁ q₂ : c.Q), Additive.ofMul q₁ = Additive.ofMul q₂ →
      c.s a * (q₁ : G) = c.s a * (q₂ : G) := fun _ _ _ h ↦ by rw [Additive.ofMul.injective h]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsp 2, hsp 1, c.t_sq (-1), c.t_sq 1, c.t_sq (-2)]
    simp only [c.mul_sq, map_mul, map_inv, map_one, c.conjQ_yc, one_mul, mul_one]
    rw [show (2 : ZMod p) + -1 = 1 by ring, show (1 : ZMod p) + 1 + -2 + 1 = 1 by ring]
    refine hQ 1 _ _ ?_; simp only [ofMul_mul, ofMul_inv, zero_add,
      show (-2 : ZMod p) + 1 = -1 by ring, show (1 : ZMod p) + -2 + 1 = 0 by ring]; abel
  · rw [hsp (-3), hsp 1, hsp (-2), c.t_sq 1, c.t_sq 2, c.t_sq (-3)]
    simp only [c.mul_sq, map_mul, map_inv, c.conjQ_yc, mul_one]
    rw [show (1 : ZMod p) + -3 + 2 + 1 + -3 = -2 by ring]; refine hQ (-2) _ _ ?_
    simp only [ofMul_mul, ofMul_inv, ofMul_one, show (0 : ZMod p) + -3 + 2 + 1 + -3 = -3 by ring,
      show (2 : ZMod p) + 1 + -3 = 0 by ring, show (0 : ZMod p) + 1 + -3 = -2 by ring]; abel
  · rw [hsp (-2), hsp 1, hsp (-3), c.t_sq 3, c.t_sq 2, c.t_sq 1]
    simp only [c.mul_sq, map_mul, map_inv, map_one, c.conjQ_yc, one_mul, mul_one]
    rw [show (3 : ZMod p) + -2 = 1 by ring, show (1 : ZMod p) + 2 + -3 + 1 = 1 by ring]
    refine hQ 1 _ _ ?_; simp only [ofMul_mul, ofMul_inv, show (0 : ZMod p) + -2 = -2 by ring,
      show (2 : ZMod p) + -3 + 1 = 0 by ring, show (0 : ZMod p) + -3 + 1 = -2 by ring]; abel

private theorem word_Ds2 {a b u₁ v₁ u₂ v₂ u₃ v₃ : c.U} {r₁ r₂ r₃ : ZMod p}
    (hab : c.ψ a + c.ψ b = 2) (h1 : c.IsSplit a⁻¹ 1 3 2 u₁ r₁ v₁)
    (h2 : c.IsSplit (a * b⁻¹) 3 2 1 u₂ r₂ v₂) (h3 : c.IsSplit b 2 1 3 u₃ r₃ v₃) :
    c.t 1 * (c.s r₂)⁻¹ * c.t 1 = (c.t 1 * (v₂ : G) * (c.t 1)⁻¹ * (u₃ : G)) * c.s r₃ *
      ((v₃ : G) * (c.t 2 * (u₁ : G) * (c.t 2)⁻¹)) * c.t 2 * c.s r₁ *
      ((v₁ : G) * ((c.t 1)⁻¹ * (u₂ : G) * c.t 1)) := by
  have hsab : c.s 1 * (b : G) * (c.s 2)⁻¹ * (a : G)⁻¹ * c.s 1 = (b : G) * (a : G)⁻¹ := by
    have hA : (b : G)⁻¹ * c.s 1 * (b : G) * (c.s 2)⁻¹ = c.pe (-c.ψ a) := by
      rw [← c.s_neg, s, s, c.ψ_act, ← c.pe_add]; congr 1
      simp only [map_one, one_mul, map_neg, map_ofNat]; linear_combination hab
    have hB : (a : G) * c.pe (-c.ψ a) * (a : G)⁻¹ = (c.s 1)⁻¹ := by
      have ha := c.ψ_act (-c.ψ a) a⁻¹
      rw [show c.ψ a⁻¹ = (c.ψ a)⁻¹ by simp [ψ, Units.val_inv_eq_inv_val], InvMemClass.coe_inv,
        inv_inv, neg_mul, mul_inv_cancel₀ (show c.ψ a ≠ 0 from (c.Ue.symm a : Fˣ).ne_zero)] at ha
      rw [ha, ← c.s_neg]; simp [s]
    calc _ = (b : G) * ((b : G)⁻¹ * c.s 1 * (b : G) * (c.s 2)⁻¹) * (a : G)⁻¹ * c.s 1 := by group
      _ = (b : G) * (a : G)⁻¹ * ((a : G) * c.pe (-c.ψ a) * (a : G)⁻¹) * c.s 1 := by rw [hA]; group
      _ = _ := by rw [hB]; group
  obtain ⟨he1, he2, he3⟩ := c.word_e123
  rw [c.t_neg 1, c.t_neg 2] at he1; rw [c.s_neg 3, c.t_neg 3, c.s_neg 2] at he2
  rw [c.s_neg 2, c.s_neg 3] at he3
  have hmid : c.t 1 * c.s 1 * ((c.t 2)⁻¹ * ((b : G) * (a : G)⁻¹) * c.t 2) * (c.s 3)⁻¹ * c.t 1 =
      (c.s 2 * ((c.t 1)⁻¹ * (b : G) * c.t 1) * (c.s 3)⁻¹) * c.t 2 *
        (c.s 1 * ((c.t 3)⁻¹ * (a : G)⁻¹ * c.t 3) * (c.s 2)⁻¹) := by
    symm; calc _ = (c.s 2 * (c.t 1)⁻¹) * (b : G) * (c.t 1 * (c.s 3)⁻¹ * c.t 2 * c.s 1 * (c.t 3)⁻¹)
          * (a : G)⁻¹ * (c.t 3 * (c.s 2)⁻¹) := by group
      _ = (c.t 1 * c.s 1 * (c.t 2)⁻¹ * c.s 1) * (b : G) * (c.s 2)⁻¹ * (a : G)⁻¹ *
          (c.s 1 * c.t 2 * (c.s 3)⁻¹ * c.t 1) := by rw [he1, he2, he3]
      _ = c.t 1 * c.s 1 * (c.t 2)⁻¹ * (c.s 1 * (b : G) * (c.s 2)⁻¹ * (a : G)⁻¹ * c.s 1) *
          c.t 2 * (c.s 3)⁻¹ * c.t 1 := by group
      _ = _ := by rw [hsab]; group
  have hr2inv : (c.s r₂)⁻¹ = (v₂ : G) * (c.s 1 * ((c.t 2)⁻¹ * ((b : G) * (a : G)⁻¹) * c.t 2) *
      (c.s 3)⁻¹) * (u₂ : G) := by
    have h2' := congrArg Inv.inv h2
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_inv_rev, inv_inv, mul_assoc] at h2'
    calc _ = (v₂ : G) * ((v₂ : G)⁻¹ * ((c.s r₂)⁻¹ * (u₂ : G)⁻¹)) * (u₂ : G) := by group
      _ = _ := by rw [← h2']; group
  rw [IsSplit, InvMemClass.coe_inv] at h1
  calc c.t 1 * (c.s r₂)⁻¹ * c.t 1 = (c.t 1 * (v₂ : G) * (c.t 1)⁻¹) * (c.t 1 * c.s 1 *
        ((c.t 2)⁻¹ * ((b : G) * (a : G)⁻¹) * c.t 2) * (c.s 3)⁻¹ * c.t 1) *
        ((c.t 1)⁻¹ * (u₂ : G) * c.t 1) := by rw [hr2inv]; group
    _ = (c.t 1 * (v₂ : G) * (c.t 1)⁻¹) * ((u₃ : G) * c.s r₃ * (v₃ : G) * c.t 2 *
        ((u₁ : G) * c.s r₁ * (v₁ : G))) * ((c.t 1)⁻¹ * (u₂ : G) * c.t 1) := by rw [hmid, h1, h3]
    _ = _ := by group

private theorem elim_w_eq {w₁ w₂ w₃ : c.U} {r₁ r₂ r₃ : ZMod p}
    (h1 : c.t 1 * (c.s r₂)⁻¹ * c.t 1 = (w₁ : G) * c.s r₃ * (w₂ : G) * c.t 2 * c.s r₁ * (w₃ : G))
    (hp1 : c.t 1 * (c.s r₂)⁻¹ * c.t 1 = ((w₁ ^ p : c.U) : G) * c.s r₃ * ((w₂ ^ p : c.U) : G) *
      c.t 2 * c.s r₁ * ((w₃ ^ p : c.U) : G)) :
    (c.t 2)⁻¹ * (((w₂ : G) ^ p)⁻¹ *
        ((c.s r₃)⁻¹ * ((w₁ : G) ^ (p - 1))⁻¹ * c.s r₃) * (w₂ : G)) * c.t 2 =
      c.s r₁ * (w₃ : G) ^ (p - 1) * (c.s r₁)⁻¹ := by
  let : CommGroup c.U := c.commU
  have hpp : ∀ w : c.U, (w : G) ^ (p - 1) * (w : G) = (w : G) ^ p := fun w ↦ by
    rw [← pow_succ, Nat.sub_add_cancel c.hp.pos]
  have heq := h1.symm.trans hp1; simp only [Subgroup.coe_pow] at heq
  have hc1 : (w₁ : G)⁻¹ * (w₁ : G) ^ p = (w₁ : G) ^ (p - 1) := by
    rw [← hpp w₁, ← Subgroup.coe_pow, ← Subgroup.coe_mul, mul_comm (w₁ ^ (p - 1)) w₁]; simp
  calc _ = (c.t 2)⁻¹ * ((w₂ : G) ^ p)⁻¹ * (c.s r₃)⁻¹ * ((w₁ : G) ^ (p - 1))⁻¹ * (w₁ : G)⁻¹ *
        ((w₁ : G) * c.s r₃ * (w₂ : G) * c.t 2 * c.s r₁ * (w₃ : G)) * (w₃ : G)⁻¹ *
        (c.s r₁)⁻¹ := by group
    _ = (c.t 2)⁻¹ * ((w₂ : G) ^ p)⁻¹ * (c.s r₃)⁻¹ * ((w₁ : G) ^ (p - 1))⁻¹ *
        ((w₁ : G)⁻¹ * (w₁ : G) ^ p) * c.s r₃ * (w₂ : G) ^ p * c.t 2 * c.s r₁ *
        ((w₃ : G) ^ p * (w₃ : G)⁻¹) * (c.s r₁)⁻¹ := by rw [heq]; group
    _ = _ := by rw [hc1, show (w₃ : G) ^ p * (w₃ : G)⁻¹ = (w₃ : G) ^ (p - 1) by
      rw [← hpp w₃]; group]; group

private theorem elim_w {w₁ w₂ w₃ : c.U} {r₁ r₂ r₃ : ZMod p} (hnt1 : r₁ ≠ 0) (hnt3 : r₃ ≠ 0)
    (h1 : c.t 1 * (c.s r₂)⁻¹ * c.t 1 = (w₁ : G) * c.s r₃ * (w₂ : G) * c.t 2 * c.s r₁ * (w₃ : G))
    (hp1 : c.t 1 * (c.s r₂)⁻¹ * c.t 1 = ((w₁ ^ p : c.U) : G) * c.s r₃ * ((w₂ ^ p : c.U) : G) *
      c.t 2 * c.s r₁ * ((w₃ ^ p : c.U) : G)) :
    c.t 1 * (c.s r₂)⁻¹ * c.t 1 = c.s r₃ * c.t 2 * c.s r₁ := by
  have hw_id : ∀ w : c.U, w ^ (p - 1) = 1 → w = 1 := fun w hw ↦ by
    have hdvd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (c.U_pow_m w))
      (orderOf_dvd_of_pow_eq_one hw)
    rw [c.hcop.gcd_eq_one, Nat.dvd_one] at hdvd; exact orderOf_eq_one_iff.mp hdvd
  have heq_main := c.elim_w_eq h1 hp1
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); have := c.hp5; omega
  have hw3_mem : c.s r₁ * (w₃ : G) ^ (p - 1) * (c.s r₁)⁻¹ ∈ c.U := by
    refine c.tiH_P1 h2ne (mul_mem (mul_mem (c.sH r₁) (pow_mem (c.uH w₃) _)) (inv_mem (c.sH r₁))) ?_
    rw [← heq_main, show c.t 2 * ((c.t 2)⁻¹ * (((w₂ : G) ^ p)⁻¹ *
        ((c.s r₃)⁻¹ * ((w₁ : G) ^ (p - 1))⁻¹ * c.s r₃) * (w₂ : G)) * c.t 2) * (c.t 2)⁻¹ =
        ((w₂ : G) ^ p)⁻¹ * ((c.s r₃)⁻¹ * ((w₁ : G) ^ (p - 1))⁻¹ * c.s r₃) * (w₂ : G) by group]
    exact mul_mem (mul_mem (inv_mem (pow_mem (c.uH w₂) _)) (mul_mem (mul_mem (inv_mem (c.sH r₃))
      (inv_mem (pow_mem (c.uH w₁) _))) (c.sH r₃))) (c.uH w₂)
  have hw3 : w₃ = 1 := hw_id w₃ <| by
    rw [← c.s_neg] at hw3_mem
    rcases c.not_splitU (u := w₃ ^ (p - 1)) (by simpa using hw3_mem) with ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h hnt1
    · exact h
  have hw21 : (c.s r₃)⁻¹ * ((w₁ : G) ^ (p - 1))⁻¹ * c.s r₃ = (w₂ : G) ^ (p - 1) := by
    rw [hw3, OneMemClass.coe_one, one_pow, mul_one, mul_inv_cancel] at heq_main
    have hinner : ((w₂ : G) ^ p)⁻¹ * ((c.s r₃)⁻¹ * ((w₁ : G) ^ (p - 1))⁻¹ * c.s r₃) * (w₂ : G) = 1
      := by simpa [mul_assoc] using congrArg (fun z ↦ c.t 2 * z * (c.t 2)⁻¹) heq_main
    calc _ = (w₂ : G) ^ p * (((w₂ : G) ^ p)⁻¹ * ((c.s r₃)⁻¹ * ((w₁ : G) ^ (p - 1))⁻¹ * c.s r₃) *
          (w₂ : G)) * (w₂ : G)⁻¹ := by group
      _ = (w₂ : G) ^ (p - 1) := by
        rw [hinner, mul_one, ← show (w₂ : G) ^ (p - 1) * (w₂ : G) = (w₂ : G) ^ p by
          rw [← pow_succ, Nat.sub_add_cancel c.hp.pos]]; group
  have hw1 : w₁ = 1 := hw_id w₁ <| by
    rcases c.not_splitU (u := (w₁ ^ (p - 1))⁻¹) (r₁ := -r₃) (r₂ := r₃) (by
      rw [c.s_neg]; simpa [hw21] using pow_mem w₂.prop (p - 1)) with ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd (neg_eq_zero.mp h) hnt3
    · exact inv_eq_one.mp h
  have hw2 : w₂ = 1 := hw_id w₂ <| Subtype.ext <| by
    rw [hw1, OneMemClass.coe_one, one_pow, inv_one, mul_one, inv_mul_cancel] at hw21
    simpa using hw21.symm
  rw [h1, hw1, hw2, hw3]; simp [mul_assoc]

private theorem clean_Q_eq {r₁ r₂ r₃ : ZMod p}
    (hclean : c.t 1 * (c.s r₂)⁻¹ * c.t 1 = c.s r₃ * c.t 2 * c.s r₁) :
    r₃ + r₁ + r₂ = 0 ∧
      (c.yc (2 - r₂))⁻¹ * c.yc (1 - r₂) * (c.yc 1)⁻¹ * c.yc 0 = (c.yc (2 + r₁))⁻¹ * c.yc r₁ := by
  have hsp : ∀ r : ZMod p, c.s r = c.s r * ((1 : c.Q) : G) := fun _ ↦ by simp
  have hL : c.t 1 * (c.s r₂)⁻¹ * c.t 1 = c.s (2 - r₂) *
      (((c.yc (2 - r₂))⁻¹ * c.yc (1 - r₂) * (c.yc 1)⁻¹ * c.yc 0 : c.Q) : G) := by
    rw [← c.s_neg, c.t_sq 1, hsp (-r₂)]
    simp only [c.mul_sq, map_mul, map_inv, c.conjQ_yc, mul_one]
    rw [show (1 : ZMod p) + -r₂ + 1 = 2 - r₂ by ring, show (0 : ZMod p) + -r₂ + 1 = 1 - r₂ by ring]
    congr 1; simp [mul_assoc]
  have hR : c.s r₃ * c.t 2 * c.s r₁ =
      c.s (r₃ + 2 + r₁) * (((c.yc (2 + r₁))⁻¹ * c.yc r₁ : c.Q) : G) := by
    rw [c.t_sq 2, hsp r₃, hsp r₁]
    simp only [c.mul_sq, map_mul, map_inv, map_one, c.conjQ_yc, one_mul, mul_one, zero_add]
  rw [hL, hR] at hclean
  have hsum : r₃ + r₁ + r₂ = 0 := by
    refine (c.s_eq_one _).mp (Subgroup.mem_bot.mp (c.Q_inf_P ▸ ⟨?_, (c.Pe _).prop⟩))
    rw [show c.s (r₃ + r₁ + r₂) =
        (((c.yc (2 - r₂))⁻¹ * c.yc (1 - r₂) * (c.yc 1)⁻¹ * c.yc 0 : c.Q) : G) *
          (((c.yc (2 + r₁))⁻¹ * c.yc r₁ : c.Q) : G)⁻¹ by
      rw [show c.s (r₃ + r₁ + r₂) = (c.s (2 - r₂))⁻¹ * c.s (r₃ + 2 + r₁) by
        rw [← c.s_neg, ← c.s_add]; congr 1; ring]
      calc _ = (c.s (2 - r₂))⁻¹ * (c.s (r₃ + 2 + r₁) * (((c.yc (2 + r₁))⁻¹ * c.yc r₁ : c.Q) : G))
            * (((c.yc (2 + r₁))⁻¹ * c.yc r₁ : c.Q) : G)⁻¹ := by group
        _ = _ := by rw [← hclean]; group]
    exact c.Q.mul_mem (Subtype.prop _) (c.Q.inv_mem (Subtype.prop _))
  rw [show r₃ + 2 + r₁ = 2 - r₂ by linear_combination hsum] at hclean
  exact ⟨hsum, Subtype.ext (mul_left_cancel hclean)⟩

private theorem Ds13_of_clean {r₁ r₂ r₃ : ZMod p}
    (hclean : c.t 1 * (c.s r₂)⁻¹ * c.t 1 = c.s r₃ * c.t 2 * c.s r₁) :
    c.s r₁ * (c.t (1 + r₁))⁻¹ = (c.t (r₃ + 1))⁻¹ * c.s r₃ := by
  let : CommGroup c.Q := c.commQ
  obtain ⟨hsum, hQeq⟩ := c.clean_Q_eq hclean
  let z : c.Q := (c.yc r₃)⁻¹ * c.yc (-1) * (c.yc (-1 - r₁))⁻¹ * c.yc 0
  have hz_fix : c.conjQ 1 z = z := by
    have hsh := congrArg (c.conjQ (-r₁ - 1)) hQeq
    simp only [map_mul, map_inv, c.conjQ_yc] at hsh
    rw [show (2 - r₂) + (-r₁ - 1) = r₃ + 1 by linear_combination -hsum,
      show (1 - r₂) + (-r₁ - 1) = r₃ by linear_combination -hsum,
      show (1 : ZMod p) + (-r₁ - 1) = -r₁ by ring,
      show (0 : ZMod p) + (-r₁ - 1) = -1 - r₁ by ring,
      show (2 + r₁) + (-r₁ - 1) = 1 by ring, show r₁ + (-r₁ - 1) = -1 by ring] at hsh
    apply Additive.ofMul.injective; have hshA := sub_eq_zero.mpr (congrArg Additive.ofMul hsh)
    simp only [z, map_mul, map_inv, c.conjQ_yc, ofMul_mul, ofMul_inv,
      show (-1 : ZMod p) + 1 = 0 by ring, show (-1 - r₁) + 1 = -r₁ by ring, zero_add] at hshA ⊢
    rw [← sub_eq_zero, ← hshA]; abel
  have hz1 : z = 1 := Subtype.ext (c.hQfix (z : G) z.prop (by
    simpa [conjQ, s, pe] using congrArg Subtype.val hz_fix))
  have hsp : ∀ r : ZMod p, c.s r = c.s r * ((1 : c.Q) : G) := fun _ ↦ by simp
  rw [← c.t_neg, ← c.t_neg, c.t_sq (-(1 + r₁)), c.t_sq (-(r₃ + 1)), hsp r₁, hsp r₃]
  simp only [c.mul_sq, map_mul, map_inv, map_one, c.conjQ_yc, one_mul, mul_one]
  rw [show r₁ + -(1 + r₁) = -1 by ring, show -(r₃ + 1) + r₃ = -1 by ring]
  congr 1; apply congrArg Subtype.val; apply Additive.ofMul.injective
  have hzA := congrArg Additive.ofMul hz1
  simp only [z, ofMul_mul, ofMul_inv, ofMul_one, show -(1 + r₁) = -1 - r₁ by ring,
    zero_add] at hzA ⊢; rw [← sub_eq_zero, ← hzA]; abel

private theorem eq_neg_one_of_clean {r₁ r₂ r₃ : ZMod p} (hnt1 : r₁ ≠ 0)
    (hclean : c.t 1 * (c.s r₂)⁻¹ * c.t 1 = c.s r₃ * c.t 2 * c.s r₁) : r₁ = -1 := by
  have hDs13 := c.Ds13_of_clean hclean; by_contra hne
  have h1r1 : 1 + r₁ ≠ 0 := fun h ↦ hne (by linear_combination h)
  have := c.U_nontriv; obtain ⟨w, hw1⟩ := exists_ne (1 : rootsOfUnity (appendixCm p q) F)
  let u : c.U := c.Ue w
  have hgH : c.t (1 + r₁) * ((c.s r₁)⁻¹ * (u : G) * c.s r₁) * (c.t (1 + r₁))⁻¹ ∈ c.H := by
    have hinv : c.t (1 + r₁) * (c.s r₁)⁻¹ = (c.s r₃)⁻¹ * c.t (r₃ + 1) := by
      simpa [mul_inv_rev, inv_inv] using congrArg Inv.inv hDs13
    rw [show c.t (1 + r₁) * ((c.s r₁)⁻¹ * (u : G) * c.s r₁) * (c.t (1 + r₁))⁻¹ =
        (c.s r₃)⁻¹ * (c.t (r₃ + 1) * (u : G) * (c.t (r₃ + 1))⁻¹) * c.s r₃ by
      calc _ = (c.t (1 + r₁) * (c.s r₁)⁻¹) * (u : G) * (c.s r₁ * (c.t (1 + r₁))⁻¹) := by group
        _ = _ := by rw [hDs13, hinv]; group]
    exact mul_mem (mul_mem (inv_mem (c.sH r₃)) (Subgroup.mem_sup_right
      ((Subgroup.mem_normalizer_iff.mp (c.hUnorm (r₃ + 1)) u).mp u.prop))) (c.sH r₃)
  rcases c.not_splitU (r₁ := -r₁) (r₂ := r₁) (u := u) (by
    rw [c.s_neg]
    exact c.tiH_P1 h1r1 (mul_mem (mul_mem (inv_mem (c.sH r₁)) (c.uH u)) (c.sH r₁)) hgH) with
    ⟨h, _⟩ | ⟨h, _⟩
  · exact hnt1 (neg_eq_zero.mp h)
  · exact hw1 (c.Ue.injective (by simpa [u] using h))

private theorem split_r1_eq_neg_one {a b u₁ v₁ u₂ v₂ u₃ v₃ : c.U} {r₁ r₂ r₃ : ZMod p}
    (hab : c.ψ a + c.ψ b = 2) (h1 : c.IsSplit a⁻¹ 1 3 2 u₁ r₁ v₁)
    (h2 : c.IsSplit (a * b⁻¹) 3 2 1 u₂ r₂ v₂) (h3 : c.IsSplit b 2 1 3 u₃ r₃ v₃) : r₁ = -1 := by
  have : Fact p.Prime := ⟨c.hp⟩; let : CommGroup c.U := c.commU
  have h12 : (1 : ZMod p) ≠ 2 := fun h ↦ one_ne_zero (by linear_combination -h : (1 : ZMod p) = 0)
  have h23 : (2 : ZMod p) ≠ 3 := fun h ↦ one_ne_zero (by linear_combination -h : (1 : ZMod p) = 0)
  have hnt1 : r₁ ≠ 0 := c.nt_sUs h12 h1; have hnt3 : r₃ ≠ 0 := c.nt_sUs h23 h3
  have habp : c.ψ (a ^ p) + c.ψ (b ^ p) = 2 := by
    have h2p : (2 : F) ^ p = 2 := by
      rw [← map_ofNat (algebraMap (ZMod p) F) 2, ← map_pow, ZMod.pow_card]
    simpa [map_add, frobenius_def, ψ, h2p] using congrArg (frobenius F p) hab
  have hDs2 := c.word_Ds2 hab h1 h2 h3
  have hDs2p := c.word_Ds2 habp (by simpa [inv_pow] using c.sUs_pow_p h1)
    (by simpa [mul_pow, inv_pow] using c.sUs_pow_p h2) (c.sUs_pow_p h3)
  let w₁ : c.U := ⟨c.t 1 * (v₂ : G) * (c.t 1)⁻¹, by simpa [c.t_neg] using c.t_conj_U (-1) v₂⟩ * u₃
  let w₂ : c.U := v₃ * ⟨c.t 2 * (u₁ : G) * (c.t 2)⁻¹, by simpa [c.t_neg] using c.t_conj_U (-2) u₁⟩
  let w₃ : c.U := v₁ * ⟨(c.t 1)⁻¹ * (u₂ : G) * c.t 1, c.t_conj_U 1 u₂⟩
  have hcp : ∀ (x : c.U) (k : ZMod p),
      (((⟨(c.t k)⁻¹ * (x : G) * c.t k, c.t_conj_U k x⟩ : c.U) ^ p : c.U) : G) =
        (c.t k)⁻¹ * ((x ^ p : c.U) : G) * c.t k := fun x k ↦ by simp [conj_pow]
  refine c.eq_neg_one_of_clean hnt1 (c.elim_w (w₁ := w₁) (w₂ := w₂) (w₃ := w₃) hnt1 hnt3 hDs2 ?_)
  have e1 := hcp v₂ (-1); have e2 := hcp u₁ (-2); have e3 := hcp u₂ 1
  simp only [c.t_neg, inv_inv] at e1 e2 e3
  simpa only [w₁, w₂, w₃, mul_pow, Subgroup.coe_mul, e1, e2, e3] using hDs2p

private theorem mem_E_conj_t3 (a : c.U) (ha : Algebra.norm (ZMod p) (2 - c.ψ a) = 1) :
    let a' : c.U := ⟨(c.t 3)⁻¹ * (a : G)⁻¹ * c.t 3, by simpa using c.t_conj_U 3 a⁻¹⟩
    Algebra.norm (ZMod p) (2 - c.ψ a') = 1 := by
  have : Fact p.Prime := ⟨c.hp⟩
  have h2a0 : 2 - c.ψ a ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← ha, h0, Algebra.norm_zero])
  let b : c.U := c.Ue ⟨Units.mk0 (2 - c.ψ a) h2a0,
    (mem_rootsOfUnity_iff_norm_eq_one c.hp c.hcard _).mpr ha⟩
  have hab : c.ψ a + c.ψ b = 2 := by rw [show c.ψ b = 2 - c.ψ a by simp [b, ψ]]; ring
  obtain ⟨u₁, r₁, v₁, h1⟩ := c.split_sUs a⁻¹ 1 3 2
  obtain ⟨u₂, r₂, v₂, h2⟩ := c.split_sUs (a * b⁻¹) 3 2 1
  obtain ⟨u₃, r₃, v₃, h3⟩ := c.split_sUs b 2 1 3
  have hr1 : r₁ = -1 := c.split_r1_eq_neg_one hab h1 h2 h3
  let a' : c.U := ⟨(c.t 3)⁻¹ * (a : G)⁻¹ * c.t 3, by simpa using c.t_conj_U 3 a⁻¹⟩
  have hstep : (a' : G)⁻¹ * c.s 1 * (a' : G) * (c.s 2)⁻¹ = (v₁ : G)⁻¹ * (c.s 1)⁻¹ * (v₁ : G) := by
    have ha'uv : (a' : G) = (u₁ : G) * (v₁ : G) := by simpa [a'] using c.sUs_modP h1
    rw [IsSplit, hr1, InvMemClass.coe_inv, c.s_neg] at h1
    change c.s 1 * (a' : G) * (c.s 2)⁻¹ = _ at h1
    calc _ = ((u₁ : G) * (v₁ : G))⁻¹ * ((u₁ : G) * (c.s 1)⁻¹ * (v₁ : G)) := by
          rw [← h1, ← ha'uv]; group
      _ = _ := by group
  have hPeq : (a' : G)⁻¹ * c.s 1 * (a' : G) * ((v₁ : G)⁻¹ * c.s 1 * (v₁ : G)) = c.s 2 := by
    have hcomm : c.s 2 * ((v₁ : G)⁻¹ * c.s 1 * (v₁ : G)) = ((v₁ : G)⁻¹ * c.s 1 * (v₁ : G)) * c.s 2
      := by rw [s, s, c.ψ_act, ← c.pe_add, ← c.pe_add, add_comm]
    calc _ = ((a' : G)⁻¹ * c.s 1 * (a' : G) * (c.s 2)⁻¹) *
          (c.s 2 * ((v₁ : G)⁻¹ * c.s 1 * (v₁ : G))) := by group
      _ = ((v₁ : G)⁻¹ * (c.s 1)⁻¹ * (v₁ : G)) * (((v₁ : G)⁻¹ * c.s 1 * (v₁ : G)) * c.s 2) := by
        rw [hstep, hcomm]
      _ = _ := by group
  rw [s, s, c.ψ_act, c.ψ_act, ← c.pe_add] at hPeq
  have hsum : c.ψ a' + c.ψ v₁ = 2 := by simpa [map_one, map_ofNat] using c.pe_inj hPeq
  dsimp only; rw [show 2 - c.ψ a' = c.ψ v₁ by linear_combination -hsum]
  exact (mem_rootsOfUnity_iff_norm_eq_one c.hp c.hcard _).mp (c.Ue.symm v₁).prop

private theorem inv_closed (c : Ctx G F p q) : ∀ x : F,
    Algebra.norm (ZMod p) x = 1 → Algebra.norm (ZMod p) (2 - x) = 1 →
    Algebra.norm (ZMod p) x⁻¹ = 1 ∧ Algebra.norm (ZMod p) (2 - x⁻¹) = 1 := by
  have : Fact p.Prime := ⟨c.hp⟩; intro x hx h2x
  have hx0 : x ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hx, h0, Algebra.norm_zero])
  refine ⟨by have hmul : Algebra.norm (ZMod p) x⁻¹ * Algebra.norm (ZMod p) x = 1 := by
               rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
             rwa [hx, mul_one] at hmul, ?_⟩
  let a : c.U := c.Ue ⟨Units.mk0 x hx0, (mem_rootsOfUnity_iff_norm_eq_one c.hp c.hcard _).mpr hx⟩
  have hxa : c.ψ a = x := by simp [a, ψ]
  let f : c.U → c.U := fun u ↦ ⟨(c.t 3)⁻¹ * (u : G)⁻¹ * c.t 3, by simpa using c.t_conj_U 3 u⁻¹⟩
  have hf_iter : ∀ n : ℕ, Algebra.norm (ZMod p) (2 - c.ψ (f^[n] a)) = 1 := fun n ↦ by
    induction n with
    | zero => simpa [hxa] using h2x
    | succ k ih => rw [Function.iterate_succ_apply']; exact c.mem_E_conj_t3 _ ih
  have hf_odd : ∀ k : ℕ, (f^[2 * k + 1] a : G) =
      (c.t (3 * (2 * k + 1)))⁻¹ * (a : G)⁻¹ * c.t (3 * (2 * k + 1)) := fun k ↦ by
    induction k with
    | zero => simp [f]
    | succ n ih =>
      have hf2 : ∀ u : c.U, (f (f u) : G) = (c.t 6)⁻¹ * (u : G) * c.t 6 := fun u ↦ by
        simp only [f, mul_inv_rev, inv_inv, show c.t 6 = c.t 3 * c.t 3 by rw [← c.t_add]; norm_num]
        group
      rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega, Function.iterate_add_apply,
        Function.iterate_succ_apply', Function.iterate_one, hf2, ih,
        ← show c.t (3 * (2 * (n : ZMod p) + 1)) * c.t 6 =
          c.t (3 * (2 * ((n + 1 : ℕ) : ZMod p) + 1)) by rw [← c.t_add]; congr 1; push_cast; ring]
      group
  rcases c.hpod with ⟨k, hk⟩
  have hfp : f^[p] a = a⁻¹ := Subtype.ext <| by
    rw [show (f^[p] a : G) = (f^[2 * k + 1] a : G) by congr 2, hf_odd k,
      show (3 * (2 * (k : ZMod p) + 1) : ZMod p) = 0 by
        have : ((2 * k + 1 : ℕ) : ZMod p) = 0 := by rw [← hk, ZMod.natCast_self]
        push_cast at this; linear_combination 3 * this,
      show c.t 0 = 1 by simp [t, s, pe], inv_one, one_mul, mul_one, InvMemClass.coe_inv]
  have hres := hf_iter p
  rwa [hfp, show c.ψ a⁻¹ = (c.ψ a)⁻¹ by simp [ψ, Units.val_inv_eq_inv_val], hxa] at hres

end Ctx

public section

/-! ### Main theorem: Bender-Glauberman, Appendix C, Theorem C -/

/-- **Bender-Glauberman, Appendix C, Theorem C.** Let `p`, `q` be primes, `F` a field of order
`p ^ q`, and suppose `(p ^ q - 1) / (p - 1)` is prime to `p - 1`. Inside a finite group `G`, let `P`
be a copy of `(F, +)` and `U` a copy of the norm-one subgroup
`rootsOfUnity ((p ^ q - 1) / (p - 1)) F` of `Fˣ`, with `P ⊓ U = ⊥` and `U` acting on `P` by
conjugation as multiplication of scalars. Let `Q` be an abelian subgroup of order prime to `p`,
normalized by the prime-field line `P₀ ⊆ P`, and let `y ∈ Q` conjugate `P₀` into the normalizer of
`U`. Then `p ≤ q`. -/
theorem appendixC_prime_le {G : Type*} [Group G] [Finite G] {F : Type*} [Field F] [Finite F]
    {p q : ℕ} [CharP F p] [Algebra (ZMod p) F]
    (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card F = p ^ q)
    (hcop : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1))
    (P U Q : Subgroup G) (Pe : Multiplicative F ≃* P)
    (Ue : rootsOfUnity ((p ^ q - 1) / (p - 1)) F ≃* U)
    (hPU : P ⊓ U = ⊥)
    (hact : ∀ (z : F) (w : rootsOfUnity ((p ^ q - 1) / (p - 1)) F),
      (Ue w : G)⁻¹ * (Pe (Multiplicative.ofAdd z) : G) * (Ue w : G) =
        (Pe (Multiplicative.ofAdd (z * ((w : Fˣ) : F))) : G))
    (hQab : ∀ x ∈ Q, ∀ z ∈ Q, x * z = z * x)
    (hQp : Nat.Coprime (Nat.card Q) p)
    (hQnorm : ∀ r : ZMod p,
      (Pe (Multiplicative.ofAdd (algebraMap (ZMod p) F r)) : G) ∈
        Subgroup.normalizer (Q : Set G))
    (y : Q) (hUnorm : ∀ r : ZMod p,
      (y : G)⁻¹ * (Pe (Multiplicative.ofAdd (algebraMap (ZMod p) F r)) : G) * (y : G) ∈
        Subgroup.normalizer (U : Set G)) : p ≤ q := by
  by_contra hlt; push Not at hlt
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hp5, hq3, hpod, _⟩ := appendixC_prime_bounds_of_lt hp hq hcop hlt
  have hr_pow : ∀ r : ZMod p, (Pe (Multiplicative.ofAdd (algebraMap (ZMod p) F r)) : G) =
      (Pe (Multiplicative.ofAdd (1 : F)) : G) ^ r.val := fun r ↦ by
    rw [show algebraMap (ZMod p) F r = (r.val : F) by
        rw [← map_natCast (algebraMap (ZMod p) F), ZMod.natCast_zmod_val],
      ← SubgroupClass.coe_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  have hs_pow_p : (Pe (Multiplicative.ofAdd (1 : F)) : G) ^ p = 1 := by
    rw [← SubgroupClass.coe_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
      CharP.cast_eq_zero, ofAdd_zero, map_one, OneMemClass.coe_one]
  obtain ⟨Q₁, hQ₁Q, hQ₁norm, hQ₁fix, y₁, hy₁Q₁, hy₁_conj⟩ :=
    exists_coprime_norm_ker_conj hp.one_lt hQab hQp (by simpa using hQnorm 1) hs_pow_p y
  let c : Ctx G F p q :=
    { hp, hp5, hq3, hpod, hcard, hcop, P, U, Q := Q₁, hQfin := inferInstance, Pe, Ue, hPU, hact,
      hQab := fun a ha b hb ↦ hQab a (hQ₁Q ha) b (hQ₁Q hb),
      hQp := hQp.coprime_dvd_left (Subgroup.card_dvd_of_le hQ₁Q),
      hQnorm := fun r ↦ hr_pow r ▸ pow_mem hQ₁norm r.val, hQfix := hQ₁fix, y := ⟨y₁, hy₁Q₁⟩,
      hUnorm := fun r ↦ by
        change y₁⁻¹ * _ * y₁ ∈ _; rw [hr_pow r, conj_pow, hy₁_conj, ← conj_pow, ← hr_pow r]
        exact hUnorm r }
  obtain ⟨a, ha, h2a, ha1⟩ := appendixC_exists_norm_one_pair hp hq hcard hcop hlt
  exact absurd (appendixC_le_of_inv_closed hp hq.pos hcard a ha h2a ha1 c.inv_closed) (by omega)

/-! ### Concrete checks and sharpness examples -/

/-- Check at `p = 5, q = 3`: `(5 ^ 3 - 1) / 4 = 31` is coprime to `4`, and `5 ≤ 3` is false. -/
example : (5 ^ 3 - 1) / (5 - 1) = 31 ∧ Nat.Coprime 31 4 ∧ ¬ 5 ≤ 3 := by decide

/-- Sharpness of `hact` at `p = 5, q = 3`: in `F_125 × C_31` with trivial action, every hypothesis
except `hact` holds while `5 ≤ 3` fails. -/
example : have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let F := GaloisField 5 3
    let G := Multiplicative F × rootsOfUnity 31 F
    let P : Subgroup G := (MonoidHom.inl (Multiplicative F) (rootsOfUnity 31 F)).range
    let U : Subgroup G := (MonoidHom.inr (Multiplicative F) (rootsOfUnity 31 F)).range
    P ⊓ U = ⊥ ∧ (∀ r : ZMod 5, ((Multiplicative.ofAdd (algebraMap (ZMod 5) F r), 1) : G) ∈
      Subgroup.normalizer ((⊥ : Subgroup G) : Set G)) ∧
    (∀ r : ZMod 5, (1 : G)⁻¹ * (Multiplicative.ofAdd (algebraMap (ZMod 5) F r), 1) * 1 ∈
      Subgroup.normalizer (U : Set G)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, fun _ ↦ Subgroup.mem_normalizer_iff.mpr fun ⟨a, b⟩ ↦ by simp [Prod.ext_iff],
    fun _ ↦ Subgroup.mem_normalizer_iff.mpr fun ⟨a, b⟩ ↦ by simp [Prod.ext_iff]⟩
  ext ⟨x, y⟩; simp [Prod.ext_iff, eq_comm, and_comm]

/-- Check at `p = 2`: `(2 ^ q - 1) / (2 - 1)` is coprime to `2 - 1`, and `2 ≤ q` for prime `q`. -/
example {q : ℕ} (hq : q.Prime) : Nat.Coprime ((2 ^ q - 1) / (2 - 1)) (2 - 1) ∧ 2 ≤ q :=
  ⟨Nat.coprime_one_right _, hq.two_le⟩

end
end

end TauCeti.GroupTheory.OddOrder
