/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.GroupTheory.FiniteAbelian.PGroupClass

import Mathlib.Data.FunLike.Fintype
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Combinatorics.Enumerative.Partition.ColumnSquares
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.Torsion
import TauCeti.GroupTheory.Index.Comap
import TauCeti.Algebra.Group.Hom.SurjectionCount

/-!
# Counting injective homomorphisms and automorphisms of finite abelian `p`-groups

The Cohen–Lenstra weight of a finite abelian `p`-group `A` is proportional to `1 / |Aut A|`. This
file counts the automorphisms of the standard representative
`A_λ = ZMod (p ^ λ₀) × ZMod (p ^ λ₁) × ⋯` of a class `(n, λ)` (`TauCeti.FinAbPGroupClass`), with
the parts `λ₀ ≥ λ₁ ≥ ⋯` of `λ` in decreasing order. More generally it counts the injective
homomorphisms from `A_λ` into any finite abelian group `X`; these are the automorphisms when
`X = A_λ`, since an injective endomorphism of a finite group is bijective.

The count is in terms of the orders of the torsion subgroups `X[p ^ k]` of the target:
`|Inj(A_λ, X)| = ∏ₖ (|X[p ^ λₖ]| - p ^ k · |X[p ^ (λₖ - 1)]|)`. For `X = A_λ`, where
`|A_λ[p ^ k]| = p ^ ∑ⱼ min k λⱼ` (`TauCeti.FinAbPGroupClass.card_torsionBy_pow`), this gives
`|Aut A_λ| = ∏ₖ (p ^ (∑ⱼ min λₖ λⱼ) - p ^ (k + ∑ⱼ min (λₖ - 1) λⱼ))`, an equivalent form of
the formula of Hillar and Rhea: with `d = #{j | λₖ ≤ λⱼ}` the `k`-th factor is
`p ^ (∑ⱼ min (λₖ - 1) λⱼ) · (p ^ d - p ^ k)`. For instance
`|Aut (ZMod (p ^ 2) × ZMod p)| = (p ^ 3 - p ^ 2) (p ^ 2 - p) = p ^ 3 (p - 1) ^ 2`.

Regrouping the factors by the blocks of equal parts gives the form in which the count enters the
Cohen–Lenstra weights: with `λ'` the conjugate partition and `mᵢ` the multiplicity of the part `i`,
`|Aut A_λ| = p ^ (∑ᵢ (λ'ᵢ) ^ 2) · ∏ᵢ (p⁻¹; p⁻¹)_{mᵢ}`, where
`(q; q)_m = (1 - q) (1 - q ^ 2) ⋯ (1 - q ^ m)`. For instance `λ = (2, 1)` has `λ' = (2, 1)` and
`m₁ = m₂ = 1`, giving `p ^ 5 (1 - p⁻¹) ^ 2 = p ^ 3 (p - 1) ^ 2` again.

## Main results

* `TauCeti.injective_iff_of_prod_zmod`: a homomorphism out of `B × ZMod (p ^ e)` is injective
  exactly when its restriction `g` to `B` is, and the image of the elements of order `p` of the
  new factor avoids the image under `g` of the elements of `B` killed by `p`.
* `TauCeti.natCard_injective_prod_zmod`: if every element of `B` killed by `p` is a multiple of
  `p ^ (e - 1)`, then `|Inj(B × ZMod (p ^ e), X)| =
  |Inj(B, X)| · (|X[p ^ e]| - |B[p]| · |X[p ^ (e - 1)]|)`.
* `TauCeti.natCard_injective_pi_zmod`: the product formula for `Inj(∏ᵢ ZMod (p ^ eᵢ), X)` with
  `e₀ ≥ e₁ ≥ ⋯ ≥ 1`.
* `TauCeti.FinAbPGroupClass.natCard_injective_toGroup`,
  `TauCeti.FinAbPGroupClass.natCard_addEquiv_toGroup`: the counts for the representatives.
* `TauCeti.FinAbPGroupClass.natCard_addEquiv_toGroup_eq_pow_mul_prod_qPochhammer`: the
  automorphism count `p ^ (∑ᵢ (λ'ᵢ) ^ 2) · ∏ᵢ (p⁻¹; p⁻¹)_{mᵢ}` in terms of the conjugate
  partition and the multiplicities of the parts.

## Proof

An injective homomorphism is built one cyclic factor at a time, the smallest factor
`ZMod (p ^ e)` last. Its kernel is a `p`-group, so it is injective exactly when no element of
order `p` lies in the kernel; for an injective restriction `g` to the earlier factors this says
that `p ^ (e - 1) • x`, for `x` the image of `1`, avoids the subgroup `S = g(B[p])` of `X[p]`. As
the earlier factors are at least as large, `S` lies in `p ^ (e - 1) • X[p ^ e]`, and the `x` in
`X[p ^ e]` with `p ^ (e - 1) • x ∈ S` are the preimage of `S` under multiplication by
`p ^ (e - 1)`, whose kernel is `X[p ^ (e - 1)]`. So `x` can be chosen in
`|X[p ^ e]| - |S| · |X[p ^ (e - 1)]|` ways, independently of `g`, and `|S| = p ^ k` after `k`
factors.

For the conjugate form, the `k`-th factor is `p ^ (∑ⱼ min λₖ λⱼ) (1 - p ^ (k - dₖ))`, where
`dₖ = #{j | λₖ ≤ λⱼ}` is the last position of the block of parts equal to `λₖ`
(`List.SortedGE.prod_countP_sub_eq_prod_count` regroups these factors block by block), and
`∑ₖ ∑ⱼ min λₖ λⱼ = ∑ᵢ (λ'ᵢ) ^ 2`
(`Nat.Partition.sum_map_sum_map_min_eq_sum_sq_conjugate_parts`).

## References

* C. J. Hillar, D. L. Rhea, *Automorphisms of finite abelian groups*, Amer. Math. Monthly 114
  (2007), Theorem 4.1.
* P. Majumder, *An elementary proof of a power series identity for the weighted sum of all finite
  abelian p-groups*, arXiv:1407.3066, Lemma 3.
-/

public section

open Function

namespace TauCeti

variable {B X : Type*} [AddCommGroup B] [AddCommGroup X] {p e : ℕ}

/-- The step of the injectivity criterion: under its hypotheses, a kernel element killed by `p`
vanishes. Such an element is `(b, p ^ (e - 1) • t)`; if `p ∣ t.val` it is `(b, 0)`, and otherwise
`p ^ (e - 1) • f (0, 1)` is a multiple of `t.val • p ^ (e - 1) • f (0, 1) = -g b`. -/
private theorem eq_zero_of_nsmul_eq_zero (hp : p.Prime) (he : e ≠ 0) (f : B × ZMod (p ^ e) →+ X)
    (hg : Injective (f.comp (AddMonoidHom.inl B (ZMod (p ^ e)))))
    (hx : p ^ (e - 1) • f (0, 1) ∉
      (AddSubgroup.torsionBy B p).map (f.comp (AddMonoidHom.inl B (ZMod (p ^ e)))))
    {y : B × ZMod (p ^ e)} (hy : f y = 0) (hpy : p • y = 0) : y = 0 := by
  set g := f.comp (AddMonoidHom.inl B (ZMod (p ^ e)))
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set w := p ^ (e - 1) • f (0, 1)
  have hw : p • w = 0 := by rw [smul_smul, mul_pow_sub_one he, f.nsmul_apply_zero_one]
  obtain ⟨b, c⟩ := y
  rw [Prod.smul_mk, Prod.mk_eq_zero] at hpy
  obtain ⟨t, rfl⟩ := ZMod.exists_pow_nsmul_eq_of_nsmul_eq_zero hp.ne_zero he le_rfl hpy.2
  have key : g b + t.val • w = 0 := by
    have h1 : ((b, p ^ (e - 1) • t) : B × ZMod (p ^ e)) = (b, 0) + p ^ (e - 1) • (0, t) := by
      ext <;> simp
    rw [h1, map_add, map_nsmul, f.apply_prod_zmod 0 t, map_zero, zero_add, smul_comm] at hy
    simpa [g] using hy
  by_cases hpt : p ∣ t.val
  · obtain ⟨s, hs⟩ := hpt
    have ht0 : p ^ (e - 1) • t = 0 := by
      rw [← ZMod.natCast_zmod_val t, hs, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨s, by rw [← mul_pow_sub_one he]; ring⟩
    rw [hs, mul_comm, ← smul_smul, hw, smul_zero, add_zero] at key
    rw [hg (key.trans (map_zero g).symm), ht0, Prod.mk_zero_zero]
  · refine (hx ?_).elim
    have hcop : Nat.Coprime t.val p :=
      Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt)
    have hv : t.val • w ∈ (AddSubgroup.torsionBy B p).map g := by
      refine ⟨-b, (AddSubgroup.torsionBy.nsmul_iff).2 (by rw [smul_neg, hpy.1, neg_zero]), ?_⟩
      rw [map_neg, neg_eq_iff_eq_neg, eq_neg_iff_add_eq_zero]
      exact key
    -- `w = gcdA • (t.val • w) + gcdB • (p • w)`, by Bézout for the coprime `t.val` and `p`.
    have hbez : w = t.val.gcdA p • t.val • w := by
      simpa [hcop, add_zsmul, mul_comm _ (Nat.gcdA _ _), mul_comm _ (Nat.gcdB _ _), mul_zsmul, hw,
        -ZMod.natCast_val] using congrArg (· • w) (Nat.gcd_eq_gcd_ab t.val p)
    rw [hbez]
    exact zsmul_mem hv _

/-- **Injectivity criterion for one more cyclic factor.** A homomorphism `f` out of
`B × ZMod (p ^ e)`, with `p` prime and `e ≠ 0`, is injective exactly when its restriction `g` to
`B` is injective and `p ^ (e - 1) • f (0, 1)`, the image of the elements of order `p` of the new
factor, does not lie in the image under `g` of the elements of `B` killed by `p`. -/
theorem injective_iff_of_prod_zmod (hp : p.Prime) (he : e ≠ 0) (f : B × ZMod (p ^ e) →+ X) :
    Injective f ↔ Injective (f.comp (AddMonoidHom.inl B (ZMod (p ^ e)))) ∧
      p ^ (e - 1) • f (0, 1) ∉
        (AddSubgroup.torsionBy B p).map (f.comp (AddMonoidHom.inl B (ZMod (p ^ e)))) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨fun hf ↦ ⟨?_, ?_⟩, fun ⟨hg, hx⟩ ↦ (injective_iff_map_eq_zero f).2 fun y hy ↦ ?_⟩
  · exact fun b b' h ↦ Prod.mk_left_injective 0 (hf (by simpa using h))
  · -- Otherwise `(b, -p ^ (e - 1))` would be a nonzero element of the kernel.
    rintro ⟨b, -, hbx⟩
    have h0 : f (b, -((p ^ (e - 1) : ℕ) : ZMod (p ^ e))) = 0 := by
      have : ((b, -((p ^ (e - 1) : ℕ) : ZMod (p ^ e))) : B × ZMod (p ^ e)) =
          (b, 0) - p ^ (e - 1) • (0, 1) := by
        ext <;> simp
      rw [this, map_sub, map_nsmul, ← hbx]
      simp
    have h1 := congrArg Prod.snd (hf (h0.trans (map_zero f).symm))
    rw [Prod.snd_zero, neg_eq_zero, ZMod.natCast_eq_zero_iff,
      Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h1
    omega
  · -- Every kernel element is killed by `p ^ e`; induct on the power of `p` killing it.
    have hpow : p ^ e • y = 0 := by
      obtain ⟨b, c⟩ := y
      have hc : p ^ e • c = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have h0 : f (p ^ e • (b, c)) = 0 := by rw [map_nsmul, hy, nsmul_zero]
      rw [Prod.smul_mk, hc, AddMonoidHom.apply_prod_zmod, ZMod.val_zero, zero_smul, add_zero] at h0
      rw [Prod.smul_mk, hg (h0.trans (map_zero _).symm), hc, Prod.mk_zero_zero]
    suffices ∀ k (y : B × ZMod (p ^ e)), f y = 0 → p ^ k • y = 0 → y = 0 from this e y hy hpow
    intro k
    induction k with
    | zero => exact fun y _ hy ↦ by simpa using hy
    | succ k ih =>
      refine fun y hy hk ↦ eq_zero_of_nsmul_eq_zero hp he f hg hx hy
        (ih _ (by rw [map_nsmul, hy, nsmul_zero]) ?_)
      rwa [smul_smul, ← pow_succ]

/-- Restricting the injective homomorphisms `B × ZMod (p ^ e) →+ X` to `B`, the fibre over an
injective `g` has `|X[p ^ e]| - |B[p]| · |X[p ^ (e - 1)]|` elements, provided every element of
`B` killed by `p` is a multiple of `p ^ (e - 1)`. -/
private theorem natCard_fiber_eq [Finite X] (he : e ≠ 0)
    (hB : ∀ b : B, p • b = 0 → ∃ c : B, p ^ (e - 1) • c = b) {g : B →+ X} (hg : Injective g) :
    Nat.card {x : AddSubgroup.torsionBy X (p ^ e : ℕ) //
        p ^ (e - 1) • (x : X) ∉ (AddSubgroup.torsionBy B p).map g} =
      Nat.card (AddSubgroup.torsionBy X (p ^ e : ℕ)) - Nat.card (AddSubgroup.torsionBy B p) *
        Nat.card (AddSubgroup.torsionBy X (p ^ (e - 1) : ℕ)) := by
  have hpe := mul_pow_sub_one he p
  classical
  let φ : AddSubgroup.torsionBy X (p ^ e : ℕ) →+ X :=
    AddMonoidHom.mk' (fun x ↦ p ^ (e - 1) • (x : X)) fun a b ↦ by simp
  set S := (AddSubgroup.torsionBy B p).map g
  have hS : S ≤ φ.range := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨c, rfl⟩ := hB b (AddSubgroup.torsionBy.nsmul_iff.1 hb)
    refine ⟨⟨g c, AddSubgroup.torsionBy.nsmul_iff.2 ?_⟩, by simp [φ]⟩
    rw [← map_nsmul, ← hpe, ← smul_smul, AddSubgroup.torsionBy.nsmul_iff.1 hb, map_zero]
  have hker : Nat.card φ.ker = Nat.card (AddSubgroup.torsionBy X (p ^ (e - 1) : ℕ)) := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.val.val, AddSubgroup.torsionBy.nsmul_iff.2 (by
          simpa [φ] using AddMonoidHom.mem_ker.1 x.property)⟩
        invFun := fun y ↦ ⟨⟨y.val, AddSubgroup.torsionBy.nsmul_iff.2 ?_⟩, ?_⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    · rw [← hpe, ← smul_smul, AddSubgroup.torsionBy.nsmul_iff.1 y.property, smul_zero]
    · simpa [φ] using AddSubgroup.torsionBy.nsmul_iff.1 y.property
  have hcompl := (Nat.card_sum (α := S.comap φ) (β := {x // φ x ∉ S})).symm.trans
    (Nat.card_congr (Equiv.sumCompl fun x ↦ φ x ∈ S))
  rw [AddSubgroup.natCard_comap_of_le_range S φ hS, hker, AddSubgroup.card_map_of_injective hg,
    Nat.mul_comm] at hcompl
  have : Nat.card {x : AddSubgroup.torsionBy X (p ^ e : ℕ) // p ^ (e - 1) • (x : X) ∉ S} =
      Nat.card {x // φ x ∉ S} := Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [φ])
  omega

/-- **Counting injective homomorphisms out of `B × ZMod (p ^ e)`.** Let `p` be prime, `e ≠ 0`,
and suppose every element of `B` killed by `p` is a multiple of `p ^ (e - 1)` (for instance `B` is
a product of cyclic groups of orders `p ^ eᵢ` with `eᵢ ≥ e`). Then the injective homomorphisms
`B × ZMod (p ^ e) →+ X` into a finite group `X` number
`|Inj(B, X)| · (|X[p ^ e]| - |B[p]| · |X[p ^ (e - 1)]|)`. -/
theorem natCard_injective_prod_zmod [Finite X] (hp : p.Prime) (he : e ≠ 0)
    (hB : ∀ b : B, p • b = 0 → ∃ c : B, p ^ (e - 1) • c = b) :
    Nat.card {f : B × ZMod (p ^ e) →+ X // Injective f} =
      Nat.card {g : B →+ X // Injective g} *
        (Nat.card (AddSubgroup.torsionBy X (p ^ e : ℕ)) - Nat.card (AddSubgroup.torsionBy B p) *
          Nat.card (AddSubgroup.torsionBy X (p ^ (e - 1) : ℕ))) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow he hp.one_lt⟩
  let res (f : {f : B × ZMod (p ^ e) →+ X // Injective f}) : {g : B →+ X // Injective g} :=
    ⟨_, ((injective_iff_of_prod_zmod hp he f.val).1 f.property).1⟩
  rcases isEmpty_or_nonempty {g : B →+ X // Injective g} with hB0 | ⟨⟨g₀, hg₀⟩⟩
  · have : IsEmpty {f : B × ZMod (p ^ e) →+ X // Injective f} := ⟨fun f ↦ hB0.false (res f)⟩
    simp
  have : Finite B := Finite.of_injective g₀ hg₀
  have : Finite (B × ZMod (p ^ e) →+ X) := FunLike.finite _
  have : Finite (B →+ X) := FunLike.finite _
  have : Fintype {g : B →+ X // Injective g} := Fintype.ofFinite _
  -- The fibre of `res` over `g` is parametrised by the image of `(0, 1)`.
  have hfib (g : {g : B →+ X // Injective g}) :
      Nat.card {f // res f = g} =
        Nat.card {x : AddSubgroup.torsionBy X (p ^ e : ℕ) // p ^ (e - 1) • (x : X) ∉
          (AddSubgroup.torsionBy B p).map g.val} := by
    refine Nat.card_congr
      { toFun := fun f ↦ ⟨⟨f.val.val (0, 1), AddSubgroup.torsionBy.nsmul_iff.2 ?_⟩, ?_⟩
        invFun := fun x ↦ ⟨⟨g.val.coprod
          (ZMod.liftOfNsmulEqZero x.val.val (AddSubgroup.torsionBy.nsmul_iff.1 x.val.property)),
          (injective_iff_of_prod_zmod hp he _).2 ⟨?_, ?_⟩⟩, Subtype.ext ?_⟩
        left_inv := fun f ↦ Subtype.ext <| Subtype.ext <| AddMonoidHom.ext fun ⟨b, c⟩ ↦ ?_
        right_inv := fun x ↦ Subtype.ext <| Subtype.ext ?_ }
    · exact f.val.val.nsmul_apply_zero_one
    · have h2 := ((injective_iff_of_prod_zmod hp he f.val.val).1 f.val.property).2
      have hres : f.val.val.comp (AddMonoidHom.inl B _) = g.val := congrArg Subtype.val f.property
      rwa [hres] at h2
    · simpa using g.property
    · simpa using x.property
    · simp [res]
    · have hres := congrArg Subtype.val f.property
      simp only [res] at hres
      rw [f.val.val.apply_prod_zmod b c, hres]
      simp [ZMod.liftOfNsmulEqZero_apply]
    · simp
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv res), Nat.card_sigma,
    Finset.sum_congr rfl fun g _ ↦ (hfib g).trans (natCard_fiber_eq he hB g.property),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

/-- **Counting injective homomorphisms out of a product of cyclic `p`-groups.** Let `p` be prime
and `e₀ ≥ e₁ ≥ ⋯ ≥ e_{r-1} ≥ 1`. The injective homomorphisms from
`ZMod (p ^ e₀) × ⋯ × ZMod (p ^ e_{r-1})` to a finite abelian group `X` number
`∏ₖ (|X[p ^ eₖ]| - p ^ k · |X[p ^ (eₖ - 1)]|)`. -/
theorem natCard_injective_pi_zmod [Finite X] (hp : p.Prime) {r : ℕ} (e : Fin r → ℕ)
    (he : Antitone e) (he0 : ∀ i, e i ≠ 0) :
    Nat.card {f : (∀ i, ZMod (p ^ e i)) →+ X // Injective f} =
      ∏ k : Fin r, (Nat.card (AddSubgroup.torsionBy X (p ^ e k : ℕ)) -
        p ^ (k : ℕ) * Nat.card (AddSubgroup.torsionBy X (p ^ (e k - 1) : ℕ))) := by
  induction r with
  | zero =>
    rw [Fin.prod_univ_zero, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun f g ↦ Subtype.ext <| AddMonoidHom.ext fun x ↦ ?_⟩,
      ⟨⟨0, injective_of_subsingleton _⟩⟩⟩
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  | succ r ih =>
    -- Split off the last, smallest, cyclic factor.
    let E : (∀ i, ZMod (p ^ e i)) ≃+
        (∀ i : Fin r, ZMod (p ^ e i.castSucc)) × ZMod (p ^ e (Fin.last r)) :=
      { ((Fin.snocEquiv fun i ↦ ZMod (p ^ e i)).symm.trans (Equiv.prodComm _ _)) with
        map_add' := fun _ _ ↦ rfl }
    have : NeZero p := ⟨hp.ne_zero⟩
    have hB : ∀ b : ∀ i : Fin r, ZMod (p ^ e i.castSucc), p • b = 0 →
        ∃ c, p ^ (e (Fin.last r) - 1) • c = b := by
      intro b hb
      choose c hc using fun i ↦ ZMod.exists_pow_nsmul_eq_of_nsmul_eq_zero hp.ne_zero
        (he0 (Fin.last r)) (he (Fin.le_last i.castSucc)) (congrFun hb i)
      exact ⟨c, funext hc⟩
    have hBp :
        Nat.card (AddSubgroup.torsionBy (∀ i : Fin r, ZMod (p ^ e i.castSucc)) p) = p ^ r := by
      rw [Nat.card_congr (TauCeti.AddSubgroup.torsionByPiEquiv _ _).toEquiv, Nat.card_pi]
      simp only [ZMod.card_torsionBy, Nat.gcd_eq_left (dvd_pow_self p (he0 _)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hE : Nat.card {f : (∀ i, ZMod (p ^ e i)) →+ X // Injective f} =
        Nat.card {f : (∀ i : Fin r, ZMod (p ^ e i.castSucc)) × ZMod (p ^ e (Fin.last r)) →+ X //
          Injective f} :=
      Nat.card_congr ((E.addMonoidHomCongrLeftEquiv (N := X)).subtypeEquiv fun f ↦ by
        rw [AddEquiv.addMonoidHomCongrLeftEquiv_apply, AddMonoidHom.coe_comp,
          AddEquiv.coe_toAddMonoidHom]
        exact (EquivLike.injective_comp E.symm f).symm)
    rw [hE,
      natCard_injective_prod_zmod hp (he0 _) hB,
      ih _ (fun i j hij ↦ he (Fin.castSucc_le_castSucc_iff.2 hij)) fun i ↦ he0 _, hBp,
      Fin.prod_univ_castSucc]
    simp

namespace FinAbPGroupClass

/-- The injective homomorphisms from the representative of a class `(n, λ)` into a finite
abelian group `X` number `∏ₖ (|X[p ^ λₖ]| - p ^ k · |X[p ^ (λₖ - 1)]|)`, the parts
`λ₀ ≥ λ₁ ≥ ⋯` of `λ` listed in decreasing order. -/
theorem natCard_injective_toGroup [Finite X] (hp : p.Prime) (A : FinAbPGroupClass) :
    Nat.card {f : toGroup p A →+ X // Injective f} =
      ∏ k : Fin (A.2.parts.sort (· ≥ ·)).length,
        (Nat.card (AddSubgroup.torsionBy X (p ^ (A.2.parts.sort (· ≥ ·))[k] : ℕ)) -
          p ^ (k : ℕ) *
            Nat.card (AddSubgroup.torsionBy X (p ^ ((A.2.parts.sort (· ≥ ·))[k] - 1) : ℕ))) :=
  natCard_injective_pi_zmod hp _
    (List.sortedGE_iff_pairwise.2 (Multiset.pairwise_sort _ _)).antitone_get
    fun _ ↦ (A.2.parts_pos ((Multiset.mem_sort _).1 (List.getElem_mem _))).ne'

/-- **Automorphism count of a finite abelian `p`-group.** The representative
`A_λ = ZMod (p ^ λ₀) × ZMod (p ^ λ₁) × ⋯` of a class `(n, λ)`, with parts `λ₀ ≥ λ₁ ≥ ⋯`, has
`∏ₖ (p ^ (∑ⱼ min λₖ λⱼ) - p ^ (k + ∑ⱼ min (λₖ - 1) λⱼ))` additive automorphisms. -/
theorem natCard_addEquiv_toGroup (hp : p.Prime) (A : FinAbPGroupClass) :
    Nat.card (toGroup p A ≃+ toGroup p A) =
      ∏ k : Fin (A.2.parts.sort (· ≥ ·)).length,
        (p ^ (A.2.parts.map (min (A.2.parts.sort (· ≥ ·))[k])).sum -
          p ^ (k + (A.2.parts.map (min ((A.2.parts.sort (· ≥ ·))[k] - 1))).sum)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h : Nat.card {f : toGroup p A →+ toGroup p A // Injective f} =
      Nat.card (toGroup p A ≃+ toGroup p A) := by
    rw [← surjCard_self, surjCard_def]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finite.injective_iff_surjective)
  rw [← h, natCard_injective_toGroup hp]
  simp only [card_torsionBy_pow, pow_add]

/-- **Automorphism count of a finite abelian `p`-group in terms of the conjugate partition.** The
representative `A_λ` of a class `(n, λ)` has `p ^ (∑ᵢ (λ'ᵢ) ^ 2) · ∏ᵢ (p⁻¹; p⁻¹)_{mᵢ}`
automorphisms, where `λ'` is the conjugate partition, `mᵢ` is the multiplicity of the part `i` of
`λ` and `(q; q)_m = (1 - q) (1 - q ^ 2) ⋯ (1 - q ^ m)`. Equivalently
`|Aut A_λ| = p ^ (∑ᵢ (λ'ᵢ) ^ 2) ∏ᵢ ∏_{s=1}^{mᵢ} (1 - p ^ (-s))`. The identity holds in every field
in which `p` is nonzero. -/
theorem natCard_addEquiv_toGroup_eq_pow_mul_prod_qPochhammer (hp : p.Prime) {K : Type*} [Field K]
    (hpK : (p : K) ≠ 0) (A : FinAbPGroupClass) :
    (Nat.card (toGroup p A ≃+ toGroup p A) : K) =
      (p : K) ^ (A.2.conjugate.parts.map (· ^ 2)).sum *
        ∏ i ∈ A.2.parts.toFinset, qPochhammer (p : K)⁻¹ (p : K)⁻¹ (A.2.parts.count i) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpos := natCard_addEquiv_pos (p := p) A
  rw [natCard_addEquiv_toGroup hp A] at hpos ⊢
  have hcoe : ((A.2.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = A.2.parts := Multiset.sort_eq _ _
  have hsorted : (A.2.parts.sort (· ≥ ·)).SortedGE :=
    List.sortedGE_iff_pairwise.2 (Multiset.pairwise_sort _ _)
  -- Raising the truncation level from `a - 1` to `a` adds one for each part at least `a`.
  have hS (a : ℕ) (ha : a ≠ 0) : (A.2.parts.map (min a)).sum =
      (A.2.parts.map (min (a - 1))).sum + (A.2.parts.sort (· ≥ ·)).countP (a ≤ ·) := by
    rw [← Multiset.coe_countP, hcoe]
    induction A.2.parts using Multiset.induction_on with
    | empty => simp
    | cons y s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.countP_cons, ih]
      split_ifs with h <;> omega
  -- Each factor is `p ^ (∑ⱼ min λₖ λⱼ) (1 - p ^ (k - dₖ))`; the factors are positive, so `k < dₖ`.
  have key (k : Fin (A.2.parts.sort (· ≥ ·)).length) :
      ((p ^ (A.2.parts.map (min (A.2.parts.sort (· ≥ ·))[k])).sum -
          p ^ (k + (A.2.parts.map (min ((A.2.parts.sort (· ≥ ·))[k] - 1))).sum) : ℕ) : K) =
        (p : K) ^ (A.2.parts.map (min (A.2.parts.sort (· ≥ ·))[k])).sum *
          (1 - (p : K)⁻¹ ^
            ((A.2.parts.sort (· ≥ ·)).countP ((A.2.parts.sort (· ≥ ·))[k] ≤ ·) - k)) := by
    have hne : (A.2.parts.sort (· ≥ ·))[k] ≠ 0 :=
      (A.2.parts_pos ((Multiset.mem_sort _).1 (List.getElem_mem _))).ne'
    have hfac := Finset.prod_ne_zero_iff.1 hpos.ne' k (Finset.mem_univ k)
    rw [hS _ hne] at hfac ⊢
    generalize (A.2.parts.map (min ((A.2.parts.sort (· ≥ ·))[k] - 1))).sum = S at hfac ⊢
    generalize (A.2.parts.sort (· ≥ ·)).countP ((A.2.parts.sort (· ≥ ·))[k] ≤ ·) = d at hfac ⊢
    have hkd : (k : ℕ) < d := by
      by_contra! h
      exact hfac (Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right hp.pos (by omega)))
    obtain ⟨e, rfl⟩ : ∃ e, d = k + e := ⟨d - k, by omega⟩
    rw [Nat.cast_sub (Nat.pow_le_pow_right hp.pos (by omega)), Nat.add_sub_cancel_left]
    push_cast
    rw [mul_sub, mul_one, inv_pow, (by ring : S + (k + e) = k + S + e), pow_add (p : K) (k + S),
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hpK), mul_one]
  rw [Nat.cast_prod, Finset.prod_congr rfl fun k _ ↦ key k, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hsorted.prod_countP_sub_eq_prod_count (fun _ t ↦ 1 - (p : K)⁻¹ ^ t),
    ← A.2.sum_map_sum_map_min_eq_sum_sq_conjugate_parts]
  simp only [Fin.getElem_fin, ← qPochhammer_self]
  rw [Fin.sum_univ_fun_getElem (A.2.parts.sort (· ≥ ·)) fun i ↦ (A.2.parts.map (min i)).sum,
    ← Multiset.sum_coe, ← Multiset.map_coe, hcoe, ← List.toFinset_coe, hcoe]
  simp_rw [← Multiset.coe_count, hcoe]

end FinAbPGroupClass

end TauCeti
