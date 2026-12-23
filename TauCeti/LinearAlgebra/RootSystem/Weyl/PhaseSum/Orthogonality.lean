/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.PhaseSum
import TauCeti.Algebra.Group.AddChar.Quotient

/-!
# Orthogonality of the Weyl alternating phase sums

Let `B(x, y) = ∑_{w ∈ W} ε(w) e((x, w y))` be the Weyl alternating phase sums
(`RootPairing.weylPhaseSum`) of a finite reduced crystallographic root pairing, for an invariant
form `(-, -)` and an additive character `e` with values in a domain `A`. Let `Λ` be a
`W`-stable group of weights. Its **phase radical** is the subgroup

`T = {t ∈ Λ | e((t, y)) = 1 for all y ∈ Λ}`

(`RootPairing.InvariantForm.phaseRadical`). For `x, y ∈ Λ` the number `e((x, y))` depends only on
the classes modulo `T`, and `W` acts on `Λ/T`. This file proves the orthogonality relation of
the matrix `B` on representatives of the free `W`-orbits of `Λ/T`.

Suppose `Λ/T` is finite, and let `σ s`, for `s` in a finite type `S`, be elements of `Λ` such that
the classes of the `w σ(s)` are pairwise distinct and every `y ∈ Λ` in none of these classes has
`B(x, y) = 0` for all `x ∈ Λ`. Then

`∑_{s ∈ S} B_e(σ(a), σ(s)) B_{e⁻¹}(σ(s), σ(c)) = |Λ/T| δ_{a c}`

(`RootPairing.Base.sum_weylPhaseSum_mul_weylPhaseSum_inv`), and `|Λ/T|` is not zero in `A`
(`RootPairing.InvariantForm.natCast_relIndex_phaseRadical_ne_zero`), so the matrix
`(B_e(σ(a), σ(c)))` is nonsingular (`RootPairing.Base.det_weylPhaseSum_ne_zero`).

The vanishing hypothesis holds for `y` as soon as `y - v y ∈ T` for some `v ∈ W` of sign `-1`, for
instance a reflection (`RootPairing.Base.weylPhaseSum_eq_zero_of_sub_smul_mem_phaseRadical`). In
particular it holds when `c β ∈ T` and `⟨y, β^∨⟩ ∈ c ℤ` for some root `β`
(`RootPairing.Base.weylPhaseSum_eq_zero_of_smul_root_mem_phaseRadical`).

For the quantum group at a root of unity, `Λ` is the weight lattice and the `σ(s)` are the weights
`λ + ρ`, for `λ` dominant integral, in the fundamental alcove of the level-`ℓ` affine Weyl group.
When the translations of that group are all of `T`, the relation is the finite form of
`S S' = Dim · 1`, where `S'` is the `S`-matrix for the inverse phases, up to the normalization of
the unnormalized `S`-matrix by `B(ρ, ρ)`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications
  15 (2006), 1245–1277, arXiv:math/0308281v2, §6.
* V. G. Kac, *Infinite dimensional Lie algebras*, 3rd ed., Cambridge University Press (1990),
  §13.8.
-/

public section

namespace RootPairing

open TauCeti

variable {ι R M N A : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [CommRing A]

namespace InvariantForm

variable (B : P.InvariantForm) (e : AddChar R A) (Λ : AddSubgroup M)

/-- The **phase radical** of a group `Λ` of weights: the `t ∈ Λ` with `e((t, y)) = 1` for every
`y ∈ Λ`. -/
def phaseRadical : AddSubgroup M where
  carrier := {t | t ∈ Λ ∧ ∀ y ∈ Λ, e (B.form t y) = 1}
  zero_mem' := ⟨zero_mem Λ, by simp⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun y hy ↦ by
    rw [map_add, LinearMap.add_apply, AddChar.map_add_eq_mul, ha.2 y hy, hb.2 y hy, one_mul]⟩
  neg_mem' {a} ha := ⟨neg_mem ha.1, fun y hy ↦ by
    rw [map_neg, LinearMap.neg_apply, ← map_neg, ha.2 _ (neg_mem hy)]⟩

variable {B e Λ}

@[simp]
theorem mem_phaseRadical {t : M} :
    t ∈ B.phaseRadical e Λ ↔ t ∈ Λ ∧ ∀ y ∈ Λ, e (B.form t y) = 1 :=
  Iff.rfl

variable (B e Λ) in
theorem phaseRadical_le : B.phaseRadical e Λ ≤ Λ := fun _ h ↦ h.1

/-- The inverse phase has the same radical. -/
@[simp]
theorem phaseRadical_inv : B.phaseRadical e⁻¹ Λ = B.phaseRadical e Λ := by
  ext t
  simp only [mem_phaseRadical, AddChar.inv_apply]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩ <;>
    simpa using h (-y) (neg_mem hy)

/-- The phase radical of a `W`-stable group of weights is `W`-stable. -/
theorem smul_mem_phaseRadical (hΛ : ∀ (w : P.weylGroup), ∀ x ∈ Λ, w • x ∈ Λ) (w : P.weylGroup)
    {t : M} (ht : t ∈ B.phaseRadical e Λ) : w • t ∈ B.phaseRadical e Λ :=
  ⟨hΛ w t ht.1, fun y hy ↦ by
    rw [B.apply_weylGroup_smul_left]
    exact ht.2 _ (hΛ _ y hy)⟩

/-- The phase `e((x, y))` does not change when `y ∈ Λ` is moved by the phase radical. -/
theorem apply_form_eq_of_sub_mem_phaseRadical {x y z : M} (hx : x ∈ Λ)
    (h : y - z ∈ B.phaseRadical e Λ) : e (B.form x y) = e (B.form x z) := by
  have hs : B.form x (y - z) = B.form (y - z) x := by simpa using B.symm.eq x (y - z)
  rw [← sub_add_cancel y z, map_add, AddChar.map_add_eq_mul, hs, h.2 x hx, one_mul]

/-- **The index of the phase radical is not zero in the coefficient ring**: if the phase radical `T`
has finite index in `Λ`, then `|Λ/T|` is not zero in the domain `A`. -/
theorem natCast_relIndex_phaseRadical_ne_zero [IsDomain A]
    (hfin : (B.phaseRadical e Λ).relIndex Λ ≠ 0) :
    ((B.phaseRadical e Λ).relIndex Λ : A) ≠ 0 := by
  -- If `A` had characteristic `p` dividing `|Λ/T|`, all phases of an element of order `p` of `Λ/T`
  -- would be `p`-th roots of unity in characteristic `p`, hence equal to `1`.
  intro h0
  set T := (B.phaseRadical e Λ).addSubgroupOf Λ
  have : Finite (Λ ⧸ T) := @AddSubgroup.finite_quotient_of_finiteIndex _ _ T ⟨hfin⟩
  have hdvd := (ringChar.spec A _).mp h0
  have hp : (ringChar A).Prime := (CharP.char_is_prime_or_zero A (ringChar A)).resolve_right
    fun h ↦ hfin (Nat.eq_zero_of_zero_dvd (h ▸ hdvd))
  have : Fact (ringChar A).Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := exists_prime_addOrderOf_dvd_card' (G := Λ ⧸ T) (ringChar A) hdvd
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hu : ringChar A • (u : M) ∈ B.phaseRadical e Λ := by
    have h := addOrderOf_nsmul_eq_zero (QuotientAddGroup.mk u : Λ ⧸ T)
    rw [hc, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h
    exact AddSubgroup.mem_addSubgroupOf.mp h
  have hu' : (u : M) ∈ B.phaseRadical e Λ := ⟨u.property, fun y hy ↦ by
    have h := hu.2 y hy
    rw [map_nsmul, LinearMap.smul_apply, AddChar.map_nsmul_eq_pow] at h
    exact (frobenius_inj A (ringChar A)) (by rw [frobenius_def, frobenius_def, h, one_pow])⟩
  have h1 : (QuotientAddGroup.mk u : Λ ⧸ T) = 0 :=
    (QuotientAddGroup.eq_zero_iff u).mpr (AddSubgroup.mem_addSubgroupOf.mpr hu')
  rw [h1, addOrderOf_zero] at hc
  exact hp.one_lt.ne hc

end InvariantForm

namespace Base

variable [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] [Finite ι] (b : P.Base)
  [Fintype P.weylGroup] {B : P.InvariantForm} {e : AddChar R A} {Λ : AddSubgroup M}

/-- **The Weyl phase sum vanishes at the weights fixed by an odd element modulo the phase radical**:
if `y - v y` lies in the phase radical for some `v ∈ W` of sign `-1`, then `B(x, y) = 0` for every
`x ∈ Λ`. For a reflection `v` the sign is `TauCeti.weylSign_ofIdx`. -/
theorem weylPhaseSum_eq_zero_of_sub_smul_mem_phaseRadical
    (hΛ : ∀ (w : P.weylGroup), ∀ x ∈ Λ, w • x ∈ Λ) {v : P.weylGroup}
    (hv : weylSign P b v = -1) {x y : M} (hx : x ∈ Λ) (hy : y - v • y ∈ B.phaseRadical e Λ) :
    weylPhaseSum P b B e x y = 0 := by
  rw [weylPhaseSum_comm]
  refine weylPhaseSum_eq_zero_of_forall_apply_eq P b B e (v := v⁻¹)
    (by rw [map_inv, hv, inv_neg_one]) fun w ↦ ?_
  have hsymm (u v : M) : B.form u v = B.form v u := by simpa using B.symm.eq u v
  rw [mul_smul, hsymm y, B.apply_weylGroup_smul_left, inv_inv, hsymm y]
  exact (InvariantForm.apply_form_eq_of_sub_mem_phaseRadical (hΛ w x hx) hy).symm

/-- **The Weyl phase sum vanishes at the weights on a wall**, up to the phase radical: if a multiple
`c β_j` of a root lies in the phase radical and `⟨y, β_j^∨⟩` is an integral multiple of `c`, then
`B(x, y) = 0` for every `x ∈ Λ`. -/
theorem weylPhaseSum_eq_zero_of_smul_root_mem_phaseRadical
    (hΛ : ∀ (w : P.weylGroup), ∀ x ∈ Λ, w • x ∈ Λ) {j : ι} {c : R} {n : ℤ} {x y : M} (hx : x ∈ Λ)
    (hc : c • P.root j ∈ B.phaseRadical e Λ) (hy : P.coroot' j y = n * c) :
    weylPhaseSum P b B e x y = 0 := by
  refine b.weylPhaseSum_eq_zero_of_sub_smul_mem_phaseRadical hΛ (weylSign_ofIdx P b j) hx ?_
  have hs : weylGroup.ofIdx P j • y = P.reflection j y := by simp
  rw [hs, reflection_apply, hy, sub_sub_cancel, mul_smul, Int.cast_smul_eq_zsmul]
  exact zsmul_mem hc n

variable [IsDomain A] {S : Type*} [Fintype S] {σ : S → M}

open scoped Classical in
/-- The sum over `Λ/T` of `B(x, y) e(-(y, z))`, computed term by term: only the `w` with
`w⁻¹ x - z` in the phase radical `T` contribute, each with `ε(w) |Λ/T|`. -/
private theorem sum_quotient (hΛ : ∀ (w : P.weylGroup), ∀ x ∈ Λ, w • x ∈ Λ)
    [Fintype (Λ ⧸ (B.phaseRadical e Λ).addSubgroupOf Λ)] {x z : M} (hx : x ∈ Λ) (hz : z ∈ Λ) :
    ∑ c : Λ ⧸ (B.phaseRadical e Λ).addSubgroupOf Λ,
        weylPhaseSum P b B e x (c.out : Λ) * e⁻¹ (B.form z (c.out : Λ)) =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) •
        if w⁻¹ • x - z ∈ B.phaseRadical e Λ then ((B.phaseRadical e Λ).relIndex Λ : A) else 0 := by
  simp only [weylPhaseSum_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  -- the summand at `w` is `ε(w)` times the character `ψ = e((w⁻¹ x - z, -))` of `Λ`
  have hu : w⁻¹ • x - z ∈ Λ := sub_mem (hΛ _ x hx) hz
  let ψ : AddChar Λ A :=
    e.compAddMonoidHom ((B.form (w⁻¹ • x - z)).toAddMonoidHom.comp Λ.subtype)
  have hψ (y : Λ) : ψ y = e (B.form (w⁻¹ • x - z) y) := AddChar.compAddMonoidHom_apply ..
  have hT : ∀ t ∈ (B.phaseRadical e Λ).addSubgroupOf Λ, ψ t = 1 := fun t ht ↦ by
    have h := InvariantForm.apply_form_eq_of_sub_mem_phaseRadical (z := 0) hu
      (by simpa only [sub_zero] using AddSubgroup.mem_addSubgroupOf.mp ht)
    rw [hψ, h, map_zero, AddChar.map_zero_eq_one]
  have hψ0 : ψ = 0 ↔ w⁻¹ • x - z ∈ B.phaseRadical e Λ :=
    ⟨fun h ↦ ⟨hu, fun y hy ↦ by rw [← hψ ⟨y, hy⟩, h, AddChar.zero_apply]⟩,
      fun h ↦ AddChar.eq_zero_iff.mpr fun y ↦ (hψ y).trans (h.2 y y.property)⟩
  have hterm (c : Λ ⧸ (B.phaseRadical e Λ).addSubgroupOf Λ) :
      (weylSign P b w : ℤ) • e (B.form x (w • ((c.out : Λ) : M))) * e⁻¹ (B.form z (c.out : Λ)) =
        (weylSign P b w : ℤ) • ψ c.out := by
    rw [hψ, smul_mul_assoc, AddChar.inv_apply, ← AddChar.map_add_eq_mul, map_sub,
      LinearMap.sub_apply, sub_eq_add_neg, B.apply_weylGroup_smul_left, inv_inv]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.smul_sum,
    AddChar.sum_quotient_out_eq_ite ψ _ hT]
  simp only [hψ0, AddSubgroup.relIndex, AddSubgroup.index, Nat.card_eq_fintype_card]

/-- **Orthogonality of the Weyl phase sums.** Let `Λ` be a `W`-stable group of weights whose phase
radical `T` has finite index, and let `σ s ∈ Λ`, `s ∈ S`, represent the free `W`-orbits of `Λ/T`:
the classes of the `w σ(s)` are pairwise distinct, and `B(x, y) = 0` for every `x ∈ Λ` when
`y ∈ Λ` lies in none of them. Then
`∑_s B_e(σ(a), σ(s)) B_{e⁻¹}(σ(s), σ(c))` is `|Λ/T|` if `a = c` and `0` otherwise. -/
theorem sum_weylPhaseSum_mul_weylPhaseSum_inv [DecidableEq S]
    (hΛ : ∀ (w : P.weylGroup), ∀ x ∈ Λ, w • x ∈ Λ)
    (hfin : (B.phaseRadical e Λ).relIndex Λ ≠ 0) (hσ : ∀ s, σ s ∈ Λ)
    (hinj : ∀ (w w' : P.weylGroup) (s s' : S),
      w • σ s - w' • σ s' ∈ B.phaseRadical e Λ → w = w' ∧ s = s')
    (hsing : ∀ y ∈ Λ, (∃ (w : P.weylGroup) (s : S), y - w • σ s ∈ B.phaseRadical e Λ) ∨
      ∀ x ∈ Λ, weylPhaseSum P b B e x y = 0) (a c : S) :
    ∑ s, weylPhaseSum P b B e (σ a) (σ s) * weylPhaseSum P b B e⁻¹ (σ s) (σ c) =
      if a = c then ((B.phaseRadical e Λ).relIndex Λ : A) else 0 := by
  classical
  set T := (B.phaseRadical e Λ).addSubgroupOf Λ
  have : Finite (Λ ⧸ T) := @AddSubgroup.finite_quotient_of_finiteIndex _ _ T ⟨hfin⟩
  have := Fintype.ofFinite (Λ ⧸ T)
  -- the summand of the sum over `Λ/T`, which does not depend on the representative
  let G (y : M) : A := weylPhaseSum P b B e (σ a) y * e⁻¹ (B.form (σ c) y)
  have hG {y z : M} (h : y - z ∈ B.phaseRadical e Λ) : G y = G z := by
    have h1 (w : P.weylGroup) : e (B.form (σ a) (w • y)) = e (B.form (σ a) (w • z)) :=
      InvariantForm.apply_form_eq_of_sub_mem_phaseRadical (hσ a) <| by
        rw [← smul_sub]
        exact InvariantForm.smul_mem_phaseRadical hΛ w h
    have h2 : e⁻¹ (B.form (σ c) y) = e⁻¹ (B.form (σ c) z) :=
      InvariantForm.apply_form_eq_of_sub_mem_phaseRadical (hσ c)
        (by rwa [InvariantForm.phaseRadical_inv])
    simp only [G, weylPhaseSum_def, h1, h2]
  have hout (y : Λ) : ((QuotientAddGroup.mk y : Λ ⧸ T).out : M) - y ∈ B.phaseRadical e Λ := by
    have h := QuotientAddGroup.eq_iff_sub_mem.mp
      (QuotientAddGroup.out_eq' (QuotientAddGroup.mk y : Λ ⧸ T))
    simpa only [AddSubgroup.coe_sub] using AddSubgroup.mem_addSubgroupOf.mp h
  let φ (p : P.weylGroup × S) : Λ ⧸ T := QuotientAddGroup.mk ⟨p.1 • σ p.2, hΛ _ _ (hσ _)⟩
  have hφ : Function.Injective φ := fun p p' h ↦ by
    have h1 := AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.eq_iff_sub_mem.mp h)
    have h2 := hinj p.1 p'.1 p.2 p'.2 (by simpa only [AddSubgroup.coe_sub] using h1)
    exact Prod.ext h2.1 h2.2
  have hsum : ∑ p : P.weylGroup × S, G (p.1 • σ p.2) = ∑ d : Λ ⧸ T, G (d.out : Λ) := by
    refine Fintype.sum_of_injective φ hφ _ _ (fun d hd ↦ ?_) fun p ↦
      (hG (hout ⟨p.1 • σ p.2, hΛ _ _ (hσ _)⟩)).symm
    rcases hsing _ d.out.property with ⟨w, s, h⟩ | h
    · refine absurd ⟨(w, s), ?_⟩ hd
      rw [← QuotientAddGroup.out_eq' d]
      refine (QuotientAddGroup.eq_iff_sub_mem.mpr (AddSubgroup.mem_addSubgroupOf.mpr ?_)).symm
      simpa only [AddSubgroup.coe_sub] using h
    · simp only [G, h _ (hσ a), zero_mul]
  have hleft (s : S) : ∑ w : P.weylGroup, G (w • σ s) =
      weylPhaseSum P b B e (σ a) (σ s) * weylPhaseSum P b B e⁻¹ (σ s) (σ c) := by
    rw [weylPhaseSum_comm P b B e⁻¹, weylPhaseSum_def P b B e⁻¹, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [G, weylPhaseSum_smul_right, smul_mul_assoc, mul_smul_comm]
  rw [← Finset.sum_congr rfl fun s _ ↦ hleft s, Finset.sum_comm, ← Fintype.sum_prod_type', hsum,
    b.sum_quotient hΛ (hσ a) (hσ c), Finset.sum_eq_single 1]
  · have h : a = c ↔ (1 : P.weylGroup)⁻¹ • σ a - σ c ∈ B.phaseRadical e Λ :=
      ⟨by rintro rfl; simp, fun h ↦ (hinj 1 1 a c (by simpa using h)).2⟩
    simp only [map_one, Units.val_one, one_smul]
    exact if_congr h.symm rfl rfl
  · intro w _ hw
    rw [ite_eq_right fun h ↦ hw (inv_eq_one.mp (hinj w⁻¹ 1 a c (by simpa using h)).1), smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **The matrix of Weyl phase sums is nonsingular** on representatives of the free `W`-orbits
of `Λ` modulo its phase radical, under the hypotheses of
`RootPairing.Base.sum_weylPhaseSum_mul_weylPhaseSum_inv`. -/
theorem det_weylPhaseSum_ne_zero [DecidableEq S] (hΛ : ∀ (w : P.weylGroup), ∀ x ∈ Λ, w • x ∈ Λ)
    (hfin : (B.phaseRadical e Λ).relIndex Λ ≠ 0) (hσ : ∀ s, σ s ∈ Λ)
    (hinj : ∀ (w w' : P.weylGroup) (s s' : S),
      w • σ s - w' • σ s' ∈ B.phaseRadical e Λ → w = w' ∧ s = s')
    (hsing : ∀ y ∈ Λ, (∃ (w : P.weylGroup) (s : S), y - w • σ s ∈ B.phaseRadical e Λ) ∨
      ∀ x ∈ Λ, weylPhaseSum P b B e x y = 0) :
    (Matrix.of fun a c ↦ weylPhaseSum P b B e (σ a) (σ c)).det ≠ 0 := by
  intro h0
  have h : (Matrix.of fun a c ↦ weylPhaseSum P b B e (σ a) (σ c)) *
      (Matrix.of fun a c ↦ weylPhaseSum P b B e⁻¹ (σ a) (σ c)) =
        Matrix.diagonal fun _ ↦ ((B.phaseRadical e Λ).relIndex Λ : A) := by
    ext a c
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
      b.sum_weylPhaseSum_mul_weylPhaseSum_inv hΛ hfin hσ hinj hsing]
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_diagonal, Finset.prod_const] at h1
  exact pow_ne_zero _ (InvariantForm.natCast_relIndex_phaseRadical_ne_zero hfin) h1.symm

end Base

end RootPairing
