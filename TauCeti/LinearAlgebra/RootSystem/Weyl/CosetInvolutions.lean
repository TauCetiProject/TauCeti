/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport

/-!
# Involutions in a Weyl-group coset

A root-datum automorphism determines a coset of the Weyl group in the full automorphism group.
The elements of square one in this coset form a finite family when the Weyl group is finite.
For a real descent automorphism, this is the family used to index the shifted spectral strips
of archimedean multipliers. The identity is included when it belongs to the coset.

The family depends only on the Weyl coset and is stable under Weyl conjugation. Multiplying one
of its members by a commuting root reflection gives another member of the same family. This
last operation gives the companion involution used in strip estimates for divided differences.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, and X. Zhu, *Isolation of cuspidal spectrum, with
  application to the Gan–Gross–Prasad conjecture*, [arXiv:1912.07169v3](https://arxiv.org/abs/1912.07169v3),
  §§2.2–2.4.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- The automorphisms of square one in the right Weyl coset of `σ`. -/
def weylCosetInvolutions (σ : P.Aut) : Set P.Aut :=
  {θ | θ * σ⁻¹ ∈ P.weylGroup ∧ θ ^ 2 = 1}

/-- Membership means that the quotient by the representative is Weyl and the square is one. -/
theorem mem_weylCosetInvolutions_iff {σ θ : P.Aut} :
    θ ∈ P.weylCosetInvolutions σ ↔ θ * σ⁻¹ ∈ P.weylGroup ∧ θ ^ 2 = 1 :=
  (Iff.rfl)

/-- The members of the family are precisely the involutive left Weyl multiples of `σ`. -/
theorem mem_weylCosetInvolutions_iff_exists {σ θ : P.Aut} :
    θ ∈ P.weylCosetInvolutions σ ↔ (∃ w : P.weylGroup, (w : P.Aut) * σ = θ) ∧ θ ^ 2 = 1 := by
  rw [P.mem_weylCosetInvolutions_iff]
  refine and_congr_left' ⟨fun h ↦ ⟨⟨θ * σ⁻¹, h⟩, inv_mul_cancel_right θ σ⟩, ?_⟩
  rintro ⟨w, rfl⟩
  rw [mul_inv_cancel_right]
  exact w.property

/-- The family is finite because it lies in one translate of the Weyl group. -/
theorem finite_weylCosetInvolutions [Finite P.weylGroup] (σ : P.Aut) :
    (P.weylCosetInvolutions σ).Finite :=
  (Set.finite_range fun w : P.weylGroup ↦ (w : P.Aut) * σ).subset fun _ h ↦
    (P.mem_weylCosetInvolutions_iff_exists.mp h).1

/-- The representative itself belongs exactly when it has square one. -/
@[simp]
theorem self_mem_weylCosetInvolutions_iff (σ : P.Aut) :
    σ ∈ P.weylCosetInvolutions σ ↔ σ ^ 2 = 1 := by
  simp [P.mem_weylCosetInvolutions_iff]

/-- In the split coset the identity occurs, and membership is the square-one condition in the
Weyl group. -/
@[simp]
theorem mem_weylCosetInvolutions_one_iff {θ : P.Aut} :
    θ ∈ P.weylCosetInvolutions 1 ↔ θ ∈ P.weylGroup ∧ θ ^ 2 = 1 := by
  simp [P.mem_weylCosetInvolutions_iff]

/-- For a rootless pairing the only possible member is the representative itself. -/
theorem mem_weylCosetInvolutions_iff_of_isEmpty [IsEmpty ι] {σ θ : P.Aut} :
    θ ∈ P.weylCosetInvolutions σ ↔ θ = σ ∧ θ ^ 2 = 1 := by
  rw [P.mem_weylCosetInvolutions_iff, weylGroup, Set.range_eq_empty, Subgroup.closure_empty]
  rw [Subgroup.mem_bot, mul_inv_eq_one]

/-- Membership can be read in the quotient of the root-datum automorphism group by the Weyl
group. -/
theorem mem_weylCosetInvolutions_iff_quotient {σ θ : P.Aut} :
    θ ∈ P.weylCosetInvolutions σ ↔
      (θ : P.Aut ⧸ P.weylGroup) = σ ∧ θ ^ 2 = 1 := by
  rw [P.mem_weylCosetInvolutions_iff, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]

/-- Changing the representative by a left Weyl multiple leaves the family unchanged. -/
@[simp]
theorem weylCosetInvolutions_comp (w : P.weylGroup) (σ : P.Aut) :
    P.weylCosetInvolutions (Equiv.comp (w : P.Aut) σ) = P.weylCosetInvolutions σ := by
  have hw : ((w : P.Aut) : P.Aut ⧸ P.weylGroup) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr w.property
  ext θ
  rw [← Equiv.mul_eq_comp, P.mem_weylCosetInvolutions_iff_quotient,
    P.mem_weylCosetInvolutions_iff_quotient,
    QuotientGroup.mk_mul, hw, one_mul]

/-- Conjugating by a Weyl element preserves membership in the same family. -/
@[simp]
theorem conj_mem_weylCosetInvolutions_iff (w : P.weylGroup) {σ θ : P.Aut} :
    Equiv.comp (w : P.Aut) (Equiv.comp θ (w : P.Aut)⁻¹) ∈ P.weylCosetInvolutions σ ↔
      θ ∈ P.weylCosetInvolutions σ := by
  have hw : ((w : P.Aut) : P.Aut ⧸ P.weylGroup) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr w.property
  rw [← Equiv.mul_eq_comp, ← Equiv.mul_eq_comp, ← mul_assoc]
  simp only [P.mem_weylCosetInvolutions_iff_quotient, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    hw, one_mul, inv_one, mul_one]
  refine and_congr_right' ?_
  rw [← MulAut.conj_apply, ← map_pow]
  calc
    MulAut.conj (w : P.Aut) (θ ^ 2) = 1 ↔
        MulAut.conj (w : P.Aut) (θ ^ 2) = MulAut.conj (w : P.Aut) 1 := by rw [map_one]
    _ ↔ θ ^ 2 = 1 := (MulAut.conj (w : P.Aut)).injective.eq_iff

/-- Multiplication by a root reflection gives a companion member precisely when that reflection
commutes with the original involution. -/
theorem reflection_mul_mem_weylCosetInvolutions_iff {σ θ : P.Aut}
    (hθ : θ ∈ P.weylCosetInvolutions σ) (i : ι) :
    Equiv.reflection P i * θ ∈ P.weylCosetInvolutions σ ↔ Commute (Equiv.reflection P i) θ := by
  obtain ⟨hw, hsq⟩ := P.mem_weylCosetInvolutions_iff.mp hθ
  have hθinv : θ⁻¹ = θ := mul_eq_one_iff_inv_eq.mp (by simpa only [pow_two] using hsq)
  rw [P.mem_weylCosetInvolutions_iff, mul_assoc,
    and_iff_right (P.weylGroup.mul_mem (P.reflection_mem_weylGroup i) hw)]
  rw [pow_two, mul_eq_one_iff_inv_eq, mul_inv_rev, hθinv, Equiv.reflection_inv]
  exact eq_comm

variable {P} {ι' M' N' : Type*} [AddCommGroup M'] [Module R M']
  [AddCommGroup N'] [Module R N'] {Q : RootPairing ι' R M' N'}

/-- An equivalence of root pairings transports the involution family to the Weyl coset of the
transported representative. -/
@[simp]
theorem Equiv.autCongr_mem_weylCosetInvolutions_iff (e : P.Equiv Q) {σ θ : P.Aut} :
    e.autCongr θ ∈ Q.weylCosetInvolutions (e.autCongr σ) ↔ θ ∈ P.weylCosetInvolutions σ := by
  rw [Q.mem_weylCosetInvolutions_iff, P.mem_weylCosetInvolutions_iff, ← map_inv, ← map_mul,
    ← e.map_weylGroup, ← map_pow, ← map_one e.autCongr]
  exact and_congr (Subgroup.mem_map_iff_mem e.autCongr.injective) e.autCongr.injective.eq_iff

end RootPairing
