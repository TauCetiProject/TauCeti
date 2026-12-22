/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
public import TauCeti.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic.IntervalCases
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.GroupTheory.Perm.Centralizer.Basic
import TauCeti.GroupTheory.Perm.PermCongr
import TauCeti.GroupTheory.SpecificGroups.Affine.Primitive

/-!
# Affine permutations: membership, centralizers and normalizers

The faithful action of `AffineGroup F` realizes it as a subgroup of `Equiv.Perm F`.
A permutation of the form `x ↦ b + a * x` lies in this subgroup, `a` being automatically a unit.
For a finite division ring the subgroup is all of `Equiv.Perm F` exactly when `F` has at most
three elements; in particular the affine group of `𝔽₃` is the full symmetric group.

Over a prime field this subgroup is self-normalizing: conjugating translation by one
gives another translation, which determines the conjugating permutation on the whole field.
Over any ring without zero divisors and with a nonidentity unit, the centralizer of the
affine subgroup is trivial.

These facts identify permutation conjugacy with affine conjugacy for surjections onto the
affine group, and ensure uniqueness of lifts of connected covers with affine monodromy.
Conjugation on surjections is free by `MonoidHom.conj_eq_self_iff_of_surjective`
applied to `center_eq_bot`.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §2.6, §8.2, footnote 5, and §8.2.1.
-/

public section

namespace TauCeti.AffineGroup

section Ring

variable {F : Type*} [Ring F]

/-- An affine permutation has the form `x ↦ b + a * x` for a unit `a`. -/
theorem mem_range_toPermHom_iff {s : Equiv.Perm F} :
    s ∈ (MulAction.toPermHom (AffineGroup F) F).range ↔
      ∃ b : F, ∃ a : Fˣ, ∀ x, s x = b + (a : F) * x := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.left.toAdd, g.right, fun x ↦ by simp [smul_def]⟩
  · rintro ⟨b, a, h⟩
    exact ⟨⟨Multiplicative.ofAdd b, a⟩, Equiv.ext fun x ↦ by simp [smul_def, h]⟩

/-- A permutation of the form `x ↦ b + a * x` is affine. No condition on `a` is needed:
bijectivity of such a map forces `a` to be a unit. -/
theorem mem_range_toPermHom_of_forall_apply_eq {s : Equiv.Perm F} {a b : F}
    (hs : ∀ x, s x = b + a * x) : s ∈ (MulAction.toPermHom (AffineGroup F) F).range := by
  -- Surjectivity of `s` gives a right inverse `c` of `a`, and injectivity makes it two-sided.
  obtain ⟨c, hc⟩ := s.surjective (b + 1)
  have hac : a * c = 1 := add_left_cancel ((hs c).symm.trans hc)
  have hca : c * a = 1 := s.injective <| by rw [hs, hs, ← mul_assoc, hac, one_mul, mul_one]
  exact mem_range_toPermHom_iff.mpr ⟨b, ⟨a, c, hac, hca⟩, hs⟩

end Ring

section DivisionRing

variable {F : Type*} [DivisionRing F] [Finite F]

/-- **When the affine group is the full symmetric group.** For a finite division ring `F` the
affine permutations, of which there are `|F| (|F| - 1)`, exhaust the `|F|!` permutations of `F`
exactly when `|F| ≤ 3`. -/
theorem range_toPermHom_eq_top_iff :
    (MulAction.toPermHom (AffineGroup F) F).range = ⊤ ↔ Nat.card F ≤ 3 := by
  have hcard := natCard_range_toPermHom (F := F)
  have h2 : 2 ≤ Nat.card F := Finite.one_lt_card
  constructor
  · intro htop
    rw [htop, Subgroup.card_top, Nat.card_perm] at hcard
    exact Nat.le_three_of_mul_sub_one_eq_factorial hcard.symm
  · intro h3
    apply Subgroup.eq_top_of_card_eq
    rw [hcard, Nat.card_perm]
    interval_cases Nat.card F <;> rfl

/-- The affine group of `𝔽₃` is the full symmetric group of `𝔽₃`. -/
theorem range_toPermHom_zmod_three_eq_top :
    (MulAction.toPermHom (AffineGroup (ZMod 3)) (ZMod 3)).range = ⊤ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (range_toPermHom_eq_top_iff (F := ZMod 3)).2 (by rw [Nat.card_zmod])

end DivisionRing

section NoZeroDivisors

variable {F : Type*} [Ring F] [NoZeroDivisors F] [Nontrivial Fˣ]

/-- Over a ring without zero divisors and with a nonidentity unit, only the identity
permutation commutes with every affine permutation. -/
@[simp]
theorem centralizer_range_toPermHom_eq_bot :
    Subgroup.centralizer (Set.range (MulAction.toPermHom (AffineGroup F) F)) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro s hs
  have hcomm := MulAction.mem_centralizer_range_toPermHom_iff.mp hs
  obtain ⟨a, ha⟩ := exists_ne (1 : Fˣ)
  have hfix : (a : F) * s 0 = s 0 := by
    simpa [smul_def] using (hcomm (SemidirectProduct.inr a) 0).symm
  have hzero : s 0 = 0 := by
    have hmul : ((a : F) - 1) * s 0 = 0 := by rw [sub_mul, one_mul, hfix, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr fun h ↦ ha (Units.ext h))
  exact Subgroup.eq_one_of_mem_centralizer_of_apply_eq
    ((MulAction.isPretransitive_range_toPermHom_iff _ _).mpr inferInstance) hs hzero

/-- The affine group of a ring without zero divisors and with a nonidentity unit is
centre-free. -/
@[simp]
theorem center_eq_bot : Subgroup.center (AffineGroup F) = ⊥ := by
  let ρ := MulAction.toPermHom (AffineGroup F) F
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  have hmem : ρ g ∈ Subgroup.centralizer (Set.range ρ) := by
    rintro _ ⟨h, rfl⟩
    simpa only [map_mul] using congrArg ρ (Subgroup.mem_center_iff.mp hg h)
  rw [centralizer_range_toPermHom_eq_bot, Subgroup.mem_bot] at hmem
  apply MulAction.toPerm_injective (β := F)
  simpa only [ρ, ← MulAction.toPermHom_apply, map_one] using hmem

end NoZeroDivisors

section Prime

variable {p : ℕ} [Fact p.Prime]

private theorem affine_of_conj_translation (s : Equiv.Perm (ZMod p))
    (g : AffineGroup (ZMod p))
    (hg : MulAction.toPerm g = s *
      MulAction.toPerm (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod p)) :
        AffineGroup (ZMod p)) * s⁻¹) :
    s ∈ (MulAction.toPermHom (AffineGroup (ZMod p)) (ZMod p)).range := by
  let ρ := MulAction.toPermHom (AffineGroup (ZMod p)) (ZMod p)
  let t : AffineGroup (ZMod p) := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  have hgρ : ρ g = s * ρ t * s⁻¹ := by
    simpa only [ρ, t, MulAction.toPermHom_apply] using hg
  have ht : t ^ p = 1 := by
    have h := pow_card_eq_one (x := Multiplicative.ofAdd (1 : ZMod p))
    have h' := congrArg (SemidirectProduct.inl :
      Multiplicative (ZMod p) →* AffineGroup (ZMod p)) h
    simpa [t] using h'
  have hgp : g ^ p = 1 := by
    apply MulAction.toPerm_injective (β := ZMod p)
    have h : ρ (g ^ p) = ρ 1 := calc
      ρ (g ^ p) = s * ρ (t ^ p) * s⁻¹ := by simp only [map_pow, hgρ, conj_pow]
      _ = ρ 1 := by simp [ht]
    simpa only [ρ, MulAction.toPermHom_apply] using h
  -- The linear part has `a ^ p = 1`, whereas Fermat gives `a ^ p = a`.
  have hr : g.right = 1 := by
    have hpow : g.right ^ p = 1 :=
      (map_pow (SemidirectProduct.rightHom (φ := affineAction (ZMod p))) g p).symm.trans
        (congrArg (fun k : AffineGroup (ZMod p) ↦ k.right) hgp)
    apply Units.ext
    have h := congrArg (fun a : (ZMod p)ˣ ↦ (a : ZMod p)) hpow
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, ZMod.pow_card] using h
  have hstep (x : ZMod p) : s (x + 1) = g.left.toAdd + s x := by
    have h := congrArg (fun u : Equiv.Perm (ZMod p) ↦ u (s x)) hg
    simpa [smul_def, hr, add_comm] using h.symm
  have hnat (n : ℕ) : s (n : ZMod p) = s 0 + (n : ZMod p) * g.left.toAdd := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_add, Nat.cast_one, hstep, ih]; ring
  have hformula (x : ZMod p) : s x = s 0 + g.left.toAdd * x := by
    simpa [mul_comm] using hnat x.val
  exact mem_range_toPermHom_of_forall_apply_eq hformula

/-- The affine permutation group of a prime field is self-normalizing, including at `p = 2`. -/
@[simp]
theorem normalizer_range_toPermHom_zmod_eq_self :
    Subgroup.normalizer (Set.range (MulAction.toPermHom (AffineGroup (ZMod p)) (ZMod p))) =
      (MulAction.toPermHom (AffineGroup (ZMod p)) (ZMod p)).range := by
  rw [← MonoidHom.coe_range]
  apply le_antisymm ?_ Subgroup.le_normalizer
  intro s hs
  let t : AffineGroup (ZMod p) := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  obtain ⟨g, hg⟩ := (Subgroup.mem_normalizer_iff.mp hs (MulAction.toPerm t)).mp ⟨t, rfl⟩
  exact affine_of_conj_translation s g hg

/-- A surjection onto the prime-field affine group is conjugate to another homomorphism
as a permutation representation exactly when they are conjugate by an affine transformation.
Surjectivity of the second homomorphism need not be assumed. -/
theorem _root_.MonoidHom.exists_perm_conj_affine_iff {Γ : Type*} [Group Γ]
    (φ ψ : Γ →* AffineGroup (ZMod p))
    (hφ : Function.Surjective φ) :
    (∃ s : Equiv.Perm (ZMod p), ∀ γ,
      s * MulAction.toPerm (φ γ) * s⁻¹ = MulAction.toPerm (ψ γ)) ↔
    ∃ a : AffineGroup (ZMod p), ∀ γ, a * φ γ * a⁻¹ = ψ γ := by
  let ρ := MulAction.toPermHom (AffineGroup (ZMod p)) (ZMod p)
  simp only [← MulAction.toPermHom_apply (AffineGroup (ZMod p)) (ZMod p)]
  constructor
  · rintro ⟨s, h⟩
    obtain ⟨γ, hγ⟩ := hφ (SemidirectProduct.inl (Multiplicative.ofAdd 1))
    have hs : s ∈ ρ.range :=
      affine_of_conj_translation s (ψ γ)
        (by simpa only [hγ, MulAction.toPermHom_apply] using (h γ).symm)
    obtain ⟨a, ha⟩ := hs
    refine ⟨a, fun γ ↦ ?_⟩
    apply MulAction.toPerm_injective (β := ZMod p)
    have hρ : ρ (a * φ γ * a⁻¹) = ρ (ψ γ) := by
      simpa only [map_mul, map_inv, ha] using h γ
    simpa only [ρ, MulAction.toPermHom_apply] using hρ
  · rintro ⟨a, ha⟩
    refine ⟨ρ a, fun γ ↦ ?_⟩
    simpa only [map_mul, map_inv] using congrArg ρ (ha γ)

end Prime

end TauCeti.AffineGroup
