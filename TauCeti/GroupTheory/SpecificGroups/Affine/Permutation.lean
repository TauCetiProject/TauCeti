/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
import TauCeti.GroupTheory.Perm.Centralizer.Basic
import TauCeti.GroupTheory.Perm.PermCongr

/-!
# Centralizers and normalizers of affine permutations

The faithful action of `AffineGroup F` realizes it as a subgroup of `Equiv.Perm F`.
Over a prime field this subgroup is self-normalizing: conjugating translation by one
gives another translation, which determines the conjugating permutation on the whole field.
Over any ring without zero divisors and with a nonidentity unit, the centralizer of the
affine subgroup is trivial.

These facts identify permutation conjugacy with affine conjugacy for surjections onto the
affine group, and ensure uniqueness of lifts of connected covers with affine monodromy.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §8.2, footnote 5, and §8.2.1.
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

end Ring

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
  have htrans : MulAction.IsPretransitive (AffineGroup F) F := ⟨fun x y ↦ by
    refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd (y - x)), ?_⟩
    simp only [smul_def, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      toAdd_ofAdd, Units.val_one, one_mul, sub_add_cancel]⟩
  exact Subgroup.eq_one_of_mem_centralizer_of_apply_eq
    ((MulAction.isPretransitive_range_toPermHom_iff _ _).mpr htrans) hs hzero

/-- The affine group of a ring without zero divisors and with a nonidentity unit is
centre-free. -/
@[simp]
theorem center_eq_bot : Subgroup.center (AffineGroup F) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  have hmem : MulAction.toPerm g ∈
      Subgroup.centralizer (Set.range (MulAction.toPermHom (AffineGroup F) F)) := by
    rintro _ ⟨h, rfl⟩
    simpa only [map_mul, MulAction.toPermHom_apply] using
      congrArg (MulAction.toPermHom (AffineGroup F) F) (Subgroup.mem_center_iff.mp hg h)
  rw [centralizer_range_toPermHom_eq_bot, Subgroup.mem_bot] at hmem
  apply MulAction.toPerm_injective (β := F)
  simpa only [← MulAction.toPermHom_apply, map_one] using hmem

/-- Conjugation by an affine element fixes a surjection only for the identity element.
Thus conjugation on surjections onto the affine group is free. -/
theorem conj_eq_self_iff_of_surjective {Γ : Type*} [Group Γ]
    (a : AffineGroup F) (φ : Γ →* AffineGroup F) (hφ : Function.Surjective φ) :
    (∀ γ, a * φ γ * a⁻¹ = φ γ) ↔ a = 1 := by
  constructor
  · intro h
    have ha : a ∈ Subgroup.center (AffineGroup F) := by
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨γ, rfl⟩ := hφ g
      exact (mul_inv_eq_iff_eq_mul.mp (h γ)).symm
    simpa only [center_eq_bot, Subgroup.mem_bot] using ha
  · rintro rfl
    simp

end NoZeroDivisors

section Prime

variable {p : ℕ} [Fact p.Prime]

private theorem affine_of_conj_translation (s : Equiv.Perm (ZMod p))
    (g : AffineGroup (ZMod p))
    (hg : MulAction.toPerm g = s *
      MulAction.toPerm (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod p)) :
        AffineGroup (ZMod p)) * s⁻¹) :
    s ∈ (MulAction.toPermHom (AffineGroup (ZMod p)) (ZMod p)).range := by
  let t : AffineGroup (ZMod p) := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  have ht : t ^ p = 1 := by
    have h := pow_card_eq_one (x := Multiplicative.ofAdd (1 : ZMod p))
    have h' := congrArg (SemidirectProduct.inl :
      Multiplicative (ZMod p) →* AffineGroup (ZMod p)) h
    simpa [t] using h'
  have hgp : g ^ p = 1 := by
    apply MulAction.toPerm_injective (β := ZMod p)
    rw [← MulAction.toPermHom_apply, ← MulAction.toPermHom_apply]
    rw [map_pow, MulAction.toPermHom_apply, hg, conj_pow]
    have ht' := congrArg (MulAction.toPermHom (AffineGroup (ZMod p)) (ZMod p)) ht
    simp only [map_pow, map_one, MulAction.toPermHom_apply] at ht'
    rw [ht']
    simpa using (map_one (MulAction.toPermHom (AffineGroup (ZMod p)) (ZMod p))).symm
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
  have hne : g.left.toAdd ≠ 0 := by
    intro hzero
    have h10 : s 1 = s 0 := by rw [hformula, hzero, zero_mul, add_zero]
    exact one_ne_zero (s.injective h10)
  exact mem_range_toPermHom_iff.mpr
    ⟨s 0, Units.mk0 _ hne, fun x ↦ hformula x⟩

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
  constructor
  · rintro ⟨s, h⟩
    obtain ⟨γ, hγ⟩ := hφ (SemidirectProduct.inl (Multiplicative.ofAdd 1))
    have hs : s ∈ (MulAction.toPermHom (AffineGroup (ZMod p)) (ZMod p)).range :=
      affine_of_conj_translation s (ψ γ) (by simpa only [hγ] using (h γ).symm)
    obtain ⟨a, ha⟩ := hs
    simp only [MulAction.toPermHom_apply] at ha
    refine ⟨a, fun γ ↦ ?_⟩
    apply MulAction.toPerm_injective (β := ZMod p)
    rw [← MulAction.toPermHom_apply]
    simp only [map_mul, map_inv, MulAction.toPermHom_apply]
    rw [ha]
    exact h γ
  · rintro ⟨a, ha⟩
    refine ⟨MulAction.toPerm a, fun γ ↦ ?_⟩
    simpa only [ρ, map_mul, map_inv, MulAction.toPermHom_apply] using congrArg ρ (ha γ)

end Prime

end TauCeti.AffineGroup
