/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.Int
public import TauCeti.Algebra.Lie.CharacterBracket
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import TauCeti.Algebra.Group.Hom.Instances
import Mathlib.Tactic.Ring

/-!
# Wall normals of an integral bilinear form

For an integral bilinear form `β` on `L` and `n : L`, `LinearMap.BilinForm.normalOf β n` is the
contracted normal `v ↦ β v n`. A normal `m : L →+ ℤ` is eligible at `n`
(`LinearMap.BilinForm.IsEligibleNormal`) when it is nonzero and rationally proportional to it,
equivalently nonzero with the same kernel. For alternating `β`, the bracket character of eligible
normals at `n` and `n'` is eligible at `n + n'` provided `β n n' ≠ 0`; without this hypothesis an
eligible normal bracketed with itself gives the zero character, which is not eligible.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(iii).
-/

public section

namespace LinearMap.BilinForm

variable {L : Type*} [AddCommGroup L]

/-- The integral linear functional `v ↦ β v n` paired with a degree `n : L` by a bilinear form
`β`. For an alternating form it annihilates `n`. -/
def normalOf (β : LinearMap.BilinForm ℤ L) (n : L) : L →+ ℤ :=
  (β.flip n).toAddMonoidHom

/-- The contracted normal evaluates as `v ↦ β v n`. -/
@[simp]
theorem normalOf_apply (β : LinearMap.BilinForm ℤ L) (n v : L) :
    β.normalOf n v = β v n :=
  (rfl)

/-- The contracted normal is additive in the degree. -/
@[simp]
theorem normalOf_add (β : LinearMap.BilinForm ℤ L) (n n' : L) :
    β.normalOf (n + n') = β.normalOf n + β.normalOf n' := by
  ext v
  simp

/-- For an alternating form, the bracket character of the contracted normals at `n` and `n'` is
`β(n', n) • normalOf β (n + n')`. -/
theorem bracketCharacter_normalOf_normalOf {β : LinearMap.BilinForm ℤ L} (hβ : β.IsAlt)
    (n n' : L) :
    TauCeti.bracketCharacter (AddMonoidHom.id L) n n' (β.normalOf n) (β.normalOf n') =
      β n' n • β.normalOf (n + n') := by
  ext v
  simp only [TauCeti.bracketCharacter_apply, AddMonoidHom.id_apply, normalOf_apply,
    AddMonoidHom.smul_apply, normalOf_add, AddMonoidHom.add_apply, smul_eq_mul,
    ← hβ.neg_eq n' n]
  ring

/-- An integral normal `m : L →+ ℤ` is eligible at degree `n` for `β` when `m ≠ 0` and `m` is
rationally proportional over `ℤ` to `normalOf β n`. -/
def IsEligibleNormal (β : LinearMap.BilinForm ℤ L) (n : L) (m : L →+ ℤ) : Prop :=
  m ≠ 0 ∧ ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ a • m = b • β.normalOf n

/-- An eligible normal is nonzero. -/
theorem IsEligibleNormal.ne_zero {β : LinearMap.BilinForm ℤ L} {n : L} {m : L →+ ℤ}
    (hm : β.IsEligibleNormal n m) : m ≠ 0 :=
  hm.1

/-- Eligibility is unchanged by a nonzero integral rescaling of the normal. As for
`TauCeti.DirectedWallSpaces.rescale`, it is applied before the scalar is simplified. -/
@[simp↓]
theorem isEligibleNormal_zsmul_iff {β : LinearMap.BilinForm ℤ L} {n : L} {m : L →+ ℤ}
    {c : ℤ} (hc : c ≠ 0) :
    β.IsEligibleNormal n (c • m) ↔ β.IsEligibleNormal n m := by
  have hm0 : c • m ≠ 0 ↔ m ≠ 0 := not_congr (IsAddTorsionFree.zsmul_eq_zero_iff_right hc)
  refine ⟨fun ⟨hc0, a, b, ha, hb, hab⟩ ↦ ?_, fun ⟨hm, a, b, ha, hb, hab⟩ ↦ ?_⟩
  · refine ⟨hm0.mp hc0, a * c, b, mul_ne_zero ha hc, hb, ?_⟩
    rwa [mul_smul]
  · refine ⟨hm0.mpr hm, a, c * b, ha, mul_ne_zero hc hb, ?_⟩
    rw [smul_comm, hab, mul_smul]

/-- An integral normal is eligible at `n` if and only if it is nonzero and has the same kernel as
`normalOf β n`. -/
theorem isEligibleNormal_iff_ne_zero_and_ker_eq {β : LinearMap.BilinForm ℤ L} {n : L}
    {m : L →+ ℤ} :
    β.IsEligibleNormal n m ↔ m ≠ 0 ∧ m.ker = (β.normalOf n).ker := by
  constructor
  · rintro ⟨hm0, a, b, ha, hb, hab⟩
    refine ⟨hm0, AddSubgroup.ext fun v ↦ ?_⟩
    have hv : a * m v = b * β.normalOf n v := by
      simpa using congrArg (fun f : L →+ ℤ ↦ f v) hab
    simp only [AddMonoidHom.mem_ker]
    constructor
    · intro hmv
      rw [hmv, mul_zero] at hv
      exact (Int.mul_eq_zero.mp hv.symm).resolve_left hb
    · intro hnv
      rw [hnv, mul_zero] at hv
      exact (Int.mul_eq_zero.mp hv).resolve_left ha
  · rintro ⟨hm0, hker⟩
    obtain ⟨a, b, ha, hb, hab⟩ := m.exists_ne_zero_zsmul_eq_of_ker_eq (β.normalOf n) hker
    exact ⟨hm0, a, b, ha, hb, hab⟩

/-- An eligible normal at `n` vanishes exactly where `normalOf β n` does. -/
theorem IsEligibleNormal.apply_eq_zero_iff {β : LinearMap.BilinForm ℤ L} {n : L} {m : L →+ ℤ}
    (hm : β.IsEligibleNormal n m) (v : L) : m v = 0 ↔ β v n = 0 := by
  rw [← AddMonoidHom.mem_ker, (isEligibleNormal_iff_ne_zero_and_ker_eq.mp hm).2,
    AddMonoidHom.mem_ker, normalOf_apply]

/-- For an alternating form, an eligible normal at `n` annihilates `n`. -/
theorem IsEligibleNormal.apply_self_eq_zero {β : LinearMap.BilinForm ℤ L} (hβ : β.IsAlt)
    {n : L} {m : L →+ ℤ} (hm : β.IsEligibleNormal n m) :
    m n = 0 :=
  (hm.apply_eq_zero_iff n).mpr (hβ n)

/-- Eligible normals with nonvanishing form pairing contract via `bracketCharacter` to an eligible
normal at the sum degree. -/
theorem IsEligibleNormal.bracketCharacter {β : LinearMap.BilinForm ℤ L} (hβ : β.IsAlt)
    {n n' : L} {m m' : L →+ ℤ}
    (hm : β.IsEligibleNormal n m) (hm' : β.IsEligibleNormal n' m') (hnn' : β n n' ≠ 0) :
    β.IsEligibleNormal (n + n') (TauCeti.bracketCharacter (AddMonoidHom.id L) n n' m m') := by
  obtain ⟨a, b, ha, hb, hab⟩ := hm.2
  obtain ⟨a', b', ha', hb', hab'⟩ := hm'.2
  -- Rescale both normals to the contracted normals, where the bracket is computed directly.
  have hrel : (a * a') • TauCeti.bracketCharacter (AddMonoidHom.id L) n n' m m' =
      (b * b' * β n' n) • β.normalOf (n + n') := by
    rw [← TauCeti.bracketCharacter_smul_smul, hab, hab', TauCeti.bracketCharacter_smul_smul,
      bracketCharacter_normalOf_normalOf hβ, smul_smul]
  have hβ' : β n' n ≠ 0 := fun h0 ↦ hnn' (by rw [← hβ.neg_eq n' n, h0, neg_zero])
  have hnorm : β.normalOf (n + n') ≠ 0 := fun h0 ↦ hnn' <| by
    simpa [hβ n] using DFunLike.congr_fun h0 n
  have hbc : b * b' * β n' n ≠ 0 := mul_ne_zero (mul_ne_zero hb hb') hβ'
  refine ⟨fun h0 ↦ hnorm ?_, a * a', b * b' * β n' n, mul_ne_zero ha ha', hbc, hrel⟩
  rw [h0, smul_zero] at hrel
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right hbc).mp hrel.symm

end LinearMap.BilinForm
