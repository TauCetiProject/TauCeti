/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import TauCeti.Algebra.Module.Torsion.TateModule
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The Tate module of `ℚ_p / ℤ_p`

The `p ^ n`-torsion of `ℚ_p / ℤ_p` is `p⁻ⁿ ℤ_p / ℤ_p`, a cyclic group of order `p ^ n`: the map
`a ↦ p⁻ⁿ a` identifies `ℤ_p / p ^ n ℤ_p` with it. So for a finite index type `ι` the
`p ^ n`-torsion of `(ℚ_p / ℤ_p) ^ ι` has `(p ^ n) ^ #ι` elements, and the finite-rank criterion
`TauCeti.TateModule.nonempty_linearEquiv_of_natCard` identifies the `p`-adic Tate module of
`(ℚ_p / ℤ_p) ^ ι` with `ℤ_p ^ ι`. This is the model computation for the Tate term of the
completion exact sequence of a group whose `p`-primary torsion is divisible of finite corank.

Throughout, `ℚ_p / ℤ_p` is the quotient `ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])` of `ℚ_p` by the
image of `ℤ_p`.

## Main results

* `TauCeti.TateModule.natCard_tateModuleLevel_padicQuotient`: `(ℚ_p / ℤ_p)[p ^ n]` has `p ^ n`
  elements.
* `TauCeti.TateModule.nonempty_linearEquiv_pi_padicQuotient`: `T_p ((ℚ_p / ℤ_p) ^ ι) ≃ ℤ_p ^ ι`
  for finite `ι`.
* `TauCeti.TateModule.nonempty_linearEquiv_padicQuotient`: `T_p (ℚ_p / ℤ_p) ≃ ℤ_p`.
-/

public section

noncomputable section

namespace TauCeti

namespace TateModule

variable (p : ℕ) [hp : Fact p.Prime]

/-- The map `a ↦ p⁻ⁿ a mod ℤ_p` from `ℤ_p` to `ℚ_p / ℤ_p`. -/
private def padicQuotientLevelMap (n : ℕ) :
    ℤ_[p] →ₗ[ℤ_[p]] ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]) :=
  (1 : Submodule ℤ_[p] ℚ_[p]).mkQ ∘ₗ LinearMap.toSpanSingleton ℤ_[p] ℚ_[p] ((p : ℚ_[p]) ^ n)⁻¹

private theorem padicQuotientLevelMap_apply (n : ℕ) (a : ℤ_[p]) :
    padicQuotientLevelMap p n a = Submodule.Quotient.mk ((a : ℚ_[p]) * ((p : ℚ_[p]) ^ n)⁻¹) := by
  simp [padicQuotientLevelMap, Algebra.smul_def]

private theorem pow_ne_zero_padic (n : ℕ) : (p : ℚ_[p]) ^ n ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)

/-- The kernel of `a ↦ p⁻ⁿ a mod ℤ_p` is `p ^ n ℤ_p`. -/
private theorem ker_padicQuotientLevelMap (n : ℕ) :
    LinearMap.ker (padicQuotientLevelMap p n) = Ideal.span {(p : ℤ_[p]) ^ n} := by
  ext a
  rw [LinearMap.mem_ker, padicQuotientLevelMap_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_one, Ideal.mem_span_singleton']
  refine exists_congr fun b ↦ ?_
  rw [PadicInt.algebraMap_apply, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero_padic p n)]
  norm_cast
  exact PadicInt.ext_iff.symm

/-- The image of `a ↦ p⁻ⁿ a mod ℤ_p` is the `p ^ n`-torsion of `ℚ_p / ℤ_p`. -/
private theorem mem_range_padicQuotientLevelMap_iff (n : ℕ)
    (x : ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) :
    x ∈ LinearMap.range (padicQuotientLevelMap p n) ↔
      x ∈ AddSubgroup.torsionBy (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) ((p ^ n : ℕ) : ℤ) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [AddSubgroup.torsionBy.nsmul_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_one, LinearMap.mem_range]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := Submodule.mem_one.mp <|
      (Submodule.Quotient.eq _).mp ((padicQuotientLevelMap_apply p n a).symm.trans ha)
    refine ⟨a - p ^ n * b, ?_⟩
    rw [PadicInt.algebraMap_apply] at hb ⊢
    rw [nsmul_eq_mul, PadicInt.coe_sub, PadicInt.coe_mul, hb]
    push_cast
    field_simp [pow_ne_zero_padic p n]
    ring
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [padicQuotientLevelMap_apply, ← PadicInt.algebraMap_apply, hb, nsmul_eq_mul, Nat.cast_pow,
      mul_comm, inv_mul_cancel_left₀ (pow_ne_zero_padic p n)]

/-- **The `p ^ n`-torsion of `ℚ_p / ℤ_p` has `p ^ n` elements.** -/
theorem natCard_tateModuleLevel_padicQuotient (n : ℕ) :
    Nat.card (TateModuleLevel p (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) n) = p ^ n := by
  rw [← Nat.card_zmod (p ^ n),
    ← Nat.card_congr (Equiv.subtypeEquivRight (mem_range_padicQuotientLevelMap_iff p n)),
    ← Nat.card_congr (padicQuotientLevelMap p n).quotKerEquivRange.toEquiv,
    Nat.card_congr ((Submodule.quotEquivOfEq _ _ (ker_padicQuotientLevelMap p n)).toEquiv.trans
      (PadicInt.quotientSpanPowEquivZMod n).toEquiv)]

/-- **`T_p ((ℚ_p / ℤ_p) ^ ι) ≃ ℤ_p ^ ι`** for a finite index type `ι`. The isomorphism is
noncanonical, so the result asserts its existence. -/
theorem nonempty_linearEquiv_pi_padicQuotient (ι : Type*) [Finite ι] :
    Nonempty (TateModule p (ι → ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) ≃ₗ[ℤ_[p]] (ι → ℤ_[p])) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_of_natCard (p := p) (r := Nat.card ι) fun n ↦ by
    rw [Nat.card_congr (AddSubgroup.torsionByPiEquiv
        (fun _ : ι ↦ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) _).toEquiv, Nat.card_fun,
      natCard_tateModuleLevel_padicQuotient]
  exact ⟨e.trans (LinearEquiv.funCongrLeft ℤ_[p] ℤ_[p] (Finite.equivFin ι))⟩

/-- **`T_p (ℚ_p / ℤ_p) ≃ ℤ_p`.** The isomorphism is noncanonical, so the result asserts its
existence. -/
theorem nonempty_linearEquiv_padicQuotient :
    Nonempty (TateModule p (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) ≃ₗ[ℤ_[p]] ℤ_[p]) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_of_natCard (p := p) (r := 1) fun n ↦ by
    rw [natCard_tateModuleLevel_padicQuotient, pow_one]
  exact ⟨e.trans (LinearEquiv.funUnique (Fin 1) ℤ_[p] ℤ_[p])⟩

end TateModule

end TauCeti
