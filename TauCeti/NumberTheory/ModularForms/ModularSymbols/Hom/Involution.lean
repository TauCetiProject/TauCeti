/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Hecke
import TauCeti.LinearAlgebra.Eigenspace.Separation

/-!
# The involution at infinity and the signs of modular symbols

The matrix `ι = !![-1, 0; 0, 1]` has determinant `-1` and square `1`. It acts on the cusps by
`x ↦ -x`, fixing `0` and `∞`, and it lies in the monoid `Σ₀(N)` of
`TauCeti.NumberTheory.HeckeRing.GL2.Sigma0` (`HeckeRing.GL2.Sigma0.iota`). So when
`Σ₀(N)` acts on the right on the coefficients `V` through `act`, every additive map `φ : Δ₀ → V` has
the slash `(φ ∣ ι)(D) = φ(ι D) ∣ ι`, and `φ ∣ ι ∣ ι = φ`.

Conjugation by `ι` negates the off-diagonal entries of a matrix
(`Matrix.SpecialLinearGroup.conjJ` on `SL(2, ℤ)`). Let `Γ ≤ Γ₀(N)` be stable under it, as `Γ₀(N)`
and `Γ₁(N)` are, and let `act` extend the representation `ρ` of `Γ`
(`TauCeti.ModularSymbol.IsSlashExtension`). Then `ι γ = γ' ι` with `γ' = conjJ γ ∈ Γ`, so the slash
by `ι` maps a modular symbol `φ ∈ Symb_Γ(V)`, which is fixed by the slash of `Γ`, to a modular
symbol: this is the **involution at infinity** `φ ↦ φ ∣ ι` of `Symb_Γ(V)`. Since `ι ∉ SL(2, ℤ)`, it
is not one of the trivial slashes by `Γ`.

At level `Γ₀(N)` the involution commutes with the Hecke operators `T_p` and `U_q`: `ι` commutes
with `!![p, 0; 0, 1]`, and `!![1, b; 0, q] ι` lies in the right coset of `Γ₀(N)` of
`ι !![1, -b; 0, q]`, so conjugation by `ι` permutes the terms of `U_q` modulo `Γ₀(N)`.

If `2` is a unit in `R`, the module of modular symbols is the direct sum of the `±1`-eigenspaces
`Symb_Γ(V)^±` of `ι`, through `φ = (φ + φ ∣ ι) / 2 + (φ - φ ∣ ι) / 2`, and the Hecke operators
preserve each sign (`Module.End.mapsTo_genEigenspace_of_comm`). Over an arbitrary ring, the sum of
the two eigenspaces contains `2 φ` for every `φ`
(`TauCeti.two_smul_mem_eigenspace_one_sup_eigenspace_neg_one`), but it need not be everything.

## Main results

* `TauCeti.ModularSymbol.slash_iota_slash_iota`: `φ ∣ ι ∣ ι = φ`.
* `TauCeti.ModularSymbol.apply_iota_apply_eq`: for a right action of `Σ₀(N)` and `Γ ≤ Γ₀(N)` stable
  under `conjJ`, the action of `ι` preserves the vectors fixed by `Γ`.
* `TauCeti.ModularSymbol.slash_iota_mem_symb`: for `Γ ≤ Γ₀(N)` stable under `conjJ`, the slash by
  `ι` preserves `Symb_Γ(V)`.
* `TauCeti.ModularSymbol.iotaSymb`: the involution at infinity of `Symb_Γ(V)`, involutive by
  `TauCeti.ModularSymbol.iotaSymb_involutive`.
* `TauCeti.ModularSymbol.heckeU_slash_iota`, `TauCeti.ModularSymbol.heckeT_slash_iota`: on
  `Symb_{Γ₀(N)}(V)`, `U_q` and `T_p` commute with `ι`, and
  `TauCeti.ModularSymbol.commute_iotaSymb_heckeUSymb`,
  `TauCeti.ModularSymbol.commute_iotaSymb_heckeTSymb`: the same for the endomorphisms of the
  modular symbols.
* `TauCeti.ModularSymbol.isCompl_eigenspace_iotaSymb`: if `2` is a unit, `Symb_Γ(V)` is the direct
  sum of its plus and minus parts.

## References

* R. Pollack and G. Stevens, *Overconvergent modular symbols and `p`-adic `L`-functions*,
  Ann. Sci. Éc. Norm. Supér. (4) **44** (2011), 1–42, §2.1.
-/

public section

open MonoidAlgebra Matrix.SpecialLinearGroup MulOpposite CongruenceSubgroup HeckeRing.GL2
open scoped MatrixGroups

namespace TauCeti.ModularSymbol

open ModularSymbols

section CommSemiring

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] {N : ℕ}
  {act : Representation R (Sigma0 N)ᵐᵒᵖ V}

/-! ### The slash by `ι` -/

/-- **`φ ∣ ι ∣ ι = φ`**, since `ι² = 1`. -/
@[simp]
theorem slash_iota_slash_iota (φ : degreeZero ℤ →+ V) :
    slash act (Sigma0.iota N) (slash act (Sigma0.iota N) φ) = φ := by
  rw [slash_slash, Sigma0.iota_mul_iota, slash_one, LinearMap.id_apply]

/-- The slash by `ι` is an involution of the additive maps `Δ₀ →+ V`. -/
theorem slash_iota_involutive : Function.Involutive (slash act (Sigma0.iota N)) :=
  slash_iota_slash_iota

/-! ### The involution on modular symbols -/

variable {Γ : Subgroup SL(2, ℤ)} {ρ : Representation R Γ V}

/-- **The action of `ι` preserves the vectors fixed by `Γ`**, for a right action `A` of `Σ₀(N)`
and a subgroup `Γ ≤ Γ₀(N)` stable under conjugation by `ι` (`Matrix.SpecialLinearGroup.conjJ`):
`ι γ = γ' ι` with `γ' = conjJ γ ∈ Γ`, and `γ'` fixes `m`. -/
theorem apply_iota_apply_eq {M : Type*} [AddCommMonoid M] [Module R M]
    {A : Representation R (Sigma0 N)ᵐᵒᵖ M} (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {m : M}
    (hm : ∀ γ : Gamma0 N, (γ : SL(2, ℤ)) ∈ Γ → A (op (gamma0ToSigma0 N γ)) m = m)
    {γ : Gamma0 N} (hγ : (γ : SL(2, ℤ)) ∈ Γ) :
    A (op (gamma0ToSigma0 N γ)) (A (op (Sigma0.iota N)) m) = A (op (Sigma0.iota N)) m := by
  rw [← mul_apply_eq_comp, ← map_mul, ← op_mul, Sigma0.iota_mul_gamma0ToSigma0, op_mul, map_mul,
    mul_apply_eq_comp, hm _ (hΓι _ hγ)]

/-- **The slash by `ι` preserves the modular symbols** of a subgroup `Γ ≤ Γ₀(N)` stable under
conjugation by `ι` (`Matrix.SpecialLinearGroup.conjJ`), when `act` extends the representation of
`Γ`: `ι γ = γ' ι` with `γ' = conjJ γ ∈ Γ`, and `γ'` fixes `φ`. -/
theorem slash_iota_mem_symb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) :
    slash act (Sigma0.iota N) φ ∈ symb ρ :=
  (mem_symb_iff_slash_eq hact hΓ).mpr fun γ ↦ by
    simpa only [slashRep_op] using apply_iota_apply_eq (A := slashRep act) hΓι
      (fun _ hγ ↦ by rw [slashRep_op, slash_gamma0ToSigma0_eq_self hact hφ hγ]) γ.property

/-- **The involution at infinity** `φ ↦ φ ∣ ι` of the modular symbols `Symb_Γ(V)`, for a subgroup
`Γ ≤ Γ₀(N)` stable under conjugation by `ι` and a right action `act` of `Σ₀(N)` extending the
representation of `Γ` (`slash_iota_mem_symb`). It is involutive (`iotaSymb_involutive`); its `±1`
eigenspaces are the plus and minus parts of `Symb_Γ(V)`. For `Γ₀(N)` and `Γ₁(N)` the stability
hypothesis `hΓι` is `TauCeti.conjJ_mem_Gamma0` and `TauCeti.conjJ_mem_Gamma1`. -/
noncomputable def iotaSymb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) : Module.End R (symb ρ) :=
  (slash act (Sigma0.iota N)).restrict fun _ ↦ slash_iota_mem_symb hact hΓ hΓι

/-- The modular symbol `iotaSymb hact hΓ hΓι φ` is `φ ∣ ι`. -/
@[simp]
theorem coe_iotaSymb_apply (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (φ : symb ρ) :
    (iotaSymb hact hΓ hΓι φ : degreeZero ℤ →+ V) = slash act (Sigma0.iota N) φ :=
  (rfl)

/-- The involution at infinity is involutive. -/
theorem iotaSymb_involutive (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) : Function.Involutive (iotaSymb hact hΓ hΓι) := fun φ ↦
  Subtype.ext <| by simp

/-- The involution at infinity squares to the identity. -/
@[simp]
theorem iotaSymb_mul_self (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) : iotaSymb hact hΓ hΓι * iotaSymb hact hΓ hΓι = 1 :=
  LinearMap.ext <| iotaSymb_involutive hact hΓ hΓι

/-! ### Commutation with the Hecke operators at level `Γ₀(N)` -/

variable {ρ : Representation R (Gamma0 N) V}

/-- **`U_q` commutes with `ι` on the modular symbols of level `Γ₀(N)`**:
`(φ ∣ ι) ∣ U_q = (φ ∣ U_q) ∣ ι`. The terms `φ ∣ !![1, b; 0, q] ∣ ι` and
`φ ∣ ι ∣ !![1, -b; 0, q]` agree, since the two matrices `!![1, b; 0, q] ι` and
`ι !![1, -b; 0, q]` lie in the same right coset of `Γ₀(N)`. -/
theorem heckeU_slash_iota (hact : IsSlashExtension act ρ) (q : ℕ) {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb ρ) :
    heckeU act q (slash act (Sigma0.iota N) φ) = slash act (Sigma0.iota N) (heckeU act q φ) := by
  rw [heckeU_def, slashSum_apply, slashSum_apply, map_sum]
  -- For `q = 0` both sums are empty; otherwise reindex by `b ↦ -b` in `ℤ / q`.
  obtain rfl | hq := eq_or_ne q 0
  · simp
  have : NeZero q := ⟨hq⟩
  refine Fintype.sum_equiv (Equiv.neg (Fin q)) _ _ fun b ↦ ?_
  obtain ⟨γ, hγ⟩ := Sigma0.exists_upperTri_mul_iota_eq (N := N) q (-b)
  rw [neg_neg] at hγ
  rw [Equiv.neg_apply, slash_slash _ (Sigma0.upperTri N q (-b)), hγ, ← slash_slash,
    slash_gamma0ToSigma0_eq_self hact hφ γ.property, slash_slash]

/-- **`T_p` commutes with `ι` on the modular symbols of level `Γ₀(N)`**:
`(φ ∣ ι) ∣ T_p = (φ ∣ T_p) ∣ ι`. Besides the terms of `U_p`, `T_p` has the term
`!![p, 0; 0, 1]` when `p ∤ N`, which commutes with `ι`. -/
theorem heckeT_slash_iota (hact : IsSlashExtension act ρ) (p : ℕ) [Fact p.Prime]
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) :
    heckeT act p (slash act (Sigma0.iota N) φ) = slash act (Sigma0.iota N) (heckeT act p φ) := by
  rw [heckeT_def, LinearMap.add_apply, LinearMap.add_apply, map_add, heckeU_slash_iota hact p hφ]
  congr 1
  split_ifs with hpN
  · rw [slash_slash, slash_slash, (Sigma0.commute_iota_scale _ _ _).eq]
  · simp

/-- **`U_q` commutes with the involution at infinity** on `Symb_{Γ₀(N)}(V)`, for a prime `q ∣ N`. -/
theorem commute_iotaSymb_heckeUSymb (hact : IsSlashExtension act ρ) (q : ℕ) [Fact q.Prime]
    (hqN : q ∣ N) :
    Commute (iotaSymb hact le_rfl fun _ ↦ TauCeti.conjJ_mem_Gamma0) (heckeUSymb hact q hqN) :=
  LinearMap.ext fun φ ↦ Subtype.ext <| by
    simp [heckeU_slash_iota hact q φ.property]

/-- **`T_p` commutes with the involution at infinity** on `Symb_{Γ₀(N)}(V)`, for every prime `p`.
-/
theorem commute_iotaSymb_heckeTSymb (hact : IsSlashExtension act ρ) (p : ℕ) [Fact p.Prime] :
    Commute (iotaSymb hact le_rfl fun _ ↦ TauCeti.conjJ_mem_Gamma0) (heckeTSymb hact p) :=
  LinearMap.ext fun φ ↦ Subtype.ext <| by
    simp [heckeT_slash_iota hact p φ.property]

end CommSemiring

/-! ### The plus and minus parts -/

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {N : ℕ}
  {act : Representation R (Sigma0 N)ᵐᵒᵖ V} {Γ : Subgroup SL(2, ℤ)} {ρ : Representation R Γ V}

/-- A modular symbol lies in the `s`-eigenspace of the involution at infinity iff
`φ ∣ ι = s φ`; for `s = 1` and `s = -1` these are the plus and minus parts of `Symb_Γ(V)`. -/
theorem mem_eigenspace_iotaSymb_iff (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {s : R} {φ : symb ρ} :
    φ ∈ (iotaSymb hact hΓ hΓι).eigenspace s ↔
      slash act (Sigma0.iota N) φ = s • (φ : degreeZero ℤ →+ V) := by
  rw [Module.End.mem_eigenspace_iff, ← Subtype.coe_inj, coe_iotaSymb_apply, Submodule.coe_smul]

/-- **The plus/minus decomposition**: if `2` is a unit in `R`, the modular symbols `Symb_Γ(V)` are
the direct sum of the `±1`-eigenspaces `Symb_Γ(V)^±` of the involution at infinity. -/
theorem isCompl_eigenspace_iotaSymb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) (h2 : IsUnit (2 : R)) :
    IsCompl ((iotaSymb hact hΓ hΓι).eigenspace 1) ((iotaSymb hact hΓ hΓι).eigenspace (-1)) :=
  isCompl_eigenspace_one_neg_one h2 (iotaSymb_involutive hact hΓ hΓι)

end CommRing

end TauCeti.ModularSymbol
