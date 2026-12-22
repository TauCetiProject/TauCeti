/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# The parity lemma for nebentypus character spaces

The weight and the nebentypus of a nonzero modular form determine each other's parity:
`M_k(Γ₁(N), χ) ≠ 0` forces `χ(-1) = (-1)^k`. This is the emptiness criterion that odd
weights and Eisenstein constructions consume. It is stated on the diamond operators and
character spaces of `TauCeti.NumberTheory.ModularForms.DiamondOperators`.

The mechanism is `-I`. It lies in `Γ₀(N)` at every level, and its lower-right entry is the
unit `-1`, so it represents the diamond operator `⟨-1⟩`. On the other hand `-I` acts
trivially on `ℍ` and has determinant `1`, so slashing by it is multiplication by the scalar
`(-1)^k` (`ModularForm.slash_neg_one`). Comparing the two readings gives
`⟨-1⟩ = (-1)^k` as an operator (`diamondOp_neg_one`), and hence `χ(-1) = (-1)^k` on any
nonzero element of the `χ`-eigenspace. The same comparison needs no holomorphy: it already holds
for the bare `χ`-invariant functions of `functionCharSpace`, and the statement for modular forms
is read off from there.

The criterion is one-directional: matching parities do not make the space nonzero, and
nothing here claims they do. At the degenerate levels `N ∣ 2`, where `-I` lies in `Γ₁(N)`
itself (`CongruenceSubgroup.neg_one_mem_Gamma1_iff`), the same computation kills the whole of
`M_k(Γ₁(N))` in odd weight (`ModularForm.eq_zero_of_odd_of_dvd_two`, deduced from Mathlib's
`ModularForm.eq_zero_of_neg_one_mem`). That is consistent with the parity lemma rather than
additional to it: there `-1 = 1` in `(ZMod N)ˣ`, so every `χ` has `χ(-1) = 1 ≠ -1 = (-1)^k`.

## Main results

* `diamondOp_neg_one`, `diamondOpCusp_neg_one`: the diamond operator `⟨-1⟩` is the scalar
  `(-1)^k`.
* `char_neg_one_of_mem_functionCharSpace`: the parity lemma for bare functions,
  `χ(-1) = (-1)^k` for a nonzero `χ`-invariant function of weight `k`, with
  `char_neg_one_smul_of_mem_functionCharSpace` its scalar form and
  `functionCharSpace_eq_bot_of_char_neg_one_ne` its emptiness criterion.
* `char_neg_one_of_mem_modFormCharSpace`, `char_neg_one_of_mem_cuspFormCharSpace`: the parity
  lemma, `χ(-1) = (-1)^k` for a nonzero form in the `χ`-eigenspace.
* `modFormCharSpace_eq_bot_of_char_neg_one_ne`, `cuspFormCharSpace_eq_bot_of_char_neg_one_ne`:
  its contrapositive, the emptiness criterion; `char_neg_one_of_modFormCharSpace_ne_bot` and
  `char_neg_one_of_cuspFormCharSpace_ne_bot` restate the lemma on the space itself.
* `modFormCharSpace_one_eq_bot_of_odd`: there are no odd-weight forms with trivial nebentypus,
  the classical `M_k(Γ₀(N)) = 0` for odd `k`; `even_of_mem_modFormCharSpace_one_of_ne_zero` and
  `even_of_mem_cuspFormCharSpace_one_of_ne_zero` read it as the evenness of the weight of a
  nonzero form.
* `even_changeLevel_inv_mul_changeLevel_of_modFormCharSpace_ne_bot`: the quotient of the
  zero-extended nebentypes of nonzero spaces `M_k(Γ₁(N), χ)` and `M_k(Γ₁(M), ψ)` of the same
  weight, lifted to a common multiple of the levels, is even.
* `ModularForm.finrank_eq_zero_of_neg_one_mem`, `CuspForm.finrank_eq_zero_of_neg_one_mem`: for
  `-1 ∈ Γ` the modular forms and the cusp forms of odd weight have dimension `0`.
* `ModularForm.eq_zero_of_odd_of_dvd_two`: at the levels `N ∣ 2` all of `M_k(Γ₁(N))` vanishes
  in odd weight.

## References

* Diamond–Shurman, *A first course in modular forms*, §5.1 (the remark following the
  definition of `M_k(N, χ)`)
* Miyake, *Modular forms*, §4.3
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {N : ℕ} {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}

/-! ### The diamond operator at `-1` -/

/-- The diamond operator `⟨-1⟩` acts on `M_k(Γ₁(N))` as the scalar `(-1)^k`: it is
represented by `-I ∈ Γ₀(N)`, and slashing by `-I` is multiplication by `(-1)^k`. -/
theorem coe_diamondOp_neg_one (k : ℤ) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(diamondOp k (-1 : (ZMod N)ˣ) f) = (-1 : ℂ) ^ k • ⇑f := by
  rw [coe_diamondOp k (-1 : (ZMod N)ˣ) (Gamma0.negOne N) Gamma0Map_toHomUnits_negOne f,
    Gamma0.coe_negOne, mapGL_neg_one, ModularForm.slash_neg_one]
  rfl

/-- The diamond operator `⟨-1⟩` on `M_k(Γ₁(N))` is the scalar `(-1)^k`. -/
@[simp]
theorem diamondOp_neg_one (k : ℤ) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    diamondOp k (-1 : (ZMod N)ˣ) f = ((-1 : ℂ) ^ k) • f :=
  ModularForm.ext fun z ↦ congr_fun (coe_diamondOp_neg_one k f) z

/-- The diamond operator `⟨-1⟩` acts on `S_k(Γ₁(N))` as the scalar `(-1)^k`. -/
theorem coe_diamondOpCusp_neg_one (k : ℤ) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(diamondOpCusp k (-1 : (ZMod N)ˣ) f) = (-1 : ℂ) ^ k • ⇑f := by
  rw [coe_diamondOpCusp k (-1 : (ZMod N)ˣ) (Gamma0.negOne N) Gamma0Map_toHomUnits_negOne f,
    Gamma0.coe_negOne, mapGL_neg_one, ModularForm.slash_neg_one]
  rfl

/-- The diamond operator `⟨-1⟩` on `S_k(Γ₁(N))` is the scalar `(-1)^k`. -/
@[simp]
theorem diamondOpCusp_neg_one (k : ℤ) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    diamondOpCusp k (-1 : (ZMod N)ˣ) f = ((-1 : ℂ) ^ k) • f :=
  CuspForm.ext fun z ↦ congr_fun (coe_diamondOpCusp_neg_one k f) z

/-! ### The parity lemma -/

/-- On a `χ`-invariant function of weight `k` for `Γ₀(N)`, the scalars `χ(-1)` and `(-1)^k`
act alike: both are the slash by `-I ∈ Γ₀(N)`, read once through the nebentypus relation and
once as a scalar matrix. No analytic condition on `f` is involved. -/
theorem char_neg_one_smul_of_mem_functionCharSpace {f : ℍ → ℂ}
    (hf : f ∈ functionCharSpace k χ) : (χ (-1) : ℂ) • f = (-1 : ℂ) ^ k • f := by
  have h := slash_mapGL_eq_smul_of_mem_functionCharSpace hf (Gamma0.negOne N)
  rw [Gamma0.coe_negOne, mapGL_neg_one, ModularForm.slash_neg_one,
    Gamma0Map_toHomUnits_negOne] at h
  rw [← h]
  funext z
  simp

/-- **The parity lemma for `χ`-invariant functions.** If a nonzero function `f : ℍ → ℂ`
satisfies the weight-`k` nebentypus relation for `Γ₀(N)` and `χ`, then `χ(-1) = (-1)^k`. -/
theorem char_neg_one_of_mem_functionCharSpace {f : ℍ → ℂ} (hf : f ∈ functionCharSpace k χ)
    (hf0 : f ≠ 0) : (χ (-1) : ℂ) = (-1 : ℂ) ^ k :=
  (smul_left_inj hf0).mp (char_neg_one_smul_of_mem_functionCharSpace hf)

/-- If the parities of `χ` and `k` disagree, no nonzero function is `χ`-invariant of
weight `k`. -/
theorem functionCharSpace_eq_bot_of_char_neg_one_ne (h : (χ (-1) : ℂ) ≠ (-1 : ℂ) ^ k) :
    functionCharSpace (N := N) k χ = ⊥ :=
  Submodule.eq_bot_iff _ |>.mpr fun _f hf ↦
    not_not.mp fun hf0 ↦ h (char_neg_one_of_mem_functionCharSpace hf hf0)

/-- **The parity lemma.** If `M_k(Γ₁(N), χ)` contains a nonzero form then `χ(-1) = (-1)^k`.

Equivalently: the nebentypus of a nonzero modular form has the parity of its weight. This is
`char_neg_one_of_mem_functionCharSpace` read on the underlying function. -/
theorem char_neg_one_of_mem_modFormCharSpace {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k χ) (hf0 : f ≠ 0) : (χ (-1) : ℂ) = (-1 : ℂ) ^ k :=
  char_neg_one_of_mem_functionCharSpace ((coe_mem_functionCharSpace_iff k χ f).mpr hf)
    fun h ↦ hf0 (DFunLike.coe_injective (by simpa using h))

/-- **The parity lemma for cusp forms.** If `S_k(Γ₁(N), χ)` contains a nonzero form then
`χ(-1) = (-1)^k`. -/
theorem char_neg_one_of_mem_cuspFormCharSpace {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k χ) (hf0 : f ≠ 0) : (χ (-1) : ℂ) = (-1 : ℂ) ^ k :=
  char_neg_one_of_mem_modFormCharSpace ((coe_mem_modFormCharSpace_iff k χ f).mpr hf)
    fun h ↦ hf0 (CuspForm.toModularFormₗ_injective
      (by rw [map_zero, CuspForm.toModularFormₗ_eq_coe]; exact h))

/-! ### The emptiness criterion -/

/-- If the parities of `χ` and `k` disagree, `M_k(Γ₁(N), χ)` is zero. -/
theorem modFormCharSpace_eq_bot_of_char_neg_one_ne (h : (χ (-1) : ℂ) ≠ (-1 : ℂ) ^ k) :
    modFormCharSpace (N := N) k χ = ⊥ :=
  Submodule.eq_bot_iff _ |>.mpr fun _f hf ↦
    not_not.mp fun hf0 ↦ h (char_neg_one_of_mem_modFormCharSpace hf hf0)

/-- If the parities of `χ` and `k` disagree, `S_k(Γ₁(N), χ)` is zero. -/
theorem cuspFormCharSpace_eq_bot_of_char_neg_one_ne (h : (χ (-1) : ℂ) ≠ (-1 : ℂ) ^ k) :
    cuspFormCharSpace (N := N) k χ = ⊥ :=
  Submodule.eq_bot_iff _ |>.mpr fun _f hf ↦
    not_not.mp fun hf0 ↦ h (char_neg_one_of_mem_cuspFormCharSpace hf hf0)

/-- **The parity lemma**: if `M_k(Γ₁(N), χ)` is nonzero then `χ(-1) = (-1)^k`. -/
theorem char_neg_one_of_modFormCharSpace_ne_bot (h : modFormCharSpace (N := N) k χ ≠ ⊥) :
    (χ (-1) : ℂ) = (-1 : ℂ) ^ k :=
  not_not.mp fun hne ↦ h (modFormCharSpace_eq_bot_of_char_neg_one_ne hne)

/-- **The parity lemma for cusp forms**: if `S_k(Γ₁(N), χ)` is nonzero then `χ(-1) = (-1)^k`. -/
theorem char_neg_one_of_cuspFormCharSpace_ne_bot (h : cuspFormCharSpace (N := N) k χ ≠ ⊥) :
    (χ (-1) : ℂ) = (-1 : ℂ) ^ k :=
  not_not.mp fun hne ↦ h (cuspFormCharSpace_eq_bot_of_char_neg_one_ne hne)

/-- An even weight admits only even nebentypus: `χ(-1) = 1`. -/
theorem char_neg_one_eq_one_of_even {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k χ) (hf0 : f ≠ 0) (hk : Even k) : (χ (-1) : ℂ) = 1 := by
  rw [char_neg_one_of_mem_modFormCharSpace hf hf0, hk.neg_one_zpow]

/-- An odd weight admits only odd nebentypus: `χ(-1) = -1`. -/
theorem char_neg_one_eq_neg_one_of_odd {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k χ) (hf0 : f ≠ 0) (hk : Odd k) : (χ (-1) : ℂ) = -1 := by
  rw [char_neg_one_of_mem_modFormCharSpace hf hf0, hk.neg_one_zpow]

/-- There are no nonzero odd-weight forms with trivial nebentypus: `M_k(N, 1) = 0` for `k`
odd. This is the classical statement that `M_k(Γ₀(N))` vanishes in odd weight, since
`-I ∈ Γ₀(N)` acts on it by `(-1)^k = -1`. -/
theorem modFormCharSpace_one_eq_bot_of_odd (hk : Odd k) :
    modFormCharSpace (N := N) k 1 = ⊥ :=
  modFormCharSpace_eq_bot_of_char_neg_one_ne (by norm_num [hk.neg_one_zpow])

/-- There are no nonzero odd-weight cusp forms with trivial nebentypus. -/
theorem cuspFormCharSpace_one_eq_bot_of_odd (hk : Odd k) :
    cuspFormCharSpace (N := N) k 1 = ⊥ :=
  cuspFormCharSpace_eq_bot_of_char_neg_one_ne (by norm_num [hk.neg_one_zpow])

/-- A nonzero form with trivial nebentypus has even weight. -/
theorem even_of_mem_modFormCharSpace_one_of_ne_zero
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k 1) (hf0 : f ≠ 0) : Even k := by
  refine Int.even_or_odd k |>.resolve_right fun hk ↦ hf0 ?_
  simpa using (modFormCharSpace_one_eq_bot_of_odd hk).le hf

/-- A nonzero cusp form with trivial nebentypus has even weight. -/
theorem even_of_mem_cuspFormCharSpace_one_of_ne_zero
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k 1) (hf0 : f ≠ 0) : Even k := by
  refine Int.even_or_odd k |>.resolve_right fun hk ↦ hf0 ?_
  simpa using (cuspFormCharSpace_one_eq_bot_of_odd hk).le hf

/-! ### The quotient of two nebentypes -/

/-- **The quotient of two nebentypes of the same weight is even.** If `M_k(Γ₁(N), χ)` and
`M_k(Γ₁(M), ψ)` are both nonzero, the parity lemma gives `χ(-1) = ψ(-1) = (-1)^k`, so the
quotient `χ⁻¹ ψ` of the zero-extended characters, lifted to any common multiple `L` of the
levels, is even. -/
theorem even_changeLevel_inv_mul_changeLevel_of_modFormCharSpace_ne_bot {M L : ℕ}
    {ψ : (ZMod M)ˣ →* ℂˣ} (hN : N ∣ L) (hM : M ∣ L) (hχ : modFormCharSpace (N := N) k χ ≠ ⊥)
    (hψ : modFormCharSpace (N := M) k ψ ≠ ⊥) :
    ((DirichletCharacter.changeLevel hN (MulChar.ofUnitHom χ))⁻¹ *
      DirichletCharacter.changeLevel hM (MulChar.ofUnitHom ψ)).Even := by
  have hpar {N : ℕ} {χ : (ZMod N)ˣ →* ℂˣ} (h : modFormCharSpace (N := N) k χ ≠ ⊥) :
      MulChar.ofUnitHom χ (-1) = (-1 : ℂ) ^ k := by
    rw [← Units.val_one, ← Units.val_neg, MulChar.ofUnitHom_coe]
    exact char_neg_one_of_modFormCharSpace_ne_bot h
  rw [DirichletCharacter.Even, MulChar.mul_apply, MulChar.inv_apply_eq_inv',
    DirichletCharacter.changeLevel_apply_neg_one, DirichletCharacter.changeLevel_apply_neg_one,
    hpar hχ, hpar hψ]
  exact inv_mul_cancel₀ (zpow_ne_zero k (neg_ne_zero.mpr one_ne_zero))

/-! ### Odd weights with `-1 ∈ Γ` -/

/-- If `-1 ∈ Γ`, the modular forms of odd weight for `Γ` vanish
(`ModularForm.eq_zero_of_neg_one_mem`), so they span a space of dimension `0`. -/
theorem ModularForm.finrank_eq_zero_of_neg_one_mem {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (hΓ : -1 ∈ Γ) (hk : Odd k) : Module.finrank ℂ (ModularForm Γ k) = 0 :=
  Module.finrank_eq_zero_of_rank_eq_zero <|
    rank_zero_iff_forall_zero.mpr (_root_.ModularForm.eq_zero_of_neg_one_mem hΓ hk)

/-- If `-1 ∈ Γ`, the cusp forms of odd weight for `Γ` vanish, so they span a space of
dimension `0`. -/
theorem CuspForm.finrank_eq_zero_of_neg_one_mem {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (hΓ : -1 ∈ Γ) (hk : Odd k) : Module.finrank ℂ (CuspForm Γ k) = 0 :=
  Module.finrank_eq_zero_of_rank_eq_zero <| rank_zero_iff_forall_zero.mpr fun _ ↦
    CuspForm.toModularFormₗ_injective <|
      (_root_.ModularForm.eq_zero_of_neg_one_mem hΓ hk _).trans (map_zero _).symm

/-! ### The degenerate levels `N ∣ 2` -/

/-- At the levels `N ∣ 2`, exactly those with `-I ∈ Γ₁(N)`, every odd-weight modular form for
`Γ₁(N)` vanishes. -/
theorem ModularForm.eq_zero_of_odd_of_dvd_two (hN : N ∣ 2) (hk : Odd k)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) : f = 0 :=
  _root_.ModularForm.eq_zero_of_neg_one_mem
    (Subgroup.mem_map.mpr ⟨-1, neg_one_mem_Gamma1_iff.mpr hN, mapGL_neg_one⟩) hk f

end TauCeti
