/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.AdicCompletion.TopologicalBasis
import TauCeti.RingTheory.QuotSMulTop

/-!
# Reduction modulo `p` of finite free `ℤ_p`-modules

A finite free `ℤ_p`-module `M` of rank `r` is isomorphic to `ℤ_p ^ r`, so its reduction
`M / pM` is isomorphic to `(ℤ_p / p) ^ r ≃ 𝔽_p ^ r` and has `p ^ r` elements.

For the free `ℤ_p`-module `ℤ_p[X] = X →₀ ℤ_[p]`, the integral lattice `ℤ[X] = X →₀ ℤ`, embedded
by the integral cast `Finsupp.mapRange.addMonoidHom (Int.castAddHom ℤ_[p])`, already surjects
onto `ℤ_p[X] / p ℤ_p[X]`, and it is `p`-saturated in `ℤ_p[X]`. So the cokernel of
`ℤ[X] → ℤ_p[X]` is uniquely `p`-divisible.

## Main results

* `TauCeti.natCard_quotient_padicInt_smul_top`: reduction modulo `p` of a finite free
  `ℤ_p`-module of rank `r` has `p^r` elements.
* `TauCeti.PadicInt.exists_finsupp_eq_mapRange_intCast_add`: every element of `ℤ_p[X]` lies in
  `ℤ[X]` modulo `p`.
* `TauCeti.PadicInt.mem_range_finsupp_mapRange_intCast_of_smul_mem`: an element of `ℤ_p[X]`
  whose `p`-fold lies in `ℤ[X]` lies in `ℤ[X]`.
-/

public section

namespace TauCeti

open scoped Pointwise

universe u

variable (p : ℕ) [Fact p.Prime]

/-- **The reduction of a finite free `ℤ_p`-module has the expected cardinality.** If `M` is
free of finite rank over `ℤ_p`, then `M / pM` has `p ^ finrank M` elements. -/
theorem natCard_quotient_padicInt_smul_top (M : Type u) [AddCommGroup M] [Module ℤ_[p] M]
    [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M] :
    Nat.card (M ⧸ (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] M)) =
      p ^ Module.finrank ℤ_[p] M := by
  rw [QuotSMulTop.natCard_eq_pow_finrank,
    PadicInt.natCard_quotient_span (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
    PadicInt.valuation_p, pow_one]

namespace PadicInt

variable {p} {X : Type*}

/-- Every element of `ℤ_p[X] = X →₀ ℤ_[p]` lies in the integral lattice `ℤ[X]` modulo `p`: every
`p`-adic integer is congruent to an integer modulo `p`. -/
theorem exists_finsupp_eq_mapRange_intCast_add (v : X →₀ ℤ_[p]) :
    ∃ w : X →₀ ℤ, ∃ y : X →₀ ℤ_[p],
      v = Finsupp.mapRange.addMonoidHom (Int.castAddHom ℤ_[p]) w + (p : ℤ) • y := by
  classical
  have h (a : ℤ_[p]) : ∃ n : ℤ, ∃ z, a = n + p * z := by
    obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range a
    rw [PadicInt.maximalIdeal_eq_span_p (p := p)] at hn
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hn
    exact ⟨n, z, by push_cast; linear_combination -hz⟩
  choose n z hz using h
  -- choose the decomposition `0 = 0 + p • 0` at `0`, so that both parts are finitely supported
  refine ⟨v.mapRange (fun a ↦ if a = 0 then 0 else n a) (by simp),
    v.mapRange (fun a ↦ if a = 0 then 0 else z a) (by simp), Finsupp.ext fun x ↦ ?_⟩
  by_cases hx : v x = 0
  · simp [hx]
  · simpa [hx] using hz (v x)

/-- An element of `ℤ_p[X] = X →₀ ℤ_[p]` whose `p`-fold lies in the integral lattice `ℤ[X]` lies
in `ℤ[X]` itself: if `p a = n` for an integer `n`, then `‖n‖ < 1`, so `p ∣ n` and `a = n / p`. -/
theorem mem_range_finsupp_mapRange_intCast_of_smul_mem {v : X →₀ ℤ_[p]}
    (h : (p : ℤ) • v ∈ (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℤ_[p])).range) :
    v ∈ (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℤ_[p])).range := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w.mapRange (· / (p : ℤ)) (Int.zero_ediv _), Finsupp.ext fun x ↦ ?_⟩
  have hx : (p : ℤ_[p]) * v x = w x := by
    have := DFunLike.congr_fun hw x
    simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply,
      Int.coe_castAddHom] at this
    rw [this, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_natCast]
  obtain ⟨m, hm⟩ := (PadicInt.norm_int_lt_one_iff_dvd (w x)).mp <|
    (PadicInt.norm_lt_one_iff_dvd _).mpr ⟨v x, hx.symm⟩
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, Int.coe_castAddHom, hm,
    Int.mul_ediv_cancel_left _ hp]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) ?_
  rw [hx, hm]
  push_cast
  ring

end PadicInt

section PadicSubmodule

variable {p : ℕ} [Fact p.Prime]

/-- Any `ℤ_[p]`-submodule of `Γ → T` (for a free `ℤ_[p]`-module `T`) is Hausdorff for the
maximal-ideal adic topology. -/
theorem isHausdorff_submodule_pi_of_free {Γ T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    [Module.Free ℤ_[p] T] (Z : Submodule ℤ_[p] (Γ → T)) :
    IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) Z := by
  let I : Ideal ℤ_[p] := IsLocalRing.maximalIdeal ℤ_[p]
  let e := Module.Free.chooseBasis ℤ_[p] T
  refine ⟨fun z hz ↦ Subtype.ext <| funext fun g ↦ e.ext_elem fun i ↦ ?_⟩
  simpa only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, Finsupp.zero_apply] using
    IsHausdorff.haus' (I := I) (e.repr (z.val g) i) fun n ↦ by
      rw [SModEq.zero]
      have hzn := hz n
      rw [SModEq.zero] at hzn
      let φ : Z →ₗ[ℤ_[p]] ℤ_[p] := e.coord i ∘ₗ LinearMap.proj g ∘ₗ Z.subtype
      have hmem : φ z ∈ Submodule.map φ (I ^ n • ⊤) := Submodule.mem_map_of_mem hzn
      rw [Submodule.map_smul''] at hmem
      exact Submodule.smul_mono le_rfl le_top hmem

/-- Over `ℤ_[p]`, a submodule `Z` of `Γ → T` (for a free `ℤ_[p]`-module `T` with a
compatible `R`-module structure) of finite `ℤ_[p]`-rank `m` is free and finitely generated over
`ℤ_[p]`, finitely generated over `R`, and satisfies `finrank ℤ_[p] Z = m`.

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/BlochKato.lean`
(`New.Period.crysCocycles.finite_and_finrank_eq_of_rank_eq`). -/
theorem free_finite_finrank_eq_of_rank_eq {Γ R T : Type*} [CommRing R] [Algebra ℤ_[p] R]
    [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
    [Module.Free ℤ_[p] T] (Z : Submodule R (Γ → T)) {m : ℕ}
    (h_rank : Module.rank ℤ_[p] Z = m) :
    Module.Free ℤ_[p] Z ∧ Module.Finite ℤ_[p] Z ∧ Module.Finite R Z ∧
      Module.finrank ℤ_[p] Z = m := by
  let I : Ideal ℤ_[p] := IsLocalRing.maximalIdeal ℤ_[p]
  have hI : I = Ideal.span {(0 : ℤ_[p]), (p : ℤ_[p])} := by
    rw [Ideal.span_insert_zero]
    exact PadicInt.maximalIdeal_eq_span_p
  have : IsHausdorff I Z := isHausdorff_submodule_pi_of_free (Z.restrictScalars ℤ_[p])
  have hp_ne : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp_reg : IsSMulRegular (QuotSMulTop (0 : ℤ_[p]) Z) (p : ℤ_[p]) := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h0 : (p : ℤ_[p]) • (a - b) = 0 := by
      have hsub := (Submodule.Quotient.eq _).mp hxy
      rw [← smul_sub, Submodule.mem_smul_pointwise_iff_exists] at hsub
      obtain ⟨w, -, hw⟩ := hsub
      rw [← hw, zero_smul]
    rw [sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hp_ne)]
  obtain ⟨h_free, h_fin⟩ := TauCeti.free_and_finite_of_isAdicComplete_of_rank_lt_aleph0
    (I := I) (p := (0 : ℤ_[p])) (z := (p : ℤ_[p])) hI (Or.inl rfl) hp_reg
    (h_rank.symm ▸ Cardinal.natCast_lt_aleph0)
  exact ⟨h_free, h_fin, h_fin.of_restrictScalars_finite ℤ_[p] R Z,
    Module.finrank_eq_of_rank_eq h_rank⟩

end PadicSubmodule

end TauCeti
