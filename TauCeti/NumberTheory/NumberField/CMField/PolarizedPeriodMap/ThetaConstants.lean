/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.GoodReduction
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.RiemannRelation

/-!
# Theta constants of largest valuation

Let `x` be a theta torus for PEL data `D` (`TauCeti.PolarizedPeriodMap.IsThetaTorus`), with period
lattice `Λ_0`, level `r` (`TauCeti.PELData.paddedNorm`, `r ≥ 3`), `T = D.dualTorsion`, and let `ϑ`
be a nonzero theta function of `(B, χ_D)` for `Λ_Λ`, with theta coordinates `θ_t`, `t ∈ T`
(`TauCeti.PolarizedPeriodMap.thetaCoord`). Let `v` be a valuation of `ℂ` at which `(B, χ_D)` for
`Λ_0` has good reduction with level `r` (`TauCeti.AppellHumbertData.HasGoodReduction`), with
`v (#T) = 1`. For every `s ∈ T` there is `u ∈ T` such that `θ_u (0)`, `θ_{-u} (0)` and
`θ_{s - u} (0)` have the largest valuation among the theta constants `θ_t (0)`
(`TauCeti.PolarizedPeriodMap.IsThetaTorus.exists_forall_valuation_thetaCoord_zero_le`). So `s` is
the sum `u + (s - u)` and the difference `(s - u) - (-u)` of indices of largest theta constants.

Let `θ_o (0)` have the largest valuation `top` and let `u` maximise
`min (v θ_{s - t} (0)) (v θ_{-t} (0))`, with maximum `best`; the symmetry `θ_t (-z) = ε θ_{-t} (z)`
gives `v θ_u (0) = v θ_{-u} (0)`, so it suffices that `top ≤ best`. Riemann's theta relation
(`TauCeti.PolarizedPeriodMap.IsThetaTorus.sqrt_relIndex_mul_finsum_thetaProduct_mul_thetaProduct`)
for the products `θ_{r o - s} θ_s θ_0 ^ (r - 2)` and `θ_o ^ r` expresses
`#T θ_o (0) ^ r θ_{r o - s} (z) θ_s (z) θ_0 (z) ^ (r - 2)` as a sum of products of
`θ_{o - t} (z) ^ r` with theta constants, each at most `best top ^ (r - 1)` by the ultrametric
inequality. At torsion points `z` this bounds `top` times the product of the sizes of the three
factors by `best ρ ^ r`, `ρ` the common theta norm of the `θ_t`, and the theta norm is
multiplicative under good reduction, so the supremum of that product is `ρ ^ r`.

## Main declarations

* `TauCeti.AppellHumbertData.valuation_apply_eq_mul_thetaSize`: `v (f z)` is
  `v (exp (B (z, z) / 2))` times the size of `f` at `z`.
* `TauCeti.AppellHumbertData.HasGoodReduction.prod_thetaSize`: under good reduction, a product of
  sizes of theta functions is a size, with the product of the suprema as supremum.
* `TauCeti.PolarizedPeriodMap.IsThetaTorus.exists_forall_valuation_thetaCoord_zero_le`: the theta
  constants of largest valuation.

## Provenance

Adapted from `New.ThetaTori.ThetaTorus.exists_forall_valuation_thetaCoord_zero_le` and the private
`New.ThetaTori.ThetaTorus.valuation_thetaCoord_le_of_le_inf`,
`New.ThetaTori.ThetaTorus.valuation_card_mul_thetaCoord_le` and
`New.ThetaTori.ThetaTorus.mul_sizeAt_le_inf_mul_thetaNorm_pow` in
`src/Lib/Shimura/ThetaNormality/RiemannRelation.lean` of leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (lineage: grh-lean, https://github.com/lsernau/grh-lean, commit `72fead1`,
Apache 2.0, Copyright 2026 Anthropic, PBC). Here `ϑ` is any nonzero theta function for `Λ_Λ`,
and the multiplicativity is applied to products of sizes over a finite index set.
-/

public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped NNReal NumberField.AdeleRing

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  {v : Valuation ℂ ℝ≥0}

/-- The valuation of `f (z)` at a torsion point `z` is `v (exp (B (z, z) / 2))` times the size of
`f` at `z`. -/
theorem valuation_apply_eq_mul_thetaSize (B : V →L[ℝ] V →L[ℂ] ℂ) (f : V → ℂ)
    (z : L.torsionPoints) :
    v (f z) = v (exp (B z z / 2)) * thetaSize L v B f z := by
  rw [thetaSize_apply, map_mul, ← mul_assoc, ← map_mul, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, map_one, one_mul]

variable [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]

/-- **Products of sizes under good reduction.** If `D` has good reduction at `v`, the product of
the sizes of theta functions `f_i` of `D`, `i ∈ s`, `s` nonempty, is a size of some degree, and
its supremum is the product of the suprema. -/
theorem HasGoodReduction.prod_thetaSize {D : AppellHumbertData L} {r : ℕ}
    (hG : D.HasGoodReduction v r) {ι : Type*} {f : ι → V → ℂ} (hf : ∀ i, f i ∈ D.thetaSpace)
    {s : Finset ι} (hs : s.Nonempty) :
    ∃ C, (fun z ↦ ∏ i ∈ s, thetaSize L v D.form (f i) z) ∈ thetaSizes L v C ∧
      ⨆ z, ∏ i ∈ s, thetaSize L v D.form (f i) z = ∏ i ∈ s, ⨆ z, thetaSize L v D.form (f i) z := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨D.form, by simpa using thetaSize_mem_thetaSizes hG.toIsAmpleType (hf a), by simp⟩
  | cons a s ha _ ih =>
    obtain ⟨C, hC, hsup⟩ := ih
    have hφ := thetaSize_mem_thetaSizes (v := v) hG.toIsAmpleType (hf a)
    have hmem := mul_shift_mem_thetaSizes hφ hC 0
    simp only [add_zero] at hmem
    refine ⟨D.form + C, by simpa only [Finset.prod_cons] using hmem, ?_⟩
    simp only [Finset.prod_cons]
    rw [← hsup]
    exact hasMultiplicativeThetaNorm_iff.mp hG.hasMultiplicativeThetaNorm hφ hC
      (bddAbove_of_mem_thetaSizes hφ) (bddAbove_of_mem_thetaSizes hC)

end TauCeti.AppellHumbertData

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {x : PolarizedPeriodMap D g ℓ V} {v : Valuation ℂ ℝ≥0} {ϑ : V → ℂ}

/-- The indices `(r o - s, s, 0, …, 0)` of the theta product in the proof of
`TauCeti.PolarizedPeriodMap.IsThetaTorus.exists_forall_valuation_thetaCoord_zero_le`. -/
private def tripleIndex (o s : D.dualTorsion) (k : ℕ) : Fin 2 ⊕ Fin (k + 1) → D.dualTorsion :=
  Sum.elim ![D.paddedNorm • o - s, s] 0

/-- The theta constants in a summand of Riemann's relation: if `θ_o (0)` has the largest
valuation and `u` maximises `min (v θ_{s - t} (0)) (v θ_{-t} (0))`, then
`v (θ_{t + r o - s} (0) θ_{t + s} (0) θ_t (0) ^ (k + 1))` is at most
`min (v θ_{s - u} (0)) (v θ_{-u} (0)) v (θ_o (0)) ^ (k + 2)`. -/
private theorem valuation_prod_thetaCoord_tripleIndex_le {k : ℕ} {o s u : D.dualTorsion}
    (ho : ∀ t, v (x.thetaCoord ϑ t 0) ≤ v (x.thetaCoord ϑ o 0))
    (hu : ∀ t, min (v (x.thetaCoord ϑ (s - t) 0)) (v (x.thetaCoord ϑ (-t) 0)) ≤
      min (v (x.thetaCoord ϑ (s - u) 0)) (v (x.thetaCoord ϑ (-u) 0))) (t : D.dualTorsion) :
    v (∏ i, x.thetaCoord ϑ (t + tripleIndex o s k i) 0) ≤
      min (v (x.thetaCoord ϑ (s - u) 0)) (v (x.thetaCoord ϑ (-u) 0)) *
        v (x.thetaCoord ϑ o 0) ^ (k + 2) := by
  set θ := x.thetaCoord ϑ
  set top := v (θ o 0)
  set best := min (v (θ (s - u) 0)) (v (θ (-u) 0))
  simp only [Fintype.prod_sum_type, Fin.prod_univ_two, tripleIndex, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, add_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, map_mul, map_pow]
  have hpair : v (θ (t + s) 0) * v (θ t 0) ≤ best * top := by
    have h := hu (-t)
    rw [sub_neg_eq_add, neg_neg, add_comm s t] at h
    rw [← min_mul_max]
    exact mul_le_mul' h (max_le (ho _) (ho _))
  calc v (θ (t + (D.paddedNorm • o - s)) 0) * v (θ (t + s) 0) * v (θ t 0) ^ (k + 1)
      = v (θ (t + (D.paddedNorm • o - s)) 0) * (v (θ (t + s) 0) * v (θ t 0)) *
        v (θ t 0) ^ k := by ring
    _ ≤ top * (best * top) * top ^ k := by
      gcongr
      · exact ho _
      · exact ho _
    _ = best * top ^ (k + 2) := by ring

/-- **The bound from Riemann's relation.** Let `r = k + 3`, `v (#T) = 1`, let `θ_o (0)` have the
largest valuation among the theta constants, `u` maximise `min (v θ_{s - t} (0)) (v θ_{-t} (0))`,
and `v (θ_t (z)) ≤ C` for all `t`. Then `v (θ_o (0)) v (θ_{r o - s} (z) θ_s (z) θ_0 (z) ^ (k + 1))`
is at most `min (v θ_{s - u} (0)) (v θ_{-u} (0)) C ^ r`. -/
private theorem valuation_mul_prod_thetaCoord_le (hx : x.IsThetaTorus)
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.rTorsion)
      (x.latticeOver_mono D.rTorsion_le_lagrangian)).thetaSpace)
    (hv : v (Nat.card D.dualTorsion) = 1) {k : ℕ} (hk : D.paddedNorm = k + 3)
    {o s u : D.dualTorsion} (ho : ∀ t, v (x.thetaCoord ϑ t 0) ≤ v (x.thetaCoord ϑ o 0))
    (hu : ∀ t, min (v (x.thetaCoord ϑ (s - t) 0)) (v (x.thetaCoord ϑ (-t) 0)) ≤
      min (v (x.thetaCoord ϑ (s - u) 0)) (v (x.thetaCoord ϑ (-u) 0)))
    {z : V} {C : ℝ≥0} (hz : ∀ t, v (x.thetaCoord ϑ t z) ≤ C) :
    v (x.thetaCoord ϑ o 0) * v (∏ i, x.thetaCoord ϑ (tripleIndex o s k i) z) ≤
      min (v (x.thetaCoord ϑ (s - u) 0)) (v (x.thetaCoord ϑ (-u) 0)) * C ^ D.paddedNorm := by
  have := Fintype.ofFinite D.dualTorsion
  set θ := x.thetaCoord ϑ
  set top := v (θ o 0)
  set best := min (v (θ (s - u) 0)) (v (θ (-u) 0))
  have hcard : Fintype.card (Fin 2 ⊕ Fin (k + 1)) = D.paddedNorm := by simp [hk]; omega
  have hP (μ : Fin 2 ⊕ Fin (k + 1) → D.dualTorsion) (w : V) :
      x.thetaProduct ϑ 1 0 μ 0 w = ∏ i, θ (μ i) w := by
    simp [thetaProduct_def, θ]
  have ha : ∑ i : Fin 2 ⊕ Fin (k + 1), IsCMField.ringOfIntegersComplexConj E
      ((1 : Fin 2 ⊕ Fin (k + 1) → 𝓞 E) i) * (1 : Fin 2 ⊕ Fin (k + 1) → 𝓞 E) i =
        D.paddedNorm := by
    simp [hcard]
  have ht : ∑ i : Fin 2 ⊕ Fin (k + 1), IsCMField.ringOfIntegersComplexConj E
      ((1 : Fin 2 ⊕ Fin (k + 1) → 𝓞 E) i) •
        ((tripleIndex o s k i : D.dualTorsion) : n → AdeleQuotient (𝓞 E) E) =
          ((D.paddedNorm • o : D.dualTorsion) : n → AdeleQuotient (𝓞 E) E) := by
    simp [tripleIndex, Fintype.sum_sum_type, Fin.sum_univ_two]
  have ht' : ∑ i : Fin 2 ⊕ Fin (k + 1), IsCMField.ringOfIntegersComplexConj E
      ((1 : Fin 2 ⊕ Fin (k + 1) → 𝓞 E) i) •
        ((Function.const _ o i : D.dualTorsion) : n → AdeleQuotient (𝓞 E) E) =
          ((D.paddedNorm • o : D.dualTorsion) : n → AdeleQuotient (𝓞 E) E) := by
    simp [hcard]
  have hrel := hx.sqrt_relIndex_mul_finsum_thetaProduct_mul_thetaProduct (a := 1) (b := 0) (a' := 1)
    (b' := 0) hϑ hϑ ha (by simp) ha (by simp) ht ht' 0 0 z 0
  simp only [hP, finsum_eq_sum_of_fintype, Pi.one_apply, one_smul, Function.const_apply,
    Finset.prod_const, Finset.card_univ, hcard] at hrel
  have hnat (m : ℕ) : v (m : ℂ) ≤ 1 := by
    simpa using (Valuation.valuationSubring.integers v).map_le_one (m : v.valuationSubring)
  have hterm (t : D.dualTorsion) : v (θ (-t + o) z ^ D.paddedNorm *
      ∏ i, θ (t + tripleIndex o s k i) 0) ≤ C ^ D.paddedNorm * (best * top ^ (k + 2)) := by
    rw [map_mul, map_pow]
    exact mul_le_mul' (pow_le_pow_left₀ (by positivity) (hz _) _)
      (valuation_prod_thetaCoord_tripleIndex_le ho hu t)
  have hle : top ^ (k + 3) * v (∏ i, θ (tripleIndex o s k i) z) ≤
      top ^ (k + 2) * (best * C ^ D.paddedNorm) := by
    have h := congrArg v hrel
    rw [map_mul, map_mul, map_mul, hv, one_mul, map_pow] at h
    calc top ^ (k + 3) * v (∏ i, θ (tripleIndex o s k i) z)
        = v (∏ i, θ (tripleIndex o s k i) z) * top ^ D.paddedNorm := by rw [hk, mul_comm]
      _ = _ := h.symm
      _ ≤ 1 * (C ^ D.paddedNorm * (best * top ^ (k + 2))) :=
        mul_le_mul' (hnat _) (v.map_sum_le fun t _ ↦ hterm t)
      _ = top ^ (k + 2) * (best * C ^ D.paddedNorm) := by ring
  rcases eq_or_ne top 0 with h0 | h0
  · simp [h0]
  · refine le_of_mul_le_mul_left ?_ (pow_pos (pos_iff_ne_zero.mpr h0) (k + 2))
    calc top ^ (k + 2) * (top * v (∏ i, θ (tripleIndex o s k i) z))
        = top ^ (k + 3) * v (∏ i, θ (tripleIndex o s k i) z) := by ring
      _ ≤ _ := hle

variable [FiniteDimensional ℂ V] [DiscreteTopology x.periodLattice]
  [IsZLattice ℝ x.periodLattice]

/-- Under good reduction, the sizes of the theta coordinates `θ_t` of a nonzero theta function
`ϑ` for `Λ_0` are sizes of degree `B`, and all have the same positive supremum. -/
private theorem iSup_thetaSize_thetaCoord
    (hG : (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).HasGoodReduction v
      D.paddedNorm)
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    (hϑ0 : ϑ ≠ 0) :
    (∀ t, AppellHumbertData.thetaSize x.periodLattice v x.form (x.thetaCoord ϑ t) ∈
      AppellHumbertData.thetaSizes x.periodLattice v x.form) ∧
    (∀ t, ⨆ z, AppellHumbertData.thetaSize x.periodLattice v x.form (x.thetaCoord ϑ t) z =
      ⨆ z, AppellHumbertData.thetaSize x.periodLattice v x.form (x.thetaCoord ϑ 0) z) ∧
    0 < ⨆ z, AppellHumbertData.thetaSize x.periodLattice v x.form (x.thetaCoord ϑ 0) z := by
  have hθ (t : D.dualTorsion) := thetaCoord_mem_thetaSpace hϑ t
  have hform : (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).form = x.form :=
    form_appellHumbertData _
  have hnorm (t : D.dualTorsion) : AppellHumbertData.thetaNorm x.periodLattice v x.form
      (x.thetaCoord ϑ t) =
        ↑(⨆ z, AppellHumbertData.thetaSize x.periodLattice v x.form (x.thetaCoord ϑ 0) z) := by
    rw [thetaNorm_thetaCoord, ← thetaNorm_thetaCoord x v ϑ 0, ← hform,
      hG.toIsAmpleType.thetaNorm_eq_coe_iSup (hθ 0), hform]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · have h := AppellHumbertData.thetaSize_mem_thetaSizes (v := v) hG.toIsAmpleType (hθ t)
    rwa [hform] at h
  · have h := hnorm t
    rw [← hform, hG.toIsAmpleType.thetaNorm_eq_coe_iSup (hθ t), hform] at h
    exact_mod_cast h
  · have h := AppellHumbertData.thetaNorm_pos (L := x.periodLattice) (v := v) (B := x.form)
      (AppellHumbertData.differentiable_of_mem_thetaSpace (hθ 0)).continuous
      (thetaCoord_ne_zero hϑ0 0)
    rw [hnorm] at h
    exact_mod_cast h

/-- **The largest theta constant is at most the best minimum.** Under good reduction with
`v (#T) = 1`, if `θ_o (0)` has the largest valuation among the theta constants and `u` maximises
`min (v θ_{s - t} (0)) (v θ_{-t} (0))`, then `v (θ_o (0)) ≤ min (v θ_{s - u} (0)) (v θ_{-u} (0))`:
by the bound from Riemann's relation, `v (θ_o (0)) Φ ≤ min (…) ρ ^ r` for the product `Φ` of the
sizes of `θ_{r o - s}`, `θ_s` and `θ_0 ^ (k + 1)`, whose supremum is `ρ ^ r` as the theta norm is
multiplicative. -/
private theorem valuation_thetaCoord_le_min (hx : x.IsThetaTorus)
    (hG : (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).HasGoodReduction v
      D.paddedNorm)
    (hv : v (Nat.card D.dualTorsion) = 1)
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    (hϑ0 : ϑ ≠ 0) {o s u : D.dualTorsion}
    (ho : ∀ t, v (x.thetaCoord ϑ t 0) ≤ v (x.thetaCoord ϑ o 0))
    (hu : ∀ t, min (v (x.thetaCoord ϑ (s - t) 0)) (v (x.thetaCoord ϑ (-t) 0)) ≤
      min (v (x.thetaCoord ϑ (s - u) 0)) (v (x.thetaCoord ϑ (-u) 0))) :
    v (x.thetaCoord ϑ o 0) ≤ min (v (x.thetaCoord ϑ (s - u) 0)) (v (x.thetaCoord ϑ (-u) 0)) := by
  obtain ⟨k, hk⟩ : ∃ k, D.paddedNorm = k + 3 :=
    ⟨D.paddedNorm - 3, by have := D.three_le_paddedNorm; omega⟩
  have hϑ₀ := x.thetaSpace_appellHumbertData_le le_rfl (x.latticeOver_mono bot_le) hϑ
  have hϑr := x.thetaSpace_appellHumbertData_le le_rfl
    (x.latticeOver_mono D.rTorsion_le_lagrangian) hϑ
  obtain ⟨hmem, hsup, hρ⟩ := iSup_thetaSize_thetaCoord hG hϑ₀ hϑ0
  set φ : D.dualTorsion → x.periodLattice.torsionPoints → ℝ≥0 := fun t ↦
    AppellHumbertData.thetaSize x.periodLattice v x.form (x.thetaCoord ϑ t)
  set ρ : ℝ≥0 := ⨆ z, φ 0 z
  have hcard : Fintype.card (Fin 2 ⊕ Fin (k + 1)) = D.paddedNorm := by simp [hk]; omega
  have hle (t : D.dualTorsion) (z : x.periodLattice.torsionPoints) : φ t z ≤ ρ :=
    hsup t ▸ AppellHumbertData.le_iSup_of_mem_thetaSizes (hmem t) z
  obtain ⟨C, -, hprod⟩ := hG.prod_thetaSize
    (fun i ↦ thetaCoord_mem_thetaSpace hϑ₀ (tripleIndex o s k i)) Finset.univ_nonempty
  rw [form_appellHumbertData] at hprod
  have hΦ : ⨆ z, ∏ i, φ (tripleIndex o s k i) z = ρ ^ D.paddedNorm := by
    rw [hprod]
    exact (Finset.prod_congr rfl fun i _ ↦ hsup (tripleIndex o s k i)).trans (by simp [hcard])
  have hpt (z : x.periodLattice.torsionPoints) :
      v (x.thetaCoord ϑ o 0) * ∏ i, φ (tripleIndex o s k i) z ≤
        min (v (x.thetaCoord ϑ (s - u) 0)) (v (x.thetaCoord ϑ (-u) 0)) * ρ ^ D.paddedNorm := by
    set e := v (exp (x.form z z / 2))
    have he : 0 < e := v.pos_iff.mpr (exp_ne_zero _)
    have hval (t : D.dualTorsion) : v (x.thetaCoord ϑ t z) = e * φ t z :=
      AppellHumbertData.valuation_apply_eq_mul_thetaSize _ _ z
    have h := valuation_mul_prod_thetaCoord_le hx hϑr hv hk ho hu (z := z) (C := e * ρ)
      (fun t ↦ by rw [hval]; exact mul_le_mul' le_rfl (hle t z))
    simp only [map_prod, hval, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      hcard, mul_pow] at h
    refine le_of_mul_le_mul_left ?_ (pow_pos he D.paddedNorm)
    calc e ^ D.paddedNorm * (v (x.thetaCoord ϑ o 0) * ∏ i, φ (tripleIndex o s k i) z)
        = v (x.thetaCoord ϑ o 0) * (e ^ D.paddedNorm * ∏ i, φ (tripleIndex o s k i) z) := by
          ring
      _ ≤ _ := h
      _ = _ := by ring
  have h := ciSup_le hpt
  rw [← NNReal.mul_iSup, hΦ] at h
  exact le_of_mul_le_mul_right h (pow_pos hρ _)

omit [FiniteDimensional ℂ V] [DiscreteTopology x.periodLattice]
  [IsZLattice ℝ x.periodLattice] in
/-- **Theta constants of largest valuation.** Let `x` be a theta torus, `ϑ ≠ 0` a theta function
of `(B, χ_D)` for `Λ_Λ` with theta coordinates `θ_t`, and `v` a valuation of `ℂ` at which
`(B, χ_D)` for `Λ_0` has good reduction with level `r`, with `v (#T) = 1`. Then for every `s ∈ T`
there is `u ∈ T` such that `θ_u (0)`, `θ_{-u} (0)` and `θ_{s - u} (0)` have the largest valuation
among the `θ_t (0)`. -/
theorem IsThetaTorus.exists_forall_valuation_thetaCoord_zero_le (hx : x.IsThetaTorus)
    (hG : (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).HasGoodReduction v
      D.paddedNorm)
    (hv : v (Nat.card D.dualTorsion) = 1)
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    (hϑ0 : ϑ ≠ 0) (s : D.dualTorsion) :
    ∃ u : D.dualTorsion, ∀ t, v (x.thetaCoord ϑ t 0) ≤ v (x.thetaCoord ϑ u 0) ∧
      v (x.thetaCoord ϑ t 0) ≤ v (x.thetaCoord ϑ (-u) 0) ∧
      v (x.thetaCoord ϑ t 0) ≤ v (x.thetaCoord ϑ (s - u) 0) := by
  have := Fintype.ofFinite D.dualTorsion
  have := x.finiteDimensional
  have := x.discreteTopology_latticeOver bot_le
  have := x.isZLattice_latticeOver bot_le
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ
    (fun t ↦ v (x.thetaCoord ϑ t 0)) Finset.univ_nonempty
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ
    (fun t ↦ min (v (x.thetaCoord ϑ (s - t) 0)) (v (x.thetaCoord ϑ (-t) 0))) Finset.univ_nonempty
  suffices h_best : v (x.thetaCoord ϑ o 0) ≤
      min (v (x.thetaCoord ϑ (s - u) 0)) (v (x.thetaCoord ϑ (-u) 0)) by
    obtain ⟨ε, hε, hεθ⟩ := x.exists_sq_eq_one_and_forall_thetaCoord_apply_neg
    have hvε : v ε = 1 := v.map_eq_one_of_pow_eq_one two_ne_zero hε
    have h_symm : v (x.thetaCoord ϑ u 0) = v (x.thetaCoord ϑ (-u) 0) := by
      have h := hεθ ϑ hϑ u 0
      rw [neg_zero] at h
      rw [h, map_mul, hvε, one_mul]
    have hle (t : D.dualTorsion) := (ho t (Finset.mem_univ _)).trans h_best
    exact ⟨u, fun t ↦ ⟨h_symm ▸ (hle t).trans inf_le_right, (hle t).trans inf_le_right,
      (hle t).trans inf_le_left⟩⟩
  exact valuation_thetaCoord_le_min hx hG hv hϑ hϑ0 (fun t ↦ ho t (Finset.mem_univ _))
    fun t ↦ hu t (Finset.mem_univ _)

end TauCeti.PolarizedPeriodMap
