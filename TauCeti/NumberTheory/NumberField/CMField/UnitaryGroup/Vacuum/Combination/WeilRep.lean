/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Combination
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Neighbor.Index
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum.Torsion

/-!
# Moved translates of the vacuum as bounded combinations

Let `E` be a CM field with Weil data `W`, let `s` be signs on a finite set `n`, and let `ω_V` be the
adelic Weil representation on the space of data `𝒮(V)` (`TauCeti.WeilData.dataWeilRep`). Write
`ϱ_f` for the finite Heisenberg operators and `Δ_f(g)` for the finite multiplier of a finite point
`g` of the unitary group, and let `L(g) = [Ôⁿ : Ôⁿ ∩ g⁻¹Ôⁿ] = |Δ_f(g)|²` be its lattice index
(`TauCeti.finiteAdelicUnitaryGroup.relIndexLattice`).

A finite point moves a translate `ϱ_f(x) vac` of the vacuum to `Δ_f(g) / L(g)` times a sum of
`L(g)` translates `ϱ_f(g(x + z)) vac`, `z ∈ Ôⁿ`, each multiplied by a root of unity. If the
multiplier is written as `Δ_f(g) = c · C`, this is a combination of the vectors `C · ϱ_f(y) vac`
with coefficients `c / L(g)` up to roots of unity. The factor `C` collects the part of the
multiplier that is not integral or not bounded, so the coefficients have a denominator and a size
that depend on `c` and `L(g)` only. This is how the data of a chain of theta lifts keep
denominators prime to the modulus of a twist when they are moved by finite points.

## Main results

* `TauCeti.WeilData.inv_finMultiplier_coe_inv`: `Δ_f(g⁻¹)⁻¹ = Δ_f(g) / L(g)`.
* `TauCeti.WeilData.isBoundedCombination_dataWeilRep_ofFinite_finHeisenbergOp`: the bounded
  combination above, in the sense of `TauCeti.IsBoundedCombination`.
* `TauCeti.WeilData.IsVacuumCombination.dataWeilRep_ofFinite`: `ω_V(g)` carries vacuum
  combinations to vacuum combinations, and multiplies the size by a bound for the conjugates of
  `Δ_f(g)`.

## Provenance

Adapted from `New.Seesaw.isAdmissibleCombination_weil_vacElem` in
`src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the coefficients are integral away from
a natural number, the denominator is a natural number and the size is `1`; here they lie in any
subring of `ℂ` that contains the roots of unity, and the vacuum may be scaled.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The scalar `Δ_f(g⁻¹)⁻¹` of the Weil operator of a finite point `g` of the unitary group on the
vacuum is `Δ_f(g) / L(g)`, where `L(g) = |Δ_f(g)|²` is the lattice index of `g`. -/
theorem inv_finMultiplier_coe_inv (g : finiteAdelicUnitaryGroup E n) :
    (W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)⁻¹ =
      W.finMultiplier (g : GL n 𝔸ᶠ[E]) / finiteAdelicUnitaryGroup.relIndexLattice g := by
  have hsq : (finiteAdelicUnitaryGroup.relIndexLattice g : ℂ) =
      W.finMultiplier (g : GL n 𝔸ᶠ[E]) *
        (starRingEnd ℂ) (W.finMultiplier (g : GL n 𝔸ᶠ[E])) := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, W.norm_finMultiplier_sq_eq_relIndexLattice,
      Complex.ofReal_natCast]
  rw [W.finMultiplier_coe_inv, hsq, div_mul_cancel_left₀ (W.finMultiplier_ne_zero _)]

/-- **A moved translate of the vacuum is a bounded combination of translates.** Let `g` be a finite
point of the unitary group with multiplier `Δ_f(g) = c * C` and lattice index `L(g)`, and let `A`
contain `g(x + z)` for every `z ∈ Ôⁿ`. Let `R` be a subring of `ℂ` that contains the roots of unity.
If `d * (c / L(g)) ∈ R` and `‖τ_k c‖ ≤ B` for every automorphism `τ_k` of a family, then
`ω_V(g) ϱ_f(x) (a • vac)` is a combination of the vectors `C • ϱ_f(y) (a • vac)`, `y ∈ A`, whose
coefficients `r_y` satisfy `d * r_y ∈ R` and `∑_y ‖τ_k r_y‖ ≤ B` for every `k`. -/
theorem isBoundedCombination_dataWeilRep_ofFinite_finHeisenbergOp {κ : Type*} (τ : κ → ℂ ≃+* ℂ)
    {R : Subring ℂ} (hR : ∀ ζ : ℂ, IsOfFinOrder ζ → ζ ∈ R) (g : finiteAdelicUnitaryGroup E n)
    {x : n → 𝔸ᶠ[E]} {A : Set (n → 𝔸ᶠ[E])}
    (hA : ∀ z ∈ piIntegralAdeles (𝓞 E) E n, g • (x + z) ∈ A) (a : ℂ) {c C d : ℂ} {B : ℝ}
    (hcC : c * C = W.finMultiplier (g : GL n 𝔸ᶠ[E]))
    (hd : d * (c / finiteAdelicUnitaryGroup.relIndexLattice g) ∈ R) (hB : ∀ k, ‖τ k c‖ ≤ B) :
    IsBoundedCombination R (Complex.autSeminorm ∘ τ)
      (fun y : n → 𝔸ᶠ[E] ↦ C • W.finHeisenbergOp s y (a • W.dataVacuum s)) A d B
      (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
        (W.finHeisenbergOp s x (a • W.dataVacuum s))) := by
  have hL := finiteAdelicUnitaryGroup.relIndexLattice_ne_zero g
  have hL_eq := finiteAdelicUnitaryGroup.relIndexLattice_def g
  set L := finiteAdelicUnitaryGroup.relIndexLattice g
  set K := ((piIntegralAdeles (𝓞 E) E n).comap
    ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf
      (piIntegralAdeles (𝓞 E) E n)
  have hidx : K.index = L := by rw [hL_eq, AddSubgroup.relIndex]
  let : Fintype (piIntegralAdeles (𝓞 E) E n ⧸ K) :=
    AddSubgroup.fintypeOfIndexNeZero (hidx.trans_ne hL)
  have hcard : Fintype.card (piIntegralAdeles (𝓞 E) E n ⧸ K) = L := by
    rw [← hidx, AddSubgroup.index, Nat.card_eq_fintype_card]
  let r (q : piIntegralAdeles (𝓞 E) E n ⧸ K) : n → 𝔸ᶠ[E] := q.out
  -- `ζ q` is the root of unity in the product of the translations by `g x` and `g (r q)`
  let ζ (q : piIntegralAdeles (𝓞 E) E n ⧸ K) : ℂ :=
    (W.semichar (g • x) * W.semichar (g • r q) / W.semichar (g • x + g • r q) : Circle) *
      W.finiteDatum n (g • x) (g • r q)
  have hζ q : IsOfFinOrder (ζ q) := by
    have h : IsOfFinOrder (W.semichar (g • x) * W.semichar (g • r q) /
        W.semichar (g • x + g • r q)) := by
      rw [div_eq_mul_inv]
      exact ((W.isOfFinOrder_semichar _).mul (W.isOfFinOrder_semichar _)).mul
        (W.isOfFinOrder_semichar _).inv
    have h' := Circle.coeHom.isOfFinOrder h
    exact h'.mul (W.isOfFinOrder_finiteDatum _ _)
  have hcoeff : (W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)⁻¹ = c / L * C := by
    rw [W.inv_finMultiplier_coe_inv, div_mul_eq_mul_div, hcC]
  have hsum : W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
      (W.finHeisenbergOp s x (a • W.dataVacuum s)) =
        ∑ q, (c / L) • ζ q • C • W.finHeisenbergOp s (g • (x + r q)) (a • W.dataVacuum s) := by
    rw [W.dataWeilRep_ofFinite_finHeisenbergOp_smul_dataVacuum_eq_finsum h₄ h₇ g x a
      (r := Quotient.out) fun q ↦ Quotient.out_eq q, finsum_eq_sum_of_fintype, map_sum,
      Finset.smul_sum, hcoeff]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [W.finHeisenbergOp_finHeisenbergOp, mul_smul, smul_comm C, smul_add g x]
  have hcomb : IsBoundedCombination R (Complex.autSeminorm ∘ τ)
      (fun q ↦ ζ q • C • W.finHeisenbergOp s (g • (x + r q)) (a • W.dataVacuum s))
      (Finset.univ : Finset (piIntegralAdeles (𝓞 E) E n ⧸ K)) d B
      (∑ q, (c / L) • ζ q • C • W.finHeisenbergOp s (g • (x + r q)) (a • W.dataVacuum s)) := by
    -- there are `L` terms, all with the coefficient `c / L`
    refine .sum_smul (fun _ _ ↦ hd) fun k ↦ le_trans (le_of_eq ?_) (hB k)
    simp [hcard, mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℝ).2 hL)]
  rw [hsum]
  refine hcomb.of_eq_smul fun q _ ↦
    ⟨ζ q, hR _ (hζ q), fun k ↦ ?_, g • (x + r q), hA _ q.out.property, rfl⟩
  simpa using ((τ k : ℂ →* ℂ).isOfFinOrder (hζ q)).norm_eq_one.le

/-- **Finite points carry vacuum combinations to vacuum combinations.** If `F` is a vacuum
combination of size `B` and all conjugates of the multiplier `Δ_f(g)` have absolute value at most
`C`, then `ω_V(g) F` is a vacuum combination of size `B * C`. -/
theorem IsVacuumCombination.dataWeilRep_ofFinite {W : WeilData Φ} {c : ℂ} {B C : ℝ}
    {F : W.spaceOfData s} (hF : W.IsVacuumCombination c s B F) (g : finiteAdelicUnitaryGroup E n)
    (hC : ∀ σ : ℂ ≃+* ℂ, ‖σ (W.finMultiplier (g : GL n 𝔸ᶠ[E]))‖ ≤ C) :
    W.IsVacuumCombination c s (B * C)
      (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) F) := by
  rw [isVacuumCombination_iff_isBoundedCombination] at hF ⊢
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC (RingEquiv.refl ℂ))
  have h := (hF.map (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)).toLinearMap).subst
    (v' := fun y : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s y (W.integralVacuum c s)) (A' := Set.univ)
    (d' := 1) (B' := C) (C := B * C) (fun x _ ↦ ?_) (Subring.mem_top (1 : ℂ))
    (by rw [max_eq_left hC₀])
  · simpa using h
  · simpa [integralVacuum_def] using
      W.isBoundedCombination_dataWeilRep_ofFinite_finHeisenbergOp (s := s) h₄ h₇ id
        (fun _ _ ↦ Subring.mem_top _) g (fun z _ ↦ Set.mem_univ (g • (x + z)))
        (c ^ Fintype.card n) (mul_one _) (d := 1) (Subring.mem_top _) hC

end TauCeti.WeilData
