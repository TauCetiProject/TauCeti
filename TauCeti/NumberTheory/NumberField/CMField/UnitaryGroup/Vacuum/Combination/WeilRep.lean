/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Combination
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Neighbor.Index
public import TauCeti.NumberTheory.Padics.Complex.IntegralAway
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum.Torsion
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn.Box
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.PadicNorm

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

* `TauCeti.WeilData.isBoundedCombination_dataWeilRep_ofFinite_finHeisenbergOp_smul_dataVacuum`:
  the bounded combination above, in the sense of `TauCeti.IsBoundedCombination`.
* `TauCeti.WeilData.isBoundedCombination_dataWeilRep_ofFinite_of_mem_integralOn`: the specialization
  to `integralAway q` for a finite point `g` integral away from `q` and translates with
  `d`-bounded denominators away from `q`.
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
`TauCeti.WeilData.isBoundedCombination_dataWeilRep_ofFinite_of_mem_integralOn` is adapted from
`New.Seesaw.isAdmissibleCombination_weil_of_mem_localLevel` in
`src/New/UpperBound/Seesaw/GoodDatum.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField Matrix
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **A moved translate of the vacuum is a bounded combination of translates.** Let `g` be a finite
point of the unitary group with multiplier `Δ_f(g) = c * C` and lattice index `L(g)`, and let `A`
contain `g(x + z)` for every `z ∈ Ôⁿ`. Let `R` be a subring of `ℂ` that contains the roots of unity.
If `d * (c / L(g)) ∈ R` and `‖τ_k c‖ ≤ B` for every automorphism `τ_k` of a family, then
`ω_V(g) ϱ_f(x) (a • vac)` is a combination of the vectors `C • ϱ_f(y) (a • vac)`, `y ∈ A`, whose
coefficients `r_y` satisfy `d * r_y ∈ R` and `∑_y ‖τ_k r_y‖ ≤ B` for every `k`. -/
theorem isBoundedCombination_dataWeilRep_ofFinite_finHeisenbergOp_smul_dataVacuum {κ : Type*}
    (τ : κ → ℂ ≃+* ℂ) {R : Subring ℂ} (hR : ∀ ζ : ℂ, IsOfFinOrder ζ → ζ ∈ R)
    (g : finiteAdelicUnitaryGroup E n) {x : n → 𝔸ᶠ[E]} {A : Set (n → 𝔸ᶠ[E])}
    (hA : ∀ z ∈ piIntegralAdeles (𝓞 E) E n, g • (x + z) ∈ A) (a : ℂ) {c C d : ℂ} {B : ℝ}
    (hcC : c * C = W.finMultiplier (g : GL n 𝔸ᶠ[E]))
    (hd : d * (c / finiteAdelicUnitaryGroup.relIndexLattice g) ∈ R) (hB : ∀ k, ‖τ k c‖ ≤ B) :
    IsBoundedCombination R (Complex.autSeminorm ∘ τ)
      (fun y : n → 𝔸ᶠ[E] ↦ C • W.finHeisenbergOp s y (a • W.dataVacuum s)) A d B
      (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
        (W.finHeisenbergOp s x (a • W.dataVacuum s))) := by
  have hL := finiteAdelicUnitaryGroup.relIndexLattice_ne_zero g
  have hcard := finiteAdelicUnitaryGroup.natCard_quotient_comap_addSubgroupOf_eq_relIndexLattice g
  set L := finiteAdelicUnitaryGroup.relIndexLattice g
  set K := ((piIntegralAdeles (𝓞 E) E n).comap
    ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf
      (piIntegralAdeles (𝓞 E) E n)
  let := Fintype.ofFinite (piIntegralAdeles (𝓞 E) E n ⧸ K)
  let r (q : piIntegralAdeles (𝓞 E) E n ⧸ K) : n → 𝔸ᶠ[E] := q.out
  -- `ζ q` is the root of unity in the product of the translations by `g x` and `g (r q)`
  let ζ (q : piIntegralAdeles (𝓞 E) E n ⧸ K) : ℂ :=
    (W.semichar (g • x) * W.semichar (g • r q) / W.semichar (g • x + g • r q) : Circle) *
      W.finiteDatum n (g • x) (g • r q)
  have hζ q : IsOfFinOrder (ζ q) := W.isOfFinOrder_finHeisenbergOp_scalar _ _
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
    simp [Nat.card_eq_fintype_card.symm.trans hcard,
      mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℝ).2 hL)]
  rw [hsum]
  refine hcomb.of_eq_smul fun q _ ↦
    ⟨ζ q, hR _ (hζ q), fun k ↦ ?_, g • (x + r q), hA _ q.out.property, rfl⟩
  simpa using ((τ k : ℂ →* ℂ).isOfFinOrder (hζ q)).norm_eq_one.le

/-- Let `g` and `d • x` be integral away from `q`, and let `z ∈ Ôⁿ`. Then `g (x + z)` is congruent
modulo `Ôⁿ` to a vector `y` with `d • y` integral away from `q`: only the components of `z` above
`q` matter modulo `g⁻¹ Ôⁿ`, so the other ones may be replaced by `0`. -/
private theorem exists_mem_piIntegralAdeles_forall_mul_smul_add_mem {q : ℕ}
    {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E n {w | (q : 𝓞 E) ∉ w.asIdeal})
    {d : 𝔸ᶠ[E]} {x z : n → 𝔸ᶠ[E]}
    (hx : ∀ i, d * x i ∈ sIntegralAdeles (𝓞 E) E {w | (q : 𝓞 E) ∈ w.asIdeal})
    (hz : z ∈ piIntegralAdeles (𝓞 E) E n) :
    ∃ w ∈ piIntegralAdeles (𝓞 E) E n,
      ∀ i, d * (g • (x + z) + w) i ∈ sIntegralAdeles (𝓞 E) E {w | (q : 𝓞 E) ∈ w.asIdeal} := by
  obtain ⟨k, hk, hmove⟩ :=
    finiteAdelicUnitaryGroup.exists_mem_smul_projectPlaces_eq_of_mem_integralOn hg
  set S : Set (HeightOneSpectrum (𝓞 E)) := {w | (q : 𝓞 E) ∉ w.asIdeal}
  set T := S ∪ conjPlace ⁻¹' S
  rw [← finiteAdelicUnitaryGroup.integralOn_univ] at hk
  have hw : g • projectPlaces T z ∈ piIntegralAdeles (𝓞 E) E n := by
    rw [← mem_integralBox_univ, hmove, projectPlaces_mem_integralBox_iff_mem_integralBox_inter,
      finiteAdelicUnitaryGroup.smul_mem_integralBox_iff_of_mem_integralOn
        (finiteAdelicUnitaryGroup.integralOn_antitone (Set.subset_univ _) hk),
      mem_integralBox_iff_forall_mem]
    exact fun i v _ ↦ mem_integralAdeles.1 (mem_piIntegralAdeles.1 hz i) v
  refine ⟨-(g • projectPlaces T z), neg_mem hw, ?_⟩
  have hmem : d • (g • (x + z) + -(g • projectPlaces T z)) ∈ integralBox S := by
    rw [← sub_eq_add_neg, ← smul_sub, smul_comm d g,
      finiteAdelicUnitaryGroup.smul_mem_integralBox_iff_of_mem_integralOn hg,
      mem_integralBox_iff_forall_mem]
    intro i v hv
    have hvT : v ∈ T := Or.inl hv
    have h := mem_sIntegralAdeles.1 (hx i) v hv
    simpa [hvT, mul_add, mul_sub] using h
  exact fun i ↦ mem_sIntegralAdeles.2 fun v hv ↦ (mem_integralBox_iff_forall_mem _ _).1 hmem i v hv

/-- **A translate of the vacuum moved by a finite point integral away from `q`.** Let `g` be a
finite point of the unitary group integral at all places not dividing `q`, and let `d • x` be
integral away from `q`. Then `ω_V(1, g) ϱ_f(x)(a • vac)` is a bounded combination in
`integralAway q`, with denominator `1` and size `1` (under any family of automorphisms `τ` when
`q = 1`), of the translates `ϱ_f(y)(a • vac)` with `d • y` integral away from `q`. -/
theorem isBoundedCombination_dataWeilRep_ofFinite_of_mem_integralOn {κ : Type*} (τ : κ → ℂ ≃+* ℂ)
    {q : ℕ} (hκ : κ → q = 1) {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.integralOn E n {w | (q : 𝓞 E) ∉ w.asIdeal})
    {d : 𝔸ᶠ[E]} {x : n → 𝔸ᶠ[E]}
    (hx : ∀ i, d * x i ∈ sIntegralAdeles (𝓞 E) E {w | (q : 𝓞 E) ∈ w.asIdeal}) (a : ℂ) :
    IsBoundedCombination (integralAway q) (Complex.autSeminorm ∘ τ)
      (fun y : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s y (a • W.dataVacuum s))
      {y | ∀ i, d * y i ∈ sIntegralAdeles (𝓞 E) E {w | (q : 𝓞 E) ∈ w.asIdeal}} 1 1
      (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
        (W.finHeisenbergOp s x (a • W.dataVacuum s))) := by
  have hden : (1 : ℂ) * (W.finMultiplier (g : GL n 𝔸ᶠ[E]) /
      finiteAdelicUnitaryGroup.relIndexLattice g) ∈ integralAway q := by
    rw [one_mul, ← W.inv_finMultiplier_coe_inv, mem_integralAway_iff]
    intro l _ hl ι
    have hginv : g⁻¹ ∈ finiteAdelicUnitaryGroup.integralOn E n {w | (l : 𝓞 E) ∈ w.asIdeal} :=
      finiteAdelicUnitaryGroup.integralOn_le_integralOn_of_coprime hl (inv_mem hg)
    have hnorm : ‖ι (W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)‖ = 1 :=
      W.norm_map_finMultiplier_eq_one l ι fun w hw i j ↦
        finiteAdelicUnitaryGroup.entry_mem_adicCompletionIntegers_of_mem_integralOn hginv hw i j
    rw [map_inv₀, norm_inv, hnorm, inv_one]
  have hB : ∀ i : κ, ‖τ i (W.finMultiplier (g : GL n 𝔸ᶠ[E]))‖ ≤ 1 := by
    intro i
    have hq1 : q = 1 := hκ i
    have hg_int : g ∈ integralAdelicUnitaryGroup E n := by
      rw [← finiteAdelicUnitaryGroup.integralOn_univ]
      have huniv : ({w : HeightOneSpectrum (𝓞 E) | (q : 𝓞 E) ∉ w.asIdeal} : Set _) = Set.univ :=
        Set.eq_univ_of_forall fun w ↦ by simpa [hq1] using w.isPrime.one_notMem
      rwa [huniv] at hg
    rw [W.finMultiplier_eq_one_of_mem hg_int, map_one, norm_one]
  have hcomb := W.isBoundedCombination_dataWeilRep_ofFinite_finHeisenbergOp_smul_dataVacuum
    (s := s) h₄ h₇ τ (fun _ hζ ↦ mem_integralAway_of_isOfFinOrder hζ) g (x := x)
    (fun z hz ↦ Set.mem_image_of_mem (fun z ↦ g • (x + z)) hz) a (mul_one _) hden hB
  refine hcomb.of_eq_smul ?_
  rintro _ ⟨z, hz, rfl⟩
  -- the translate by `g (x + z)` is a root of unity times one with the required denominators
  obtain ⟨w, hw, hy⟩ := exists_mem_piIntegralAdeles_forall_mul_smul_add_mem hg hx hz
  have hζ := W.isOfFinOrder_finHeisenbergOp_scalar (g • (x + z)) w
  refine ⟨_, mem_integralAway_of_isOfFinOrder hζ, fun i ↦ ?_, _, hy, ?_⟩
  · simpa using ((τ i : ℂ →* ℂ).isOfFinOrder hζ).norm_eq_one.le
  · rw [one_smul, (W.finHeisenbergOp s _).map_smul a, (W.finHeisenbergOp s _).map_smul a,
      W.finHeisenbergOp_dataVacuum_eq_smul_add s _ hw, smul_comm a]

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
      W.isBoundedCombination_dataWeilRep_ofFinite_finHeisenbergOp_smul_dataVacuum (s := s) h₄ h₇ id
        (fun _ _ ↦ Subring.mem_top _) g (fun z _ ↦ Set.mem_univ (g • (x + z)))
        (c ^ Fintype.card n) (mul_one _) (d := 1) (Subring.mem_top _) hC

end TauCeti.WeilData
