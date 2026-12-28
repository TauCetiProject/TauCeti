/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.NumberTheory.Padics.Complex.TateTwist
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Galois invariants of de Rham-type discrete valuation rings

Let `p` be a prime and `Γ` a group with a homomorphism `j : Γ →* Gal(PadicAlgCl p / ℚ_p)`. Let `R`
be a discrete valuation ring with fraction field `K`, a `Γ`-action compatible with `algebraMap R K`,
a `Γ`-equivariant residue map `θ : R →+* ℂ_p`, a section `ι : PadicAlgCl p →+* R` of `θ` over
`PadicAlgCl p ⊆ ℂ_p`, and a uniformizer `t` with `g • t = ι (χ(j g)) * t` (as in `B_dR⁺ ⊂ B_dR`).

Suppose first only that Tate's vanishing holds for `Γ`: no nonzero element of `ℂ_p` is `Γ`-invariant
in a nonzero Tate twist. Then `θ` is injective on the `Γ`-invariants of `R`. If they, or a subset
`F` of them, map onto the `Γ`-invariants of `ℂ_p`, then any `x ∈ K` with `g • x - x ∈ S` for an
`R`-submodule `S ≤ K` satisfies `x - a ∈ S` for some `a ∈ F`.

If `j` has open image (`Set.range j ∈ 𝓝 1`), then Tate's vanishing holds. If moreover `ι` is
`Γ`-equivariant, one can take for `F` the image under `ι` of `K_Γ = IntermediateField.fixedField
j.range`. Taking `S = ⊥`, the `Γ`-invariants of `K` are then precisely the image of `K_Γ`.

## Main definitions

* `TauCeti.PadicComplex.cyclotomicUnit`: the value at `σ` of the cyclotomic character, as a unit
  of a ring `R` receiving a homomorphism from `PadicAlgCl p`.

## Main results

The value of the cyclotomic character at `σ`, mapped to `R` by a section of `θ : R →+* ℂ_p`,
reduces to the Tate twist `twist 1 σ` (`TauCeti.PadicComplex.map_cyclotomicCharacter`).

Of the remaining results, the first four assume Tate's vanishing for `Γ`, the others that `j` has
open image.

* `TauCeti.PadicComplex.map_eq_zero_of_smul_eq_cyclotomicCharacter_mul`: an equivariant map
  `θ : R →+* ℂ_p` kills any element `t : R` transforming by the cyclotomic character through a
  section `ι` of `θ`.
* `TauCeti.PadicComplex.maximalIdeal_le_ker_of_smul_eq_cyclotomicCharacter_mul`: in a DVR, when a
  uniformizer transforms by the cyclotomic character through a section `ι` of an equivariant map
  `θ : R →+* ℂ_p`, the maximal ideal lies in `RingHom.ker θ`.
* `TauCeti.PadicComplex.eq_zero_of_forall_smul_eq_of_map_eq_zero`: `θ` is injective on the
  `Γ`-invariants of `R`.
* `TauCeti.PadicComplex.exists_sub_algebraMap_mem_of_smul_sub_mem_of_tate`: if `θ` maps a set `F` of
  `Γ`-invariants of `R` onto the `Γ`-invariants of `ℂ_p`, then `g • x - x ∈ S` for all `g` implies
  `x - algebraMap R K a ∈ S` for some `a ∈ F`.
* `TauCeti.PadicComplex.exists_sub_algebraMap_mem_of_smul_sub_mem`: `g • x - x ∈ S` for all `g`
  implies `x - algebraMap R K (ι a) ∈ S` for some `a ∈ K_Γ`.
* `TauCeti.PadicComplex.exists_sub_algebraMap_mem_of_fixedField_subset_range`: if `R` is
  an `L`-algebra and the image of `L` contains `ι(K_Γ)`, then `a` can be taken in `L`.
* `TauCeti.PadicComplex.forall_smul_eq_iff_exists_eq_algebraMap`: `x ∈ K` is `Γ`-invariant iff it
  lies in the image of `K_Γ`.
* `TauCeti.PadicComplex.exists_finiteDimensional_eq_algebraMap_mul_of_eventually_mul_smul_eq`:
  a ratio `a / b` (`b ≠ 0`) fixed near `1` in `Gal(PadicAlgCl p / ℚ_p)` is the image
  `algebraMap R K (ι α)` of some `α` in a finite extension `E / ℚ_p`.

## Provenance

Adapted from `New.Period.exists_mem_localFieldOf_of_forall_smul_eq`,
`New.Period.BdR.exists_sub_mem_of_smul_sub_mem`, `New.Period.BdR.exists_eq_of_forall_smul_eq`
(`src/Lib/PadicHodge/TateSen.lean`), and `New.Period.Bmax.exists_witt_ratio`
(`src/Lib/PadicHodge/Crystalline/FixedRatios.lean`) in grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* J. Tate, *p-divisible groups*, Local Fields (Driebergen, 1966), Springer, 1967, §3.
* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), 59–111, §1.5.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009).
-/

public section

open Filter
open scoped Topology

namespace TauCeti.PadicComplex

open _root_.PadicComplex

/-- The image in `Rˣ` of the value at `σ` of the `p`-adic cyclotomic character, along a ring
homomorphism `ι : PadicAlgCl p →+* R`. -/
noncomputable def cyclotomicUnit {p : ℕ} [Fact p.Prime] {R : Type*} [Semiring R]
    (ι : PadicAlgCl p →+* R) (σ : PadicAlgCl p ≃+* PadicAlgCl p) : Rˣ :=
  Units.map ((ι.comp (algebraMap ℚ_[p] (PadicAlgCl p))).comp (algebraMap ℤ_[p] ℚ_[p])).toMonoidHom
    (cyclotomicCharacter (PadicAlgCl p) p σ)

/-- The underlying element of `cyclotomicUnit ι σ` is the image under `ι` of the value at `σ` of
the cyclotomic character. -/
@[simp]
theorem coe_cyclotomicUnit {p : ℕ} [Fact p.Prime] {R : Type*} [Semiring R]
    (ι : PadicAlgCl p →+* R) (σ : PadicAlgCl p ≃+* PadicAlgCl p) :
    (cyclotomicUnit ι σ : R) =
      ι (algebraMap ℚ_[p] (PadicAlgCl p)
        ((cyclotomicCharacter (PadicAlgCl p) p σ : ℤ_[p]) : ℚ_[p])) := by
  rw [cyclotomicUnit, Units.coe_map]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.coe_comp,
    Function.comp_apply, PadicInt.algebraMap_apply]

private theorem coe_cyclotomicUnit_zpow {p : ℕ} [Fact p.Prime] {R : Type*} [Semiring R]
    (ι : PadicAlgCl p →+* R) (σ : PadicAlgCl p ≃+* PadicAlgCl p) (k : ℤ) :
    ((cyclotomicUnit ι σ ^ k : Rˣ) : R) =
      ι (algebraMap ℚ_[p] (PadicAlgCl p)
        (((cyclotomicCharacter (PadicAlgCl p) p σ ^ k : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) := by
  rw [cyclotomicUnit, ← map_zpow, Units.coe_map]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.coe_comp,
    Function.comp_apply, PadicInt.algebraMap_apply]

private theorem map_cyclotomicCharacter_zpow {p : ℕ} [Fact p.Prime] {R : Type*} [Semiring R]
    (θ : R →+* ℂ_[p]) (ι : PadicAlgCl p →+* R) (hθ_ι : ∀ a : PadicAlgCl p, θ (ι a) = (a : ℂ_[p]))
    (σ : PadicAlgCl p ≃+* PadicAlgCl p) (n : ℤ) :
    θ (ι (algebraMap ℚ_[p] (PadicAlgCl p)
      (((cyclotomicCharacter (PadicAlgCl p) p σ ^ n : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]))) =
      twist n σ := by
  rw [hθ_ι, twist_def, coe_eq, ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]

/-- If `ι : PadicAlgCl p →+* R` is a section of `θ : R →+* ℂ_p` over `PadicAlgCl p`, then `θ` maps
the image under `ι` of the value at `σ` of the cyclotomic character to `twist 1 σ`. -/
theorem map_cyclotomicCharacter {p : ℕ} [Fact p.Prime] {R : Type*} [Semiring R]
    (θ : R →+* ℂ_[p]) (ι : PadicAlgCl p →+* R) (hθ_ι : ∀ a : PadicAlgCl p, θ (ι a) = (a : ℂ_[p]))
    (σ : PadicAlgCl p ≃+* PadicAlgCl p) :
    θ (ι (algebraMap ℚ_[p] (PadicAlgCl p)
      ((cyclotomicCharacter (PadicAlgCl p) p σ : ℤ_[p]) : ℚ_[p]))) =
      twist 1 σ := by
  simpa only [zpow_one] using map_cyclotomicCharacter_zpow θ ι hθ_ι σ 1

private theorem eq_zero_of_forall_twist_mul_smul_eq {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : Set.range j ∈ 𝓝 1)
    {u v : ℤ} (huv : u ≠ v) {y : ℂ_[p]}
    (hy : ∀ g : Γ, twist u (j g).toRingEquiv * j g • y = twist v (j g).toRingEquiv * y) :
    y = 0 :=
  eq_zero_of_eventually_twist_mul_smul_eq huv <| Filter.eventually_of_mem hj fun _ ⟨g, hg⟩ ↦ by
    subst hg; exact hy g

section TateVanishing

/- The argument only uses that no nonzero element of `ℂ_p` is `Γ`-invariant in a nonzero Tate twist,
and that the `Γ`-invariants of `ℂ_p` lift to `Γ`-invariants of `R`. -/
variable {p : ℕ} [Fact p.Prime] {R Γ : Type*} [CommRing R] [Group Γ] [MulSemiringAction Γ R]
  (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
  (hTate : ∀ n : ℤ, n ≠ 0 → ∀ y : ℂ_[p],
    (∀ g : Γ, twist n (j g).toRingEquiv * j g • y = y) → y = 0)
  (θ : R →+* ℂ_[p]) (hθ_smul : ∀ (g : Γ) (r : R), θ (g • r) = j g • θ r)
  (ι : PadicAlgCl p →+* R) (hθ_ι : ∀ a : PadicAlgCl p, θ (ι a) = (a : ℂ_[p]))
  {t : R}
  (ht_smul : ∀ g : Γ, g • t = ι (algebraMap ℚ_[p] (PadicAlgCl p)
    ((cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv : ℤ_[p]) : ℚ_[p])) * t)

include hTate hθ_smul hθ_ι ht_smul

/-- Suppose that no nonzero element of `ℂ_p` is `Γ`-invariant in a nonzero Tate twist. Then an
equivariant ring homomorphism `θ : R →+* ℂ_p` kills any element `t : R` on which `Γ` acts via the
cyclotomic character through a section `ι : PadicAlgCl p →+* R` of `θ`. -/
theorem map_eq_zero_of_smul_eq_cyclotomicCharacter_mul : θ t = 0 := by
  -- The image of `t` is invariant in `ℂ_p(-1)`.
  refine hTate (-1) (by decide) _ fun g ↦ ?_
  rw [← hθ_smul, ht_smul, map_mul, map_cyclotomicCharacter θ ι hθ_ι, ← mul_assoc,
    twist_neg_mul_twist, one_mul]

variable [IsDomain R] [IsDiscreteValuationRing R] (ht : Irreducible t)

include ht

/-- Suppose that no nonzero element of `ℂ_p` is `Γ`-invariant in a nonzero Tate twist. In a discrete
valuation ring `R`, if a uniformizer `t` transforms by the cyclotomic character through a section
`ι : PadicAlgCl p →+* R` of an equivariant map `θ : R →+* ℂ_p`, then the maximal ideal of `R` lies
in `RingHom.ker θ`. -/
theorem maximalIdeal_le_ker_of_smul_eq_cyclotomicCharacter_mul :
    IsLocalRing.maximalIdeal R ≤ RingHom.ker θ := by
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht,
    Ideal.span_singleton_le_iff_mem]
  exact map_eq_zero_of_smul_eq_cyclotomicCharacter_mul j hTate θ hθ_smul ι hθ_ι ht_smul

/-- **The residue map is injective on invariants.** Let `R` be a de Rham-type discrete valuation
ring with residue map `θ : R →+* ℂ_p`, such that no nonzero element of `ℂ_p` is `Γ`-invariant in a
nonzero Tate twist. Then a `Γ`-invariant element of `R` in the kernel of `θ` is zero. -/
theorem eq_zero_of_forall_smul_eq_of_map_eq_zero {a : R} (ha : ∀ g : Γ, g • a = a)
    (h : θ a = 0) : a = 0 := by
  by_contra ha0
  have hle := maximalIdeal_le_ker_of_smul_eq_cyclotomicCharacter_mul j hTate θ hθ_smul ι hθ_ι
    ht_smul ht
  -- Write `a = u tⁿ`. Then `θ u` is a nonzero invariant element of `ℂ_p(n)`, so `n = 0`.
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 ht
  have hu : θ u ≠ 0 := (IsLocalRing.isUnit_iff_map_ne_zero θ hle u).mp u.isUnit
  obtain rfl : n = 0 := by
    by_contra hn
    refine hu (hTate n (by exact_mod_cast hn) _ fun g ↦ ?_)
    have hg : (cyclotomicUnit ι (j g).toRingEquiv : R) ^ n * g • (u : R) = u := by
      refine mul_right_cancel₀ (pow_ne_zero n ht.ne_zero) ?_
      conv_rhs => rw [← ha g, smul_mul', smul_pow', ht_smul, ← coe_cyclotomicUnit, mul_pow]
      ring
    rw [← map_cyclotomicCharacter_zpow θ ι hθ_ι, ← coe_cyclotomicUnit_zpow, zpow_natCast,
      Units.val_pow_eq_pow_val, ← hθ_smul, ← map_mul, hg]
  exact hu (by simpa using h)

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [MulSemiringAction Γ K]
  (hmap : ∀ (g : Γ) (r : R), g • algebraMap R K r = algebraMap R K (g • r))

include hmap

private theorem exists_unit_eq_sub_of_smul_sub_mem (S : Submodule R K) {x : K}
    (hx : ∀ g : Γ, g • x - x ∈ S) {a : R} (ha_fix : ∀ g : Γ, g • a = a)
    (ha : x - algebraMap R K a ∉ S) :
    ∃ u : Rˣ, x - algebraMap R K a = algebraMap R K u ∧ ∀ g : Γ, j g • θ u = θ u := by
  have hle := maximalIdeal_le_ker_of_smul_eq_cyclotomicCharacter_mul j hTate θ hθ_smul ι hθ_ι
    ht_smul ht
  -- Step 1: Decompose `x - a = u * t^n` in the DVR `R`.
  have ha_smul : ∀ g : Γ, g • algebraMap R K a = algebraMap R K a := fun g ↦ by
    rw [hmap, ha_fix]
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
    (K := K) ht (fun (h0 : x - algebraMap R K a = 0) ↦ ha (h0 ▸ S.zero_mem))
  -- Step 2: Show `χ(g)^n * (g • u) - u` is a non-unit in `R`, else `x - a ∈ S`.
  have h_nonunit : ∀ g : Γ,
      ¬ IsUnit (((cyclotomicUnit ι (j g).toRingEquiv ^ n : Rˣ) : R) * (g • (u : R)) - (u : R)) := by
    intro g hunit
    apply ha; rw [hu]
    refine S.smul_mem u ((S.smul_mem_iff_of_isUnit hunit).mp ?_)
    have hdiff : g • x - x =
        (((cyclotomicUnit ι (j g).toRingEquiv ^ n : Rˣ) : R) * (g • (u : R)) - (u : R)) •
          (algebraMap R K t) ^ n := by
      have hx_eq : x = algebraMap R K a + u • (algebraMap R K t) ^ n :=
        (eq_add_of_sub_eq hu).trans (add_comm _ _)
      have ht_pow : g • (algebraMap R K t) ^ n =
          algebraMap R K ((cyclotomicUnit ι (j g).toRingEquiv ^ n : Rˣ) : R) *
            (algebraMap R K t) ^ n := by
        have hc : algebraMap R K ((cyclotomicUnit ι (j g).toRingEquiv ^ n : Rˣ) : R) =
            (algebraMap R K (cyclotomicUnit ι (j g).toRingEquiv : R)) ^ n := by
          simpa [map_zpow, Units.val_zpow_eq_zpow_val] using
            (Units.coe_map (algebraMap R K : R →* K) (cyclotomicUnit ι (j g).toRingEquiv ^ n)).symm
        exact (map_zpow₀ (MulSemiringAction.toRingHom Γ K g) (algebraMap R K t) n).trans <| by
          rw [MulSemiringAction.toRingHom_apply, hmap, ht_smul, ← coe_cyclotomicUnit, map_mul,
            mul_zpow, hc]
      conv_lhs => rw [hx_eq]
      simp only [smul_add, ha_smul, add_sub_add_left_eq_sub, Units.smul_def, Algebra.smul_def,
        smul_mul', hmap, ht_pow, map_sub, map_mul]
      ring
    simpa only [hdiff] using hx g
  -- Step 3: Apply `θ` to obtain the twisted residue equation `χ(g)^n * (j g • θ u) = θ u`.
  have h_res : ∀ g : Γ, twist n (j g).toRingEquiv * j g • θ u = θ u := fun g ↦ by
    have h0 := not_ne_iff.mp ((IsLocalRing.isUnit_iff_map_ne_zero θ hle _).not.mp (h_nonunit g))
    simpa only [map_sub, map_mul, coe_cyclotomicUnit_zpow, map_cyclotomicCharacter_zpow θ ι hθ_ι,
      hθ_smul, sub_eq_zero] using h0
  -- Step 4: Force `n = 0` via Tate's vanishing theorem, since `θ u ≠ 0` for the unit `u`.
  obtain rfl : n = 0 := by_contra fun hn ↦ (IsLocalRing.isUnit_iff_map_ne_zero θ hle u).mp
    u.isUnit <| hTate n hn _ h_res
  exact ⟨u, by simpa only [zpow_zero, Units.smul_def, Algebra.smul_def, mul_one] using hu,
    fun g ↦ by simpa only [twist_zero, one_mul] using h_res g⟩

/-- **Invariants modulo a submodule from Tate's vanishing.** Let `R` be a de Rham-type discrete
valuation ring with residue map `θ : R →+* ℂ_p`, such that no nonzero element of `ℂ_p` is
`Γ`-invariant in a nonzero Tate twist, and let `F` be a set of `Γ`-invariant elements of `R` such
that `θ` maps `F` onto the `Γ`-invariants of `ℂ_p`. If `g • x - x` lies in an `R`-submodule `S` of
the fraction field for every `g : Γ`, then `x - a ∈ S` for some `a ∈ F`. -/
theorem exists_sub_algebraMap_mem_of_smul_sub_mem_of_tate {F : Set R}
    (hF : ∀ a ∈ F, ∀ g : Γ, g • a = a)
    (hθF : ∀ y : ℂ_[p], (∀ g : Γ, j g • y = y) → ∃ a ∈ F, θ a = y)
    (S : Submodule R K) {x : K} (hx : ∀ g : Γ, g • x - x ∈ S) :
    ∃ a ∈ F, x - algebraMap R K a ∈ S := by
  have h0 : (0 : R) ∈ F := by
    obtain ⟨a, haF, ha⟩ := hθF 0 fun g ↦ algEquiv_smul_zero (j g)
    exact eq_zero_of_forall_smul_eq_of_map_eq_zero j hTate θ hθ_smul ι hθ_ι ht_smul ht
      (hF a haF) ha ▸ haF
  by_contra! hS
  -- Call 1 (`a = 0`): `x ∉ S` forces `x = u ∈ Rˣ` and extracts a candidate `a ∈ F` from `θ u`.
  obtain ⟨u, hu, hu'⟩ := exists_unit_eq_sub_of_smul_sub_mem j hTate θ hθ_smul ι hθ_ι ht_smul
    ht hmap S hx (hF 0 h0) (hS 0 h0)
  obtain ⟨a, ha, hres⟩ := hθF _ hu'
  -- Call 2 (with this `a`): `x - a ∉ S` forces `x - a = v ∈ Rˣ`, so `u - a = v` is a unit.
  obtain ⟨v, hv, -⟩ := exists_unit_eq_sub_of_smul_sub_mem j hTate θ hθ_smul ι hθ_ι ht_smul
    ht hmap S hx (hF a ha) (hS a ha)
  -- Yet `θ (u - a) = 0`, contradicting that `v` is a unit.
  have huv : (u : R) - a = v :=
    IsFractionRing.injective R K <| by rw [map_sub, ← hv, ← hu, map_zero, sub_zero]
  exact (IsLocalRing.isUnit_iff_map_ne_zero θ
    (maximalIdeal_le_ker_of_smul_eq_cyclotomicCharacter_mul j hTate θ hθ_smul ι hθ_ι ht_smul ht)
    _).mp (huv ▸ v.isUnit)
    (by rw [map_sub, hres, sub_self])

end TateVanishing

section DeRhamInvariants

variable {p : ℕ} [Fact p.Prime] {R K Γ : Type*}
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Group Γ] [MulSemiringAction Γ R] [MulSemiringAction Γ K]
  (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (hj : Set.range j ∈ 𝓝 1)
  (hmap : ∀ (g : Γ) (r : R), g • algebraMap R K r = algebraMap R K (g • r))
  (θ : R →+* ℂ_[p]) (hθ_smul : ∀ (g : Γ) (r : R), θ (g • r) = j g • θ r)
  (ι : PadicAlgCl p →+* R) (hθ_ι : ∀ a : PadicAlgCl p, θ (ι a) = (a : ℂ_[p]))
  (hι_smul : ∀ (g : Γ) (a : PadicAlgCl p), g • ι a = ι (j g a))
  {t : R} (ht : Irreducible t)
  (ht_smul : ∀ g : Γ, g • t = ι (algebraMap ℚ_[p] (PadicAlgCl p)
    ((cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv : ℤ_[p]) : ℚ_[p])) * t)

include hj hmap hθ_smul hθ_ι hι_smul ht ht_smul

/-- **Galois invariants of a de Rham-type DVR modulo an `R`-submodule.** If `g • x - x ∈ S` for
every `g : Γ`, then `x - algebraMap R K (ι a) ∈ S` for some `a ∈ K_Γ`. -/
theorem exists_sub_algebraMap_mem_of_smul_sub_mem (S : Submodule R K) {x : K}
    (hx : ∀ g : Γ, g • x - x ∈ S) :
    ∃ a ∈ IntermediateField.fixedField j.range, x - algebraMap R K (ι a) ∈ S := by
  have hF : ∀ a ∈ ι '' (IntermediateField.fixedField j.range : Set (PadicAlgCl p)),
      ∀ g : Γ, g • a = a := by
    rintro _ ⟨a, ha, rfl⟩ g
    rw [hι_smul, (IntermediateField.mem_fixedField_iff _ _).mp ha (j g) ⟨g, rfl⟩]
  obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := exists_sub_algebraMap_mem_of_smul_sub_mem_of_tate j
    (fun n hn y hy ↦ eq_zero_of_forall_twist_mul_smul_eq hj (u := n) (v := 0) hn fun g ↦ by
      rw [twist_zero, one_mul, hy g]) θ hθ_smul ι hθ_ι ht_smul ht hmap hF (fun y hy ↦ by
        obtain ⟨b, hb, rfl⟩ := exists_mem_fixedField_of_forall_smul_eq j.range hj <| by
          rintro _ ⟨g, rfl⟩
          exact hy g
        exact ⟨_, ⟨b, hb, rfl⟩, hθ_ι b⟩) S hx
  exact ⟨a, ha, h⟩

/-- **Invariants modulo a submodule, with larger constants.** Let `R` be an algebra over `L` such
that the image of `L` contains `ι(K_Γ)`. Modulo every `R`-submodule `S` of `K`, each `Γ`-invariant
class of `K` comes from `L`. -/
theorem exists_sub_algebraMap_mem_of_fixedField_subset_range {L : Type*} [CommSemiring L]
    [Algebra L R] [Algebra L K] [IsScalarTower L R K]
    (hL : ∀ a ∈ IntermediateField.fixedField j.range, ι a ∈ Set.range (algebraMap L R))
    (S : Submodule R K) (x : K) (hx : ∀ g : Γ, g • x - x ∈ S) :
    ∃ a : L, x - algebraMap L K a ∈ S := by
  obtain ⟨a, ha, h⟩ := exists_sub_algebraMap_mem_of_smul_sub_mem j hj hmap θ hθ_smul ι hθ_ι hι_smul
    ht ht_smul S hx
  obtain ⟨l, hl⟩ := hL a ha
  exact ⟨l, by rwa [IsScalarTower.algebraMap_apply L R K, hl]⟩

/-- An element of `K` is fixed by `Γ` iff it lies in the image of `K_Γ`. -/
theorem forall_smul_eq_iff_exists_eq_algebraMap {x : K} :
    (∀ g : Γ, g • x = x) ↔ ∃ a ∈ IntermediateField.fixedField j.range, x = algebraMap R K (ι a) :=
  ⟨fun hx ↦ by
      obtain ⟨a, ha, hmem⟩ := exists_sub_algebraMap_mem_of_smul_sub_mem j hj hmap θ hθ_smul ι hθ_ι
        hι_smul ht ht_smul ⊥ fun g ↦ by rw [hx g, sub_self]; exact zero_mem _
      exact ⟨a, ha, sub_eq_zero.mp ((Submodule.mem_bot R).mp hmem)⟩,
    fun ⟨a, ha, hx⟩ g ↦ by
      rw [hx, hmap, hι_smul, (IntermediateField.mem_fixedField_iff _ _).mp ha (j g) ⟨g, rfl⟩]⟩

end DeRhamInvariants

/-- In a de Rham-type DVR `R` with fraction field `K`, if `b ≠ 0` and `b * g • a = g • b * a` for
all `g` near `1` in `Gal(PadicAlgCl p / ℚ_p)`, then `a = algebraMap R K (ι α) * b` for some `α` in
a finite extension `E / ℚ_p`. -/
theorem exists_finiteDimensional_eq_algebraMap_mul_of_eventually_mul_smul_eq
    {p : ℕ} [Fact p.Prime] {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [MulSemiringAction (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) R]
    [MulSemiringAction (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) K]
    (hmap : ∀ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (r : R),
      g • algebraMap R K r = algebraMap R K (g • r))
    (θ : R →+* ℂ_[p])
    (hθ_smul : ∀ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (r : R), θ (g • r) = g • θ r)
    (ι : PadicAlgCl p →+* R) (hθ_ι : ∀ a : PadicAlgCl p, θ (ι a) = (a : ℂ_[p]))
    (hι_smul : ∀ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (a : PadicAlgCl p), g • ι a = ι (g a))
    {t : R} (ht : Irreducible t)
    (ht_smul : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, g • t = ι (algebraMap ℚ_[p] (PadicAlgCl p)
      ((cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv : ℤ_[p]) : ℚ_[p])) * t)
    {a b : K} (hb : b ≠ 0)
    (h_ratio : ∀ᶠ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p in 𝓝 1, b * g • a = g • b * a) :
    ∃ (E : IntermediateField ℚ_[p] (PadicAlgCl p)),
      FiniteDimensional ℚ_[p] E ∧ ∃ α ∈ E, a = algebraMap R K (ι α) * b := by
  obtain ⟨E, hE_fin, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).mp h_ratio
  have hopen : Set.range E.fixingSubgroup.subtype ∈
      𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
    rw [Subgroup.coe_subtype, Subtype.range_coe]
    exact (IntermediateField.fixingSubgroup_isOpen E).mem_nhds E.fixingSubgroup.one_mem
  have hfix : ∀ g : E.fixingSubgroup, g • (a / b) = a / b := fun g ↦ by
    have hgb : g • b ≠ 0 := by
      simpa only [Subgroup.smul_def, smul_zero] using
        (MulAction.injective (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)).ne hb
    have hg : b * (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) • a =
        (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) • b * a := hE g.property
    rw [smul_div₀', div_eq_div_iff hgb hb]
    simp only [Subgroup.smul_def]
    grind
  obtain ⟨α, hα, hα_eq⟩ := (forall_smul_eq_iff_exists_eq_algebraMap E.fixingSubgroup.subtype hopen
    (fun g r ↦ by simpa only [Subgroup.smul_def] using hmap g r) θ
    (fun g r ↦ by simpa only [Subgroup.smul_def, Subgroup.coe_subtype] using hθ_smul g r) ι hθ_ι
    (fun g a ↦ by simpa only [Subgroup.smul_def, Subgroup.coe_subtype] using hι_smul g a) ht
    (fun g ↦ by simpa only [Subgroup.smul_def, Subgroup.coe_subtype] using ht_smul g)).mp hfix
  rw [Subgroup.range_subtype, InfiniteGalois.fixedField_fixingSubgroup E] at hα
  exact ⟨E, hE_fin, α, hα, (div_eq_iff hb).mp hα_eq⟩

end TauCeti.PadicComplex
