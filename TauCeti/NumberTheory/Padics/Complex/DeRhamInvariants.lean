/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.Complex.TateTwist
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Galois invariants of de Rham-type discrete valuation rings

Let `p` be a prime, `Γ` a group with `j : Γ →* Gal(PadicAlgCl p / ℚ_p)` having open image
(`Set.range j ∈ 𝓝 1`), and `K_Γ = IntermediateField.fixedField j.range`. For a discrete valuation
ring `R` with fraction field `K`, a `Γ`-action compatible with `algebraMap R K`, a `Γ`-equivariant
residue map `θ : R →+* ℂ_p`, a `Γ`-equivariant section `ι : PadicAlgCl p →+* R` of `θ`, and a
uniformizer `t` with `g • t = ι (χ(j g)) * t` (as in `B_dR⁺ ⊂ B_dR`), any `x ∈ K` with
`g • x - x ∈ S` for an `R`-submodule `S ≤ K` satisfies `x - algebraMap R K (ι a) ∈ S` for some
`a ∈ K_Γ`. Taking `S = ⊥`, the `Γ`-invariants of `K` are precisely the image of `K_Γ`.

## Main results

* `TauCeti.PadicComplex.exists_sub_algebraMap_mem_of_smul_sub_mem`: `g • x - x ∈ S` implies
  `x - algebraMap R K (ι a) ∈ S` for some `a ∈ K_Γ`.
* `TauCeti.PadicComplex.forall_smul_eq_iff_exists_eq_algebraMap`: `x ∈ K` is `Γ`-invariant iff it
  lies in the image of `K_Γ`.

## Provenance

Adapted from `New.Period.exists_mem_localFieldOf_of_forall_smul_eq`,
`New.Period.BdR.exists_sub_mem_of_smul_sub_mem`, and `New.Period.BdR.exists_eq_of_forall_smul_eq`
(`src/Lib/PadicHodge/TateSen.lean`) in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC).

## References

* J. Tate, *p-divisible groups*, Local Fields (Driebergen, 1966), Springer, 1967, §3.
* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §1.5.
-/

public section

open Filter
open scoped Topology

namespace TauCeti.PadicComplex

open _root_.PadicComplex

private theorem smul_algebraMap_zpow_of_eq {R K Γ : Type*} [CommRing R] [Field K] [Algebra R K]
    [Group Γ] [MulSemiringAction Γ R] [MulSemiringAction Γ K] (g : Γ)
    (hmap : ∀ r : R, g • algebraMap R K r = algebraMap R K (g • r))
    {t : R} {c : Rˣ} (ht_smul : g • t = c * t) (k : ℤ) :
    g • (algebraMap R K t) ^ k = algebraMap R K ((c ^ k : Rˣ) : R) * (algebraMap R K t) ^ k := by
  have h1 : g • algebraMap R K t = algebraMap R K c * algebraMap R K t := by
    rw [hmap, ht_smul, map_mul]
  have hc : algebraMap R K ((c ^ k : Rˣ) : R) = (algebraMap R K c) ^ k := by
    calc algebraMap R K ((c ^ k : Rˣ) : R)
        = (Units.map (algebraMap R K : R →* K) (c ^ k) : K) := by
          rw [Units.coe_map]; simp
      _ = ((Units.map (algebraMap R K : R →* K) c : K) ^ k) := by
          rw [map_zpow, Units.val_zpow_eq_zpow_val]
      _ = (algebraMap R K c) ^ k := by simp
  have hact : g • (algebraMap R K t) ^ k = (g • algebraMap R K t) ^ k :=
    map_zpow₀ (MulSemiringAction.toRingHom Γ K g) (algebraMap R K t) k
  rw [hact, h1, mul_zpow, hc]

private theorem smul_algebraMap_ι_eq_of_mem_fixedField {p : ℕ} [Fact p.Prime] {R K Γ : Type*}
    [CommRing R] [Field K] [Algebra R K] [Group Γ] [MulSemiringAction Γ R] [MulSemiringAction Γ K]
    (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (hmap : ∀ (g : Γ) (r : R), g • algebraMap R K r = algebraMap R K (g • r))
    (ι : PadicAlgCl p →+* R) (hι_smul : ∀ (g : Γ) (a : PadicAlgCl p), g • ι a = ι (j g a))
    {a : PadicAlgCl p} (ha : a ∈ IntermediateField.fixedField j.range) (g : Γ) :
    g • algebraMap R K (ι a) = algebraMap R K (ι a) := by
  rw [hmap, hι_smul]
  exact congrArg (fun z ↦ algebraMap R K (ι z)) (ha ⟨j g, g, rfl⟩)

private theorem map_cyclotomicCharacter_zpow {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (θ : R →+* ℂ_[p]) (ι : PadicAlgCl p →+* R) (hθ_ι : ∀ a : PadicAlgCl p, θ (ι a) = (a : ℂ_[p]))
    (σ : PadicAlgCl p ≃+* PadicAlgCl p) (n : ℤ) :
    θ (ι (algebraMap ℚ_[p] (PadicAlgCl p)
      (((cyclotomicCharacter (PadicAlgCl p) p σ ^ n : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]))) =
      twist n σ := by
  rw [hθ_ι, twist_def, coe_eq, ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]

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

private theorem exists_unit_eq_sub_of_smul_sub_mem (S : Submodule R K)
    (hle : IsLocalRing.maximalIdeal R ≤ RingHom.ker θ) {x : K}
    (hx : ∀ g : Γ, g • x - x ∈ S) {a : PadicAlgCl p}
    (ha_fix : a ∈ IntermediateField.fixedField j.range) (ha : x - algebraMap R K (ι a) ∉ S) :
    ∃ u : Rˣ, x - algebraMap R K (ι a) = algebraMap R K u ∧
      ∃ b ∈ IntermediateField.fixedField j.range, θ u = ((b : PadicAlgCl p) : ℂ_[p]) := by
  have ha_smul := smul_algebraMap_ι_eq_of_mem_fixedField j hmap ι hι_smul ha_fix
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
    (K := K) ht (fun (h0 : x - algebraMap R K (ι a) = 0) ↦ ha (h0 ▸ S.zero_mem))
  let fχ : ℤ_[p] →+* R := (ι.comp (algebraMap ℚ_[p] (PadicAlgCl p))).comp (algebraMap ℤ_[p] ℚ_[p])
  let χR (g : Γ) : Rˣ :=
    Units.map fχ.toMonoidHom (cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv)
  have h_nonunit : ∀ g : Γ, ¬ IsUnit (((χR g ^ n : Rˣ) : R) * (g • (u : R)) - (u : R)) := by
    intro g hunit
    apply ha; rw [hu]
    refine S.smul_mem u ((S.smul_mem_iff_of_isUnit hunit).mp ?_)
    have hdiff :
        g • x - x = (((χR g ^ n : Rˣ) : R) * (g • (u : R)) - (u : R)) • (algebraMap R K t) ^ n := by
      have hx_eq : x = algebraMap R K (ι a) + u • (algebraMap R K t) ^ n :=
        (eq_add_of_sub_eq hu).trans (add_comm _ _)
      have htg : g • t = (χR g : R) * t := by simpa [χR, fχ] using ht_smul g
      conv_lhs => rw [hx_eq]
      simp only [smul_add, ha_smul, add_sub_add_left_eq_sub, Units.smul_def, Algebra.smul_def,
        smul_mul', hmap, smul_algebraMap_zpow_of_eq g (hmap g) htg n, map_sub, map_mul]
      ring
    simpa only [hdiff] using hx g
  have h_res : ∀ g : Γ, twist n (j g).toRingEquiv * j g • θ u = θ u := fun g ↦ by
    have h0 := not_ne_iff.mp ((IsLocalRing.isUnit_iff_map_ne_zero θ hle _).not.mp (h_nonunit g))
    have hθχ : θ ((χR g ^ n : Rˣ) : R) = twist n (j g).toRingEquiv := by
      have hpow : χR g ^ n = Units.map fχ.toMonoidHom
          (cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv ^ n) := (map_zpow _ _ _).symm
      rw [hpow, Units.coe_map]
      exact map_cyclotomicCharacter_zpow θ ι hθ_ι (j g).toRingEquiv n
    simpa only [map_sub, map_mul, hθχ, hθ_smul, sub_eq_zero] using h0
  obtain rfl : n = 0 := by
    by_contra hn
    exact (IsLocalRing.isUnit_iff_map_ne_zero θ hle u).mp u.isUnit <|
      eq_zero_of_eventually_twist_mul_smul_eq hn <| Filter.mem_of_superset hj fun _ ⟨g, hg⟩ ↦ by
        subst hg; simpa only [Set.mem_ofPred_eq, twist_zero, one_mul] using h_res g
  have h_fix : ∀ g : Γ, j g • θ u = θ u := fun g ↦ by
    simpa only [twist_zero, one_mul] using h_res g
  obtain ⟨b, hb, hbu⟩ :=
    exists_mem_fixedField_of_forall_smul_eq j.range hj (by rintro _ ⟨g, rfl⟩; exact h_fix g)
  exact ⟨u, by simpa only [zpow_zero, Units.smul_def, Algebra.smul_def, mul_one] using hu,
    b, hb, hbu.symm⟩

/-- **Galois invariants of a de Rham-type DVR modulo an `R`-submodule.** If `g • x - x ∈ S` for
every `g : Γ`, then `x - algebraMap R K (ι a) ∈ S` for some `a ∈ K_Γ`. -/
theorem exists_sub_algebraMap_mem_of_smul_sub_mem (S : Submodule R K) {x : K}
    (hx : ∀ g : Γ, g • x - x ∈ S) :
    ∃ a ∈ IntermediateField.fixedField j.range, x - algebraMap R K (ι a) ∈ S := by
  have ht_ker : θ t = 0 := by
    refine eq_zero_of_eventually_twist_mul_smul_eq (u := 0) (v := 1) (by decide) ?_
    refine Filter.mem_of_superset hj fun _ ⟨g, hg⟩ ↦ ?_
    subst hg
    have h1 := congrArg θ (ht_smul g)
    have hχ1 := map_cyclotomicCharacter_zpow θ ι hθ_ι (j g).toRingEquiv 1
    rw [zpow_one] at hχ1
    rw [Set.mem_ofPred_eq, twist_zero, one_mul, ← hθ_smul, h1, map_mul, hχ1]
  have hle : IsLocalRing.maximalIdeal R ≤ RingHom.ker θ := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht,
      Ideal.span_singleton_le_iff_mem]
    exact ht_ker
  by_contra! hS
  obtain ⟨u, hu, a, ha, hres⟩ := exists_unit_eq_sub_of_smul_sub_mem j hj hmap θ hθ_smul ι hθ_ι
    hι_smul ht ht_smul S hle hx (zero_mem _) (hS 0 (zero_mem _))
  obtain ⟨v, hv, -⟩ := exists_unit_eq_sub_of_smul_sub_mem j hj hmap θ hθ_smul ι hθ_ι
    hι_smul ht ht_smul S hle hx ha (hS a ha)
  have huv : (u : R) - ι a = v :=
    IsFractionRing.injective R K <| by rw [map_sub, ← hv, ← hu]; simp
  exact (IsLocalRing.isUnit_iff_map_ne_zero θ hle _).mp (huv ▸ v.isUnit)
    (by rw [map_sub, hres, hθ_ι, sub_self])

/-- An element of `K` is fixed by `Γ` iff it lies in the image of `K_Γ`. -/
theorem forall_smul_eq_iff_exists_eq_algebraMap {x : K} :
    (∀ g : Γ, g • x = x) ↔ ∃ a ∈ IntermediateField.fixedField j.range, x = algebraMap R K (ι a) :=
  ⟨fun hx ↦ by
      obtain ⟨a, ha, hmem⟩ := exists_sub_algebraMap_mem_of_smul_sub_mem j hj hmap θ hθ_smul ι hθ_ι
        hι_smul ht ht_smul ⊥ fun g ↦ by rw [hx g, sub_self]; exact zero_mem _
      exact ⟨a, ha, sub_eq_zero.mp ((Submodule.mem_bot R).mp hmem)⟩,
    fun ⟨a, ha, hx⟩ g ↦
      hx ▸ smul_algebraMap_ι_eq_of_mem_fixedField j hmap ι hι_smul ha g⟩

end DeRhamInvariants

end TauCeti.PadicComplex
