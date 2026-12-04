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
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.Complex.TateTwist

/-!
# Galois invariants of de Rham-type discrete valuation rings

Let `p` be a prime, `Γ` a group with `j : Γ →* Gal(PadicAlgCl p / ℚ_p)` having open image
(`Set.range j ∈ 𝓝 1`), and `K_Γ = IntermediateField.fixedField j.range`. For a discrete valuation
ring `R` with fraction field `K`, a `Γ`-action compatible with `algebraMap R K`, a `Γ`-equivariant
residue map `θ : R →+* ℂ_p`, a `Γ`-equivariant section `ι : PadicAlgCl p →+* R` of `θ`, and a
uniformizer `t ∈ ker θ` with `g • t = ι (χ(j g)) * t` (as in `B_dR⁺ ⊂ B_dR`), any `x ∈ K` with
`g • x - x ∈ S` for an `R`-submodule `S ≤ K` satisfies `x - algebraMap R K (ι a) ∈ S` for some
`a ∈ K_Γ`. Taking `S = ⊥`, the `Γ`-invariants of `K` are precisely the image of `K_Γ`.

## Main results

* `PadicComplex.exists_mem_fixedField_of_forall_smul_eq`: `j(Γ)`-invariants in `ℂ_p` lie in `K_Γ`.
* `PadicComplex.isUnit_iff_map_ne_zero_of_irreducible`: in a DVR with uniformizer `t`, a hom `θ`
  to a nontrivial ring with `θ t = 0` satisfies `IsUnit r ↔ θ r ≠ 0`.
* `PadicComplex.smul_algebraMap_zpow_of_cyclotomic_smul`: `Γ` scales `(t : K) ^ k` by `χ(j g) ^ k`.
* `PadicComplex.exists_unit_eq_sub_of_smul_sub_mem`: `x - a ∉ S` (`a ∈ K_Γ`) is a unit of `R`
  whose residue lies in `K_Γ`.
* `PadicComplex.exists_sub_mem_of_smul_sub_mem`: `g • x - x ∈ S` implies `x - ι a ∈ S` for some
  `a ∈ K_Γ`.
* `PadicComplex.forall_smul_eq_iff`: `x ∈ K` is `Γ`-invariant iff it lies in the image of `K_Γ`.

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
namespace PadicComplex
variable {p : ℕ} [Fact p.Prime]

/-- If `j : Γ →* Gal(PadicAlgCl p / ℚ_p)` has open image, every `x ∈ ℂ_p` fixed by `j(Γ)` lies
in `IntermediateField.fixedField j.range`. -/
theorem exists_mem_fixedField_of_forall_smul_eq {Γ : Type*} [Group Γ]
    (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (hj : Set.range j ∈ 𝓝 1)
    {x : ℂ_[p]} (hx : ∀ g : Γ, j g • x = x) :
    ∃ a ∈ IntermediateField.fixedField j.range, ((a : PadicAlgCl p) : ℂ_[p]) = x := by
  obtain ⟨a, rfl⟩ := mem_range_coe_iff_eventually_smul_eq.mpr
    (Filter.mem_of_superset hj fun _ ⟨g, hg⟩ ↦ hg ▸ hx g)
  refine ⟨a, fun σ ↦ UniformSpace.Completion.coe_injective (α := PadicAlgCl p) <| by
    obtain ⟨g, hg⟩ := σ.property
    rw [Subgroup.smul_def, ← hg, AlgEquiv.smul_def, ← UniformSpace.Completion.algEquiv_smul_coe,
      hx g], rfl⟩

/-- In a DVR `R` with uniformizer `t`, a ring hom `θ : R →+* F` to a nontrivial ring with
`θ t = 0` satisfies `IsUnit r ↔ θ r ≠ 0`. -/
theorem isUnit_iff_map_ne_zero_of_irreducible {R F : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Semiring F] [Nontrivial F]
    (θ : R →+* F) {t : R} (ht : Irreducible t) (ht_ker : θ t = 0) (r : R) :
    IsUnit r ↔ θ r ≠ 0 := by
  have hle : IsLocalRing.maximalIdeal R ≤ RingHom.ker θ := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht,
      Ideal.span_singleton_le_iff_mem]; exact ht_ker
  have hker := ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le (RingHom.ker_ne_top θ) hle).symm
  exact not_iff_not.mp <| (IsLocalRing.mem_maximalIdeal r).symm.trans
    (by rw [← hker, RingHom.mem_ker, not_not])

/-- If `g • t = ι (χ(j g)) * t`, then `g` scales `(algebraMap R K t) ^ k` by the image of
`χ(j g) ^ k` for every integer `k`. -/
theorem smul_algebraMap_zpow_of_cyclotomic_smul {R K Γ : Type*} [CommRing R] [Field K]
    [Algebra R K] [Group Γ] [MulSemiringAction Γ R] [MulSemiringAction Γ K]
    (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (ι : PadicAlgCl p →+* R) {t : R}
    (g : Γ) (k : ℤ) (hmap : ∀ (g : Γ) (r : R), g • algebraMap R K r = algebraMap R K (g • r))
    (ht_smul : ∀ g : Γ, g • t = ι (algebraMap ℚ_[p] (PadicAlgCl p)
      ((cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv : ℤ_[p]) : ℚ_[p])) * t) :
    g • (algebraMap R K t) ^ k = algebraMap R K (ι (algebraMap ℚ_[p] (PadicAlgCl p)
      (((cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv ^ k : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])))
      * (algebraMap R K t) ^ k := by
  let φ : ℤ_[p]ˣ →* Kˣ := Units.map (((algebraMap R K).comp ι).comp
    ((algebraMap ℚ_[p] (PadicAlgCl p)).comp (algebraMap ℤ_[p] ℚ_[p]))).toMonoidHom
  have h1 : g • algebraMap R K t = (φ (cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv) : K)
      * algebraMap R K t := by rw [hmap, ht_smul, map_mul]; rfl
  have hφ : g • (algebraMap R K t) ^ k = (g • algebraMap R K t) ^ k :=
    map_zpow₀ (MulSemiringAction.toRingHom Γ K g) (algebraMap R K t) k
  rw [hφ, h1, mul_zpow, ← Units.val_zpow_eq_zpow_val, ← map_zpow]; rfl

section DeRhamInvariants
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ R] [MulSemiringAction Γ K]
  (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (hj : Set.range j ∈ 𝓝 1)
  (hmap : ∀ (g : Γ) (r : R), g • algebraMap R K r = algebraMap R K (g • r))
  (θ : R →+* ℂ_[p]) (hθ_smul : ∀ (g : Γ) (r : R), θ (g • r) = j g • θ r)
  (ι : PadicAlgCl p →+* R) (hθ_ι : ∀ a : PadicAlgCl p, θ (ι a) = a)
  (hι_smul : ∀ (g : Γ) (a : PadicAlgCl p), g • ι a = ι (j g a))
  {t : R} (ht : Irreducible t) (ht_ker : θ t = 0)
  (ht_smul : ∀ g : Γ, g • t = ι (algebraMap ℚ_[p] (PadicAlgCl p)
    ((cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv : ℤ_[p]) : ℚ_[p])) * t)
include hj hmap hθ_smul hθ_ι hι_smul ht ht_ker ht_smul

/-- If `g • x - x ∈ S` for every `g : Γ` and `a ∈ K_Γ` satisfies `x - a ∉ S`, then `x - a` is a
unit of `R` whose residue `θ(x - a)` lies in `K_Γ`. -/
theorem exists_unit_eq_sub_of_smul_sub_mem (S : Submodule R K) {x : K}
    (hx : ∀ g : Γ, g • x - x ∈ S) {a : PadicAlgCl p}
    (ha_fix : a ∈ IntermediateField.fixedField j.range) (ha : x - algebraMap R K (ι a) ∉ S) :
    ∃ u : Rˣ, x - algebraMap R K (ι a) = algebraMap R K u ∧
      ∃ b ∈ IntermediateField.fixedField j.range, θ u = ((b : PadicAlgCl p) : ℂ_[p]) := by
  have ha_smul : ∀ g : Γ, g • algebraMap R K (ι a) = algebraMap R K (ι a) := fun g ↦ by
    rw [hmap, hι_smul]; exact congrArg (fun z ↦ algebraMap R K (ι z)) (ha_fix ⟨j g, g, rfl⟩)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
    (K := K) ht (fun (h0 : x - algebraMap R K (ι a) = 0) ↦ ha (h0 ▸ S.zero_mem))
  let c : Γ → R := fun g ↦ ι (algebraMap ℚ_[p] (PadicAlgCl p)
    (((cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv ^ n : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]))
  have h_nonunit : ∀ g : Γ, ¬ IsUnit (c g * (g • (u : R)) - (u : R)) := fun g hunit ↦ by
    apply ha; rw [hu]
    refine S.smul_mem u ((S.smul_mem_iff_of_isUnit hunit).mp ?_)
    have hdiff : g • x - x = (c g * (g • (u : R)) - (u : R)) • (algebraMap R K t) ^ n := by
      have hx_eq : x = algebraMap R K (ι a) + u • (algebraMap R K t) ^ n :=
        (eq_add_of_sub_eq hu).trans (add_comm _ _)
      conv_lhs => rw [hx_eq]
      rw [smul_add, ha_smul, add_sub_add_left_eq_sub, Units.smul_def, Algebra.smul_def, smul_mul',
        hmap, smul_algebraMap_zpow_of_cyclotomic_smul j ι g n hmap ht_smul, ← mul_assoc,
        Algebra.smul_def, map_sub, map_mul, sub_mul, mul_comm (algebraMap R K (g • (u : R)))]
    simpa only [hdiff] using hx g
  have h_res : ∀ g : Γ, twist n (j g).toRingEquiv * j g • θ u = θ u := fun g ↦ by
    have h0 := not_ne_iff.mp
      ((isUnit_iff_map_ne_zero_of_irreducible θ ht ht_ker _).not.mp (h_nonunit g))
    rw [map_sub, map_mul, hθ_ι, hθ_smul, sub_eq_zero, coe_eq,
    ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], ← twist_def] at h0; exact h0
  obtain rfl : n = 0 := by
    by_contra hn
    exact (isUnit_iff_map_ne_zero_of_irreducible θ ht ht_ker u).mp u.isUnit <|
      eq_zero_of_eventually_twist_mul_smul_eq hn <|
        Filter.mem_of_superset hj fun _ ⟨g, hg⟩ ↦ by subst hg; simpa [twist_zero] using h_res g
  obtain ⟨b, hb, hbu⟩ := exists_mem_fixedField_of_forall_smul_eq j hj fun g ↦ by
    simpa [twist_zero] using h_res g
  exact ⟨u, by simpa [Units.smul_def, Algebra.smul_def] using hu, b, hb, hbu.symm⟩

/-- **Galois invariants of a de Rham-type DVR modulo an `R`-submodule.** If `g • x - x ∈ S` for
every `g : Γ`, then `x - algebraMap R K (ι a) ∈ S` for some `a ∈ K_Γ`. -/
theorem exists_sub_mem_of_smul_sub_mem (S : Submodule R K) {x : K}
    (hx : ∀ g : Γ, g • x - x ∈ S) :
    ∃ a ∈ IntermediateField.fixedField j.range, x - algebraMap R K (ι a) ∈ S := by
  by_contra! hS
  obtain ⟨u, hu, a, ha, hres⟩ := exists_unit_eq_sub_of_smul_sub_mem j hj hmap θ hθ_smul ι hθ_ι
    hι_smul ht ht_ker ht_smul S hx (zero_mem _) (hS 0 (zero_mem _))
  obtain ⟨v, hv, -⟩ := exists_unit_eq_sub_of_smul_sub_mem j hj hmap θ hθ_smul ι hθ_ι
    hι_smul ht ht_ker ht_smul S hx ha (hS a ha)
  have huv : (u : R) - ι a = v :=
    IsFractionRing.injective R K <| by rw [map_sub, ← hv, ← hu]; simp
  exact (isUnit_iff_map_ne_zero_of_irreducible θ ht ht_ker _).mp (huv ▸ v.isUnit)
    (by rw [map_sub, hres, hθ_ι, sub_self])

/-- An element of `K` is fixed by `Γ` iff it lies in the image of `K_Γ`. -/
theorem forall_smul_eq_iff {x : K} :
    (∀ g : Γ, g • x = x) ↔ ∃ a ∈ IntermediateField.fixedField j.range, x = algebraMap R K (ι a) :=
  ⟨fun hx ↦ by
      obtain ⟨a, ha, hmem⟩ := exists_sub_mem_of_smul_sub_mem j hj hmap θ hθ_smul ι hθ_ι
        hι_smul ht ht_ker ht_smul ⊥ fun g ↦ by rw [hx g, sub_self]; exact zero_mem _
      exact ⟨a, ha, sub_eq_zero.mp ((Submodule.mem_bot R).mp hmem)⟩,
    fun ⟨a, ha, hx⟩ g ↦ by
      rw [hx, hmap, hι_smul]; exact congrArg (fun z ↦ algebraMap R K (ι z)) (ha ⟨j g, g, rfl⟩)⟩

end DeRhamInvariants
end PadicComplex
