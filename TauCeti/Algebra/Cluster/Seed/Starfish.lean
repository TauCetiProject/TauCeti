/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.UpperBound
public import TauCeti.AlgebraicGeometry.Cluster.FiniteLaurentFamily
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.SerreCondition.Normal
import Mathlib.Algebra.MvPolynomial.Division

/-!
# The Starfish lemma and classical algebra realizations

Let `R` be a Noetherian domain with fraction field `F`, `C ⊆ R` a coefficient subsemiring, and
`s` a realized cluster seed at unit parameter in `F` whose initial mutable coordinates `x_i` and
one-step replacements `x'_i` belong to `R`, with the selected frozen inverses `S` invertible in `R`.
The *star* of charts consists of the initial chart and the adjacent charts at each mutable
direction `k` where `x'_k ≠ 0`. Each chart in the star embeds into `R[a⁻¹]` for the product `a`
of its mutable coordinates, so the complement of the corresponding principal opens `D(a)` inside
`Spec R` is the union of the common zero loci `V(x_i, x_j)` (`i ≠ j`) and `V(x_i, x'_i)`.

When every prime outside this star open has local ring of depth at least two — in particular,
when `R` satisfies Serre's condition `(S₂)` (or is normal) and no height-one prime contains both
members of any pair `(x_i, x_j)` (`i ≠ j`) or `(x_i, x'_i)` — Hartogs extension gives
`s.upperBound S ≤ R` inside `F` (`TauCeti.Seed.upperBound_le_of_starfish`). When `R` is generated
over `C` by elements lying in `s.upperBound S`, this yields an isomorphism `s.upperBound S ≃ₐ[C] R`.

## Main results

* `TauCeti.Seed.chartAlgebra_le_adjoin_inv`: a chart whose mutable coordinates divide `a` and whose
  selected frozen coordinates are units in `R` lies in `R[a⁻¹]`.
* `TauCeti.Seed.starfishOpen`: the union of the principal opens of the initial and adjacent charts.
* `TauCeti.Seed.upperBound_le_of_two_le_depth`: Starfish inclusion under the depth-two hypothesis.
* `TauCeti.Seed.upperBound_le_of_starfish`: the `(S₂)` Starfish lemma.
* `TauCeti.Seed.upperBound_le_of_starfish_of_isIntegrallyClosed`: the normal Noetherian case.
* `TauCeti.Seed.upperBoundToRing` and `TauCeti.Seed.upperBoundEquivOfAdjoinEqTop`: algebra
  realization and equality criterion when generators of `R` lie in the upper bound.

## References

* S. Fomin, L. Williams and A. Zelevinsky, *Introduction to Cluster Algebras*, Chapter 6, §6.4
  (Proposition 6.4.1 and Remark 6.4.4).
* [Stacks Project, Lemma 10.157.4](https://stacks.math.columbia.edu/tag/031S).
-/

public section

open _root_.AlgebraicGeometry IsLocalRing

namespace TauCeti.Seed

section ChartInclusion

variable {𝕂 C R F I K : Type*} [CommMonoidWithZero 𝕂] [CommSemiring C] [CommRing R] [Field F]
  [Algebra C R] [Algebra C F] [Algebra R F] [IsScalarTower C R F]
  [Fintype I] [DecidableEq I] {c : CoefficientSystem 𝕂 C} {row : K ↪ I}

/-- A seed chart over `C` in `F` whose coordinates come from `x : I → R`, with selected frozen
coordinates invertible in `R` and all mutable coordinates dividing `a ∈ R` (nonzero in `F`), lies
inside `R[a⁻¹]`. -/
theorem chartAlgebra_le_adjoin_inv (s : Seed c row (1 : Cˣ) F)
    (S : Set {i : I // i ∉ Set.range row}) (x : I → R)
    (hx : ∀ i, algebraMap R F (x i) = (s.chart.monomial (Finsupp.single i 1) : F))
    (hS : ∀ j ∈ S, IsUnit (x j)) {a : R} (ha0 : algebraMap R F a ≠ 0)
    (ha : ∀ k : K, x (row k) ∣ a) :
    s.chartAlgebra S ≤ (Algebra.adjoin R {(algebraMap R F a)⁻¹}).restrictScalars C := by
  refine (s.chartAlgebra_le_iff S _).mpr ⟨?_, ?_, ?_⟩
  · intro i
    rw [← hx i]
    exact Subalgebra.algebraMap_mem (Algebra.adjoin R {(algebraMap R F a)⁻¹}) (x i)
  · intro k
    obtain ⟨b, hb⟩ := ha k
    have hxk : (s.chart.monomial (Finsupp.single (row k) 1) : F) ≠ 0 := Units.ne_zero _
    have hinv : (((s.chart.monomial (Finsupp.single (row k) 1))⁻¹ : Fˣ) : F) =
        algebraMap R F b * (algebraMap R F a)⁻¹ := by
      apply mul_left_cancel₀ hxk
      rw [Units.mul_inv, ← mul_assoc, ← hx (row k), ← map_mul, ← hb, mul_inv_cancel₀ ha0]
    rw [hinv]
    exact Subalgebra.mul_mem (Algebra.adjoin R {(algebraMap R F a)⁻¹})
      (Subalgebra.algebraMap_mem _ b) (Algebra.subset_adjoin (Set.mem_singleton _))
  · intro j hj
    obtain ⟨u, hu⟩ := hS j hj
    have hinv : (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Fˣ) : F) =
        algebraMap R F (u⁻¹ : Rˣ) := by
      apply mul_left_cancel₀ (Units.ne_zero (s.chart.monomial (Finsupp.single j.val 1)))
      rw [Units.mul_inv, ← hx j.val, ← hu, ← map_mul, Units.mul_inv, map_one]
    rw [hinv]
    exact Subalgebra.algebraMap_mem (Algebra.adjoin R {(algebraMap R F a)⁻¹}) (u⁻¹ : Rˣ)

end ChartInclusion

section StarfishOpen

variable {R I K : Type*} [CommRing R] [Fintype K] [DecidableEq K]

/-- The union of the principal opens in `Spec R` where the product of initial mutable coordinates,
or of the `k`-th adjacent cluster's mutable coordinates, does not vanish. -/
noncomputable def starfishOpen (row : K ↪ I) (x : I → R) (x' : K → R) :
    TopologicalSpace.Opens (PrimeSpectrum R) :=
  PrimeSpectrum.basicOpen (∏ k : K, x (row k)) ⊔
    ⨆ k : K, PrimeSpectrum.basicOpen (x' k * ∏ j ∈ Finset.univ.erase k, x (row j))

/-- Unfolds `starfishOpen`. -/
theorem starfishOpen_def (row : K ↪ I) (x : I → R) (x' : K → R) :
    starfishOpen row x x' = PrimeSpectrum.basicOpen (∏ k : K, x (row k)) ⊔
      ⨆ k : K, PrimeSpectrum.basicOpen (x' k * ∏ j ∈ Finset.univ.erase k, x (row j)) :=
  (rfl)

/-- Membership in `starfishOpen` means avoiding either the initial mutable product or some
adjacent mutable product. -/
@[simp]
theorem mem_starfishOpen_iff (row : K ↪ I) (x : I → R) (x' : K → R) (p : PrimeSpectrum R) :
    p ∈ starfishOpen row x x' ↔
      (∏ k : K, x (row k)) ∉ p.asIdeal ∨
        ∃ k : K, x' k * ∏ j ∈ Finset.univ.erase k, x (row j) ∉ p.asIdeal := by
  simp only [starfishOpen_def, TopologicalSpace.Opens.mem_sup, TopologicalSpace.Opens.mem_iSup,
    PrimeSpectrum.mem_basicOpen]

/-- In rank zero, `starfishOpen` is the whole spectrum. -/
@[simp]
theorem starfishOpen_of_isEmpty [IsEmpty K] (row : K ↪ I) (x : I → R) (x' : K → R) :
    starfishOpen row x x' = ⊤ := by
  ext p
  simp only [SetLike.mem_coe, TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true,
    mem_starfishOpen_iff]
  refine Or.inl ?_
  simpa using p.isPrime.one_notMem

/-- A prime lies outside `starfishOpen` exactly when it contains two distinct initial mutable
coordinates or an initial mutable coordinate together with its exchange replacement. -/
theorem notMem_starfishOpen_iff (row : K ↪ I) (x : I → R) (x' : K → R) (p : PrimeSpectrum R) :
    p ∉ starfishOpen row x x' ↔
      (∃ i j : K, i ≠ j ∧ x (row i) ∈ p.asIdeal ∧ x (row j) ∈ p.asIdeal) ∨
        (∃ k : K, x (row k) ∈ p.asIdeal ∧ x' k ∈ p.asIdeal) := by
  rw [mem_starfishOpen_iff, not_or, not_not, not_exists]
  simp only [not_not]
  constructor
  · rintro ⟨hprod, hadj⟩
    obtain ⟨k, _, hxk⟩ := (p.isPrime.prod_mem_iff).mp hprod
    rcases p.isPrime.mem_or_mem (hadj k) with hxk' | hrest
    · exact Or.inr ⟨k, hxk, hxk'⟩
    · obtain ⟨j, hj, hxj⟩ := (p.isPrime.prod_mem_iff).mp hrest
      exact Or.inl ⟨k, j, (Finset.mem_erase.mp hj).1.symm, hxk, hxj⟩
  · have hprod_of : ∀ k, x (row k) ∈ p.asIdeal → (∏ m : K, x (row m)) ∈ p.asIdeal := fun k hk ↦
      p.asIdeal.mem_of_dvd (Finset.dvd_prod_of_mem (fun m ↦ x (row m)) (Finset.mem_univ k)) hk
    rintro (⟨i, j, hij, hi, hj⟩ | ⟨k, hk, hk'⟩)
    · refine ⟨hprod_of i hi, fun m ↦ p.asIdeal.mul_mem_left _ ?_⟩
      by_cases hmi : m = i
      · subst hmi
        exact p.asIdeal.mem_of_dvd
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)) hj
      · exact p.asIdeal.mem_of_dvd
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hmi, Finset.mem_univ i⟩)) hi
    · refine ⟨hprod_of k hk, fun m ↦ ?_⟩
      by_cases hmk : m = k
      · subst hmk
        exact p.asIdeal.mul_mem_right _ hk'
      · exact p.asIdeal.mul_mem_left _ (p.asIdeal.mem_of_dvd
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hmk, Finset.mem_univ k⟩)) hk)

/-- The complement of `starfishOpen` is the union of the pairwise common zero loci `V(x_i, x_j)`
and the exchange common zero loci `V(x_i, x'_i)`. -/
theorem compl_starfishOpen_eq_zeroLocus (row : K ↪ I) (x : I → R) (x' : K → R) :
    (starfishOpen row x x' : Set (PrimeSpectrum R))ᶜ =
      (⋃ (i : K) (j : K) (_ : i ≠ j), PrimeSpectrum.zeroLocus {x (row i), x (row j)}) ∪
        (⋃ k : K, PrimeSpectrum.zeroLocus {x (row k), x' k}) := by
  ext p
  rw [Set.mem_compl_iff, SetLike.mem_coe, notMem_starfishOpen_iff]
  simp only [Set.mem_union, Set.mem_iUnion, PrimeSpectrum.mem_zeroLocus, Set.insert_subset_iff,
    Set.singleton_subset_iff, SetLike.mem_coe, exists_prop]

private lemma starfishOpen_eq_iSup_option (row : K ↪ I) (x : I → R) (x' : K → R) :
    let a : Option {k : K // x' k ≠ 0} → R := fun
      | none => ∏ k : K, x (row k)
      | some k => x' k.val * ∏ j ∈ Finset.univ.erase k.val, x (row j)
    ⨆ t, PrimeSpectrum.basicOpen (a t) = starfishOpen row x x' := by
  intro a
  ext p
  simp only [SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup, mem_starfishOpen_iff,
    PrimeSpectrum.mem_basicOpen, Option.exists]
  constructor
  · rintro (h0 | ⟨⟨k, _⟩, hk⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨k, hk⟩
  · rintro (h0 | ⟨k, hk⟩)
    · exact Or.inl h0
    · have hxk : x' k ≠ 0 := by
        intro h0'
        rw [h0', zero_mul] at hk
        exact hk p.asIdeal.zero_mem
      exact Or.inr ⟨⟨k, hxk⟩, hk⟩

end StarfishOpen

section Starfish

variable {𝕂 C R F I K : Type*} [CommMonoidWithZero 𝕂] [CommSemiring C] [CommRing R]
  [IsNoetherianRing R] [Field F] [Algebra C R] [Algebra C F] [Algebra R F]
  [IsScalarTower C R F] [IsFractionRing R F] [Fintype I] [DecidableEq I]

omit [IsNoetherianRing R] in
private lemma adjacent_chartAlgebra_le_adjoin_inv [Fintype K] [DecidableEq K]
    {c : CoefficientSystem 𝕂 C} (s : Seed c row (1 : Cˣ) F)
    (S : Set {i : I // i ∉ Set.range row}) (x : I → R) (x' : K → R)
    (hx : ∀ i, algebraMap R F (x i) = (s.chart.monomial (Finsupp.single i 1) : F))
    (hx' : ∀ k, algebraMap R F (x' k) = s.exchangeElement k)
    (hS : ∀ j ∈ S, IsUnit (x j)) (k : K) (hk : x' k ≠ 0)
    (haF : algebraMap R F (x' k * ∏ j ∈ Finset.univ.erase k, x (row j)) ≠ 0) :
    s.upperBound S ≤
      (Algebra.adjoin R
        {(algebraMap R F (x' k * ∏ j ∈ Finset.univ.erase k, x (row j)))⁻¹}).restrictScalars C := by
  have hxk : algebraMap R F (x' k) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hk
  have hE : IsUnit (s.exchangeElement k) := by
    rw [← hx' k]
    exact isUnit_iff_ne_zero.mpr hxk
  obtain ⟨t, ht⟩ := (s.exists_isMutation_iff k).mpr hE
  let y : I → R := fun i ↦ if i = row k then x' k else x i
  have hy : ∀ i, algebraMap R F (y i) = (t.chart.monomial (Finsupp.single i 1) : F) := by
    intro i
    by_cases hi : i = row k
    · subst hi
      simp [y, hx' k, ht.coordinate_eq]
    · simp [y, hi, hx i, ht.coordinate_eq_of_ne i hi]
  have hyS : ∀ j ∈ S, IsUnit (y j) := fun j hj ↦ by
    have hne : j.val ≠ row k := fun h ↦ j.property ⟨k, h.symm⟩
    simpa [y, hne] using hS j hj
  have hya : ∀ m : K, y (row m) ∣ x' k * ∏ j ∈ Finset.univ.erase k, x (row j) := fun m ↦ by
    by_cases hm : m = k
    · subst hm
      simp [y]
    · simpa [y, row.injective.ne hm] using dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)) (x' k)
  exact (ht.upperBound_le_chartAlgebra S).trans
    (t.chartAlgebra_le_adjoin_inv S y hy hyS haF hya)

/-- **Starfish lemma under depth at least two.** Let `R` be a Noetherian ring with fraction field
`F` and coefficient subsemiring `C`. If the initial coordinates and their one-step replacements
belong to `R`, the selected frozen coordinates are units in `R`, and every prime outside
`starfishOpen row x x'` has local ring of depth at least two, then `s.upperBound S ≤ R` inside
`F`. -/
theorem upperBound_le_of_two_le_depth [Fintype K] [DecidableEq K]
    {c : CoefficientSystem 𝕂 C} (s : Seed c row (1 : Cˣ) F)
    (S : Set {i : I // i ∉ Set.range row}) (x : I → R) (x' : K → R)
    (hx : ∀ i, algebraMap R F (x i) = (s.chart.monomial (Finsupp.single i 1) : F))
    (hx' : ∀ k, algebraMap R F (x' k) = s.exchangeElement k)
    (hS : ∀ j ∈ S, IsUnit (x j))
    (hdepth : ∀ p : PrimeSpectrum R, p ∉ starfishOpen row x x' →
      2 ≤ depth (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal))) :
    s.upperBound S ≤ (IsScalarTower.toAlgHom C R F).range := by
  have : IsDomain R :=
    (IsFractionRing.isDomain_iff_isField (R := R) (K := F)).mpr (Field.toIsField F)
  have hfx : ∀ i, algebraMap R F (x i) ≠ 0 := fun i ↦ hx i ▸ Units.ne_zero _
  have hx_ne : ∀ i, x i ≠ 0 := fun i h0 ↦ hfx i (by simp [h0])
  let a : Option {k : K // x' k ≠ 0} → R := fun
    | none => ∏ k : K, x (row k)
    | some k => x' k.val * ∏ j ∈ Finset.univ.erase k.val, x (row j)
  have ha : ∀ t, a t ≠ 0 := by
    rintro (_ | ⟨k, hk⟩)
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hx_ne (row k)
    · exact mul_ne_zero hk (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx_ne (row j))
  have haF : ∀ t, algebraMap R F (a t) ≠ 0 := fun t ↦
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (ha t)
  have hint := TauCeti.iInf_adjoin_inv_eq_range_of_two_le_depth (F := F) a ha fun p hp ↦
    hdepth p ((starfishOpen_eq_iSup_option row x x') ▸ hp)
  have hle : ∀ t, s.upperBound S ≤
      (Algebra.adjoin R {(algebraMap R F (a t))⁻¹}).restrictScalars C := by
    rintro (_ | ⟨k, hk⟩)
    · exact (s.upperBound_le_chartAlgebra S).trans
        (s.chartAlgebra_le_adjoin_inv S x hx hS (haF none)
          fun k ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
    · exact adjacent_chartAlgebra_le_adjoin_inv s S x x' hx hx' hS k hk (haF (some ⟨k, hk⟩))
  intro z hz
  have hmem : z ∈ ⨅ t, Algebra.adjoin R {(algebraMap R F (a t))⁻¹} :=
    Algebra.mem_iInf.mpr fun t ↦ hle t hz
  rw [hint] at hmem
  simpa only [AlgHom.mem_range, Algebra.ofId_apply, IsScalarTower.coe_toAlgHom'] using hmem

/-- **Starfish lemma (`S₂` case).** Let `R` be a Noetherian domain satisfying Serre's condition
`(S₂)`, with fraction field `F` and coefficient subsemiring `C`. If the initial coordinates `x_i`
and their one-step replacements `x'_k` belong to `R`, the selected frozen coordinates `S` are units
in `R`, and no height-one prime contains both members of any pair `(x_i, x_j)` (`i ≠ j`) or
`(x_k, x'_k)`, then `s.upperBound S ≤ R` inside `F`. -/
theorem upperBound_le_of_starfish [DecidableEq K]
    {c : CoefficientSystem 𝕂 C} (s : Seed c row (1 : Cˣ) F)
    (S : Set {i : I // i ∉ Set.range row}) (hS₂ : Module.SatisfiesSerreS 2 R R)
    (x : I → R) (x' : K → R)
    (hx : ∀ i, algebraMap R F (x i) = (s.chart.monomial (Finsupp.single i 1) : F))
    (hx' : ∀ k, algebraMap R F (x' k) = s.exchangeElement k)
    (hS : ∀ j ∈ S, IsUnit (x j))
    (hcover : ∀ p : Ideal R, p.IsPrime → p.height = 1 →
      (∀ i j : K, i ≠ j → x (row i) ∉ p ∨ x (row j) ∉ p) ∧
      (∀ i, x (row i) ∉ p ∨ x' i ∉ p)) :
    s.upperBound S ≤ (IsScalarTower.toAlgHom C R F).range := by
  have : IsDomain R :=
    (IsFractionRing.isDomain_iff_isField (R := R) (K := F)).mpr (Field.toIsField F)
  have : Finite K := Finite.of_injective row row.injective
  let : Fintype K := Fintype.ofFinite K
  have hx_ne : ∀ i, x i ≠ 0 := fun i h0 ↦
    Units.ne_zero (s.chart.monomial (Finsupp.single i 1)) (by rw [← hx i, h0, map_zero])
  have hbot : (⊥ : PrimeSpectrum R) ∈ starfishOpen row x x' := by
    rw [mem_starfishOpen_iff]
    refine Or.inl ?_
    simpa [PrimeSpectrum.asIdeal_bot] using Finset.prod_ne_zero_iff.mpr fun k _ ↦ hx_ne (row k)
  refine s.upperBound_le_of_two_le_depth S x x' hx hx' hS
    (TauCeti.two_le_depth_of_satisfiesSerreS_two_of_forall_height_eq_one hS₂ _ hbot
      fun p hp hp1 ↦ ?_)
  by_contra hnot
  obtain ⟨hpair, hexch⟩ := hcover p hp hp1
  rcases (notMem_starfishOpen_iff row x x' ⟨p, hp⟩).mp hnot with
    ⟨i, j, hij, hi, hj⟩ | ⟨k, hk, hk'⟩
  · exact (hpair i j hij).elim (fun h ↦ h hi) (fun h ↦ h hj)
  · exact (hexch k).elim (fun h ↦ h hk) (fun h ↦ h hk')

/-- **Starfish lemma (normal Noetherian case).** For a Noetherian integrally closed domain `R`,
the height-one coprimality hypothesis implies `s.upperBound S ≤ R` inside `Frac(R)`. -/
theorem upperBound_le_of_starfish_of_isIntegrallyClosed [DecidableEq K]
    [IsIntegrallyClosed R] {c : CoefficientSystem 𝕂 C} (s : Seed c row (1 : Cˣ) F)
    (S : Set {i : I // i ∉ Set.range row}) (x : I → R) (x' : K → R)
    (hx : ∀ i, algebraMap R F (x i) = (s.chart.monomial (Finsupp.single i 1) : F))
    (hx' : ∀ k, algebraMap R F (x' k) = s.exchangeElement k)
    (hS : ∀ j ∈ S, IsUnit (x j))
    (hcover : ∀ p : Ideal R, p.IsPrime → p.height = 1 →
      (∀ i j : K, i ≠ j → x (row i) ∉ p ∨ x (row j) ∉ p) ∧
      (∀ i, x (row i) ∉ p ∨ x' i ∉ p)) :
    s.upperBound S ≤ (IsScalarTower.toAlgHom C R F).range := by
  have : IsDomain R :=
    (IsFractionRing.isDomain_iff_isField (R := R) (K := F)).mpr (Field.toIsField F)
  have hS₂ := TauCeti.satisfiesSerreS_two_of_forall_isIntegrallyClosed
    (TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed R)
  exact s.upperBound_le_of_starfish S hS₂ x x' hx hx' hS hcover

end Starfish

section Realization

variable {𝕂 C R B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring C] [CommRing R]
  [Semiring B] [Algebra C R] [Algebra C B] [Algebra R B] [IsScalarTower C R B]
  [Fintype I] [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 C} {row : K ↪ I}
  {u : Cˣ}

/-- Restricting the ambient inclusion `R → B` when `s.upperBound S ≤ range (R → B)` gives an
injective `C`-algebra homomorphism `s.upperBound S →ₐ[C] R`. -/
noncomputable def upperBoundToRing (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row})
    (hinj : Function.Injective (algebraMap R B))
    (hle : s.upperBound S ≤ (IsScalarTower.toAlgHom C R B).range) :
    s.upperBound S →ₐ[C] R :=
  ((AlgEquiv.ofInjective (IsScalarTower.toAlgHom C R B) hinj).symm.toAlgHom).comp
    (Subalgebra.inclusion hle)

/-- Applying `algebraMap R B` after `upperBoundToRing` recovers the subtype inclusion into `B`. -/
@[simp]
theorem algebraMap_upperBoundToRing (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row})
    (hinj : Function.Injective (algebraMap R B))
    (hle : s.upperBound S ≤ (IsScalarTower.toAlgHom C R B).range)
    (z : s.upperBound S) :
    algebraMap R B (s.upperBoundToRing S hinj hle z) = z :=
  congrArg Subtype.val <|
    AlgEquiv.apply_symm_apply (AlgEquiv.ofInjective (IsScalarTower.toAlgHom C R B) hinj)
      ⟨z, hle z.property⟩

/-- `upperBoundToRing` is injective. -/
theorem upperBoundToRing_injective (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row})
    (hinj : Function.Injective (algebraMap R B))
    (hle : s.upperBound S ≤ (IsScalarTower.toAlgHom C R B).range) :
    Function.Injective (s.upperBoundToRing S hinj hle) := by
  intro x y hxy
  apply Subtype.ext
  have := congrArg (algebraMap R B) hxy
  simpa only [algebraMap_upperBoundToRing] using this

/-- On an initial coordinate `x_i ∈ R`, `upperBoundToRing` evaluates to `x_i`. -/
theorem upperBoundToRing_coordinate (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row})
    (hinj : Function.Injective (algebraMap R B))
    (hle : s.upperBound S ≤ (IsScalarTower.toAlgHom C R B).range)
    {i : I} {r : R} (hr : algebraMap R B r = (s.chart.monomial (Finsupp.single i 1) : B)) :
    s.upperBoundToRing S hinj hle
      ⟨(s.chart.monomial (Finsupp.single i 1) : B), s.coordinate_mem_upperBound S i⟩ = r :=
  hinj ((s.algebraMap_upperBoundToRing S hinj hle _).trans hr.symm)

/-- If a `C`-algebra generating set of `R` lies in `s.upperBound S`, and `s.upperBound S ≤ R`,
then `s.upperBound S` equals the image of `R` in `B`. -/
theorem upperBound_eq_range_of_adjoin_eq_top (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row})
    (hle : s.upperBound S ≤ (IsScalarTower.toAlgHom C R B).range)
    {T : Set R} (hT : Algebra.adjoin C T = ⊤)
    (hmem : ∀ r ∈ T, algebraMap R B r ∈ s.upperBound S) :
    s.upperBound S = (IsScalarTower.toAlgHom C R B).range := by
  refine le_antisymm hle ?_
  rintro _ ⟨r, rfl⟩
  have hr : r ∈ Algebra.adjoin C T := hT ▸ Algebra.mem_top
  refine Algebra.adjoin_induction ?_ (fun c ↦ ?_) (fun _ _ _ _ ha hb ↦ ?_)
    (fun _ _ _ _ ha hb ↦ ?_) hr
  · exact fun x hx ↦ hmem x hx
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IsScalarTower.coe_toAlgHom',
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem (s.upperBound S) c
  · simp only [map_add] at ha hb ⊢
    exact Subalgebra.add_mem _ ha hb
  · simp only [map_mul] at ha hb ⊢
    exact Subalgebra.mul_mem _ ha hb

/-- When `s.upperBound S ≤ R` and a `C`-algebra generating set of `R` lies in `s.upperBound S`,
the upper bound is isomorphic to `R` as a `C`-algebra. -/
noncomputable def upperBoundEquivOfAdjoinEqTop (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row})
    (hinj : Function.Injective (algebraMap R B))
    (hle : s.upperBound S ≤ (IsScalarTower.toAlgHom C R B).range)
    {T : Set R} (hT : Algebra.adjoin C T = ⊤)
    (hmem : ∀ r ∈ T, algebraMap R B r ∈ s.upperBound S) :
    s.upperBound S ≃ₐ[C] R :=
  AlgEquiv.ofBijective (s.upperBoundToRing S hinj hle)
    ⟨s.upperBoundToRing_injective S hinj hle, fun r ↦ by
      have hr : algebraMap R B r ∈ s.upperBound S :=
        (s.upperBound_eq_range_of_adjoin_eq_top S hle hT hmem).symm ▸ ⟨r, rfl⟩
      exact ⟨⟨algebraMap R B r, hr⟩, hinj (s.algebraMap_upperBoundToRing S hinj hle _)⟩⟩

/-- Applying `upperBoundEquivOfAdjoinEqTop` agrees with `upperBoundToRing`. -/
@[simp]
theorem coe_upperBoundEquivOfAdjoinEqTop (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row})
    (hinj : Function.Injective (algebraMap R B))
    (hle : s.upperBound S ≤ (IsScalarTower.toAlgHom C R B).range)
    {T : Set R} (hT : Algebra.adjoin C T = ⊤)
    (hmem : ∀ r ∈ T, algebraMap R B r ∈ s.upperBound S) (z : s.upperBound S) :
    s.upperBoundEquivOfAdjoinEqTop S hinj hle hT hmem z = s.upperBoundToRing S hinj hle z :=
  (rfl)

/-- The inverse of `upperBoundEquivOfAdjoinEqTop` sends `r ∈ R` to its image in `B`. -/
@[simp]
theorem coe_upperBoundEquivOfAdjoinEqTop_symm (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row})
    (hinj : Function.Injective (algebraMap R B))
    (hle : s.upperBound S ≤ (IsScalarTower.toAlgHom C R B).range)
    {T : Set R} (hT : Algebra.adjoin C T = ⊤)
    (hmem : ∀ r ∈ T, algebraMap R B r ∈ s.upperBound S) (r : R) :
    ((s.upperBoundEquivOfAdjoinEqTop S hinj hle hT hmem).symm r : B) = algebraMap R B r := by
  have h := s.algebraMap_upperBoundToRing S hinj hle
    ((s.upperBoundEquivOfAdjoinEqTop S hinj hle hT hmem).symm r)
  rw [← coe_upperBoundEquivOfAdjoinEqTop (hT := hT) (hmem := hmem),
    AlgEquiv.apply_symm_apply] at h
  exact h.symm

end Realization

section Examples

-- Rank zero: `starfishOpen` is the whole spectrum.
example {R I : Type*} [CommRing R] (row : Empty ↪ I) (x : I → R) (x' : Empty → R) :
    starfishOpen row x x' = ⊤ :=
  starfishOpen_of_isEmpty row x x'

-- In `R = ℚ[X, Y]`, `D(X) ⊔ D(Y)` misses only `(X, Y)`, which has height two, so
-- `R[X⁻¹] ∩ R[Y⁻¹] = R` inside `Frac(R)`.
example :
    ⨅ i : Fin 2, Algebra.adjoin (MvPolynomial (Fin 2) ℚ)
      {(algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
        (MvPolynomial.X i))⁻¹} =
      (Algebra.ofId (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))).range := by
  refine TauCeti.iInf_adjoin_inv_eq_range_of_satisfiesSerreS_two
    (TauCeti.satisfiesSerreS_two_of_forall_isIntegrallyClosed
      (TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed
        (MvPolynomial (Fin 2) ℚ)))
    (fun i : Fin 2 ↦ MvPolynomial.X i) (fun i ↦ MvPolynomial.X_ne_zero i)
    fun p hp hp1 ↦ ?_
  by_contra hnot
  push Not at hnot
  let q : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {MvPolynomial.X 0}
  have hq_prime : q.IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0)).mpr MvPolynomial.prime_X
  have hbot_lt_q : (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) < q :=
    lt_of_le_of_ne bot_le fun h ↦ MvPolynomial.X_ne_zero (0 : Fin 2) <| by
      have hx0 : MvPolynomial.X (0 : Fin 2) ∈ q := Ideal.subset_span (Set.mem_singleton _)
      rw [← h] at hx0
      exact Ideal.mem_bot.mp hx0
  have hq_lt_p : q < p := by
    refine lt_of_le_of_ne (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hnot 0))) fun h ↦ ?_
    have hx1 : MvPolynomial.X (1 : Fin 2) ∈ q := h ▸ hnot 1
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hx1
    have hev := congrArg (MvPolynomial.eval ![0, (1 : ℚ)]) hg
    simp at hev
  have hq1 : 1 ≤ q.height := by
    have h := Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt_q
    simpa using h
  have hp2 : q.height + 1 ≤ p.height := Ideal.height_add_one_le_of_lt_of_isPrime hq_lt_p
  rw [hp1] at hp2
  exact absurd ((add_le_add hq1 (le_refl (1 : ℕ∞))).trans hp2) (by decide)

end Examples

end TauCeti.Seed
