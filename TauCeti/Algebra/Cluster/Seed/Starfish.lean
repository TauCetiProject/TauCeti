/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Laurent.Classical
public import TauCeti.Algebra.Cluster.Seed.UpperBound.Basic
public import TauCeti.AlgebraicGeometry.Modules.CoherentHartogs.Intersection
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.RingTheory.Localization.Away.AdjoinInv
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# The Starfish lemma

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

Since every chart of the star is reachable, the upper cluster algebra
`U_C = s.upperClusterAlgebra S` lies in the upper bound and hence in `R`. Over a commutative
coefficient ring, the Laurent phenomenon places the cluster algebra `A_C = s.clusterAlgebra S`
in `U_C`, so `A_C ⊆ R` as well. These inclusions restrict the embedding `R → F` to injective
`C`-algebra maps (`Subalgebra.codRestrictOfInjective`). Conversely, if a `C`-algebra generating
family of `R` lies in `U_C`, then `U_C = R` inside `F`; if it lies in `A_C`, then also
`A_C = U_C`. Then `AlgHom.equivOfRangeEq` identifies these algebras with `R`.

## Main results

* `TauCeti.Seed.chartAlgebra_le_adjoin_inv`: a chart whose mutable coordinates divide `a` and whose
  selected frozen coordinates are units in `R` lies in `R[a⁻¹]`.
* `TauCeti.Seed.starfishOpen`: the union of the principal opens of the initial and adjacent charts.
* `TauCeti.Seed.upperBound_le_of_two_le_depth`: Starfish inclusion under the depth-two hypothesis.
* `TauCeti.Seed.upperBound_le_of_starfish`: the `(S₂)` Starfish lemma.
* `TauCeti.Seed.upperBound_le_of_starfish_of_isIntegrallyClosed`: the normal Noetherian case.
* `TauCeti.Seed.upperBoundToRing` and `TauCeti.Seed.upperBoundEquivOfAdjoinEqTop`: algebra
  realization and equality criterion when generators of `R` lie in the upper bound.
* `TauCeti.Seed.upperClusterAlgebra_le_of_starfish` and
  `TauCeti.Seed.clusterAlgebra_le_of_starfish`: the Starfish inclusions `U_C ⊆ R` and `A_C ⊆ R`,
  with depth and normal variants.
* `TauCeti.Seed.upperClusterAlgebra_eq_range_of_adjoin_eq_top` and
  `TauCeti.Seed.clusterAlgebra_eq_range_of_adjoin_eq_top`: the reverse inclusions from generators.
* `TauCeti.Seed.clusterAlgebra_eq_upperClusterAlgebra_of_adjoin_eq_top`: `A_C = U_C` when
  `U_C ⊆ R` and generators of `R` lie in `A_C`.

## References

* S. Fomin, L. Williams and A. Zelevinsky, *Introduction to Cluster Algebras*, Chapter 6, §6.4
  (Proposition 6.4.1 and Remark 6.4.4).
* [Stacks Project, Lemma 10.157.4](https://stacks.math.columbia.edu/tag/031S).
-/

public section

open _root_.AlgebraicGeometry IsLocalRing

namespace TauCeti.Seed

section ChartInclusion

variable {𝕂 C R F I K : Type*} [CommMonoidWithZero 𝕂] [CommSemiring C] [CommSemiring R]
  [Semifield F] [Algebra C R] [Algebra C F] [Algebra R F] [IsScalarTower C R F]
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
    rw [Units.val_inv_eq_inv_val, ← hx (row k)]
    exact inv_algebraMap_mem_adjoin_inv_of_dvd ha0 (ha k)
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

/-- The mutable product of the initial chart or of an adjacent chart with nonzero replacement. -/
private def starfishProduct (row : K ↪ I) (x : I → R) (x' : K → R) :
    Option {k : K // x' k ≠ 0} → R
  | none => ∏ k : K, x (row k)
  | some k => x' k.val * ∏ j ∈ Finset.univ.erase k.val, x (row j)

private lemma iSup_basicOpen_starfishProduct (row : K ↪ I) (x : I → R) (x' : K → R) :
    ⨆ t, PrimeSpectrum.basicOpen (starfishProduct row x x' t) = starfishOpen row x x' := by
  ext p
  simp only [SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup, mem_starfishOpen_iff,
    PrimeSpectrum.mem_basicOpen, Option.exists, starfishProduct]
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
  have ha : ∀ t, starfishProduct row x x' t ≠ 0 := by
    rintro (_ | ⟨k, hk⟩)
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hx_ne (row k)
    · exact mul_ne_zero hk (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx_ne (row j))
  have haF : ∀ t, algebraMap R F (starfishProduct row x x' t) ≠ 0 := fun t ↦
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (ha t)
  have hint := TauCeti.iInf_adjoin_inv_eq_range_of_two_le_depth (F := F)
    (starfishProduct row x x') ha fun p hp ↦
    hdepth p ((iSup_basicOpen_starfishProduct row x x') ▸ hp)
  have hle : ∀ t, s.upperBound S ≤
      (Algebra.adjoin R {(algebraMap R F (starfishProduct row x x' t))⁻¹}).restrictScalars C := by
    rintro (_ | ⟨k, hk⟩)
    · exact (s.upperBound_le_chartAlgebra S).trans
        (s.chartAlgebra_le_adjoin_inv S x hx hS (haF none)
          fun k ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
    · exact adjacent_chartAlgebra_le_adjoin_inv s S x x' hx hx' hS k hk (haF (some ⟨k, hk⟩))
  intro z hz
  have hmem : z ∈ ⨅ t, Algebra.adjoin R {(algebraMap R F (starfishProduct row x x' t))⁻¹} :=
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
    (hS₂.two_le_depth_of_forall_height_eq_one _ hbot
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

section ClusterAlgebras

/-! ### Starfish inclusions for the cluster and upper cluster algebras -/

variable {𝕂 C R F I K : Type*} [CommMonoidWithZero 𝕂] [CommSemiring C] [CommRing R]
  [IsNoetherianRing R] [Field F] [Algebra C R] [Algebra C F] [Algebra R F]
  [IsScalarTower C R F] [IsFractionRing R F] [Fintype I] [DecidableEq I] [DecidableEq K]

/-- **Starfish inclusion for the upper cluster algebra under depth at least two.** Under the
hypotheses of `TauCeti.Seed.upperBound_le_of_two_le_depth`, the upper cluster algebra
`s.upperClusterAlgebra S` lies in `R` inside `F`. -/
theorem upperClusterAlgebra_le_of_two_le_depth [Fintype K]
    {c : CoefficientSystem 𝕂 C} (s : Seed c row (1 : Cˣ) F)
    (S : Set {i : I // i ∉ Set.range row}) (x : I → R) (x' : K → R)
    (hx : ∀ i, algebraMap R F (x i) = (s.chart.monomial (Finsupp.single i 1) : F))
    (hx' : ∀ k, algebraMap R F (x' k) = s.exchangeElement k)
    (hS : ∀ j ∈ S, IsUnit (x j))
    (hdepth : ∀ p : PrimeSpectrum R, p ∉ starfishOpen row x x' →
      2 ≤ depth (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal))) :
    s.upperClusterAlgebra S ≤ (IsScalarTower.toAlgHom C R F).range :=
  (s.upperClusterAlgebra_le_upperBound S).trans
    (s.upperBound_le_of_two_le_depth S x x' hx hx' hS hdepth)

/-- **Starfish inclusion for the upper cluster algebra (`S₂` case).** Under the hypotheses of
`TauCeti.Seed.upperBound_le_of_starfish`, the upper cluster algebra `s.upperClusterAlgebra S`
lies in `R` inside `F`. -/
theorem upperClusterAlgebra_le_of_starfish
    {c : CoefficientSystem 𝕂 C} (s : Seed c row (1 : Cˣ) F)
    (S : Set {i : I // i ∉ Set.range row}) (hS₂ : Module.SatisfiesSerreS 2 R R)
    (x : I → R) (x' : K → R)
    (hx : ∀ i, algebraMap R F (x i) = (s.chart.monomial (Finsupp.single i 1) : F))
    (hx' : ∀ k, algebraMap R F (x' k) = s.exchangeElement k)
    (hS : ∀ j ∈ S, IsUnit (x j))
    (hcover : ∀ p : Ideal R, p.IsPrime → p.height = 1 →
      (∀ i j : K, i ≠ j → x (row i) ∉ p ∨ x (row j) ∉ p) ∧
      (∀ i, x (row i) ∉ p ∨ x' i ∉ p)) :
    s.upperClusterAlgebra S ≤ (IsScalarTower.toAlgHom C R F).range :=
  (s.upperClusterAlgebra_le_upperBound S).trans
    (s.upperBound_le_of_starfish S hS₂ x x' hx hx' hS hcover)

/-- **Starfish inclusion for the upper cluster algebra (normal Noetherian case).** For a
Noetherian integrally closed domain `R`, the height-one coprimality hypothesis implies
`s.upperClusterAlgebra S ≤ R` inside `Frac(R)`. -/
theorem upperClusterAlgebra_le_of_starfish_of_isIntegrallyClosed
    [IsIntegrallyClosed R] {c : CoefficientSystem 𝕂 C} (s : Seed c row (1 : Cˣ) F)
    (S : Set {i : I // i ∉ Set.range row}) (x : I → R) (x' : K → R)
    (hx : ∀ i, algebraMap R F (x i) = (s.chart.monomial (Finsupp.single i 1) : F))
    (hx' : ∀ k, algebraMap R F (x' k) = s.exchangeElement k)
    (hS : ∀ j ∈ S, IsUnit (x j))
    (hcover : ∀ p : Ideal R, p.IsPrime → p.height = 1 →
      (∀ i j : K, i ≠ j → x (row i) ∉ p ∨ x (row j) ∉ p) ∧
      (∀ i, x (row i) ∉ p ∨ x' i ∉ p)) :
    s.upperClusterAlgebra S ≤ (IsScalarTower.toAlgHom C R F).range :=
  (s.upperClusterAlgebra_le_upperBound S).trans
    (s.upperBound_le_of_starfish_of_isIntegrallyClosed S x x' hx hx' hS hcover)

end ClusterAlgebras

section ClusterAlgebrasCommRing

variable {𝕂 C R F I K : Type*} [CommMonoidWithZero 𝕂] [CommRing C] [CommRing R]
  [IsNoetherianRing R] [Field F] [Algebra C R] [Algebra C F] [Algebra R F]
  [IsScalarTower C R F] [IsFractionRing R F] [Fintype I] [DecidableEq I] [DecidableEq K]

/-- **Starfish inclusion for the cluster algebra under depth at least two.** Over a commutative
coefficient ring `C`, the Laurent phenomenon places the cluster algebra `s.clusterAlgebra S` in
the upper cluster algebra, so under the hypotheses of
`TauCeti.Seed.upperBound_le_of_two_le_depth` it lies in `R` inside `F`. -/
theorem clusterAlgebra_le_of_two_le_depth [Fintype K]
    {c : CoefficientSystem 𝕂 C} (s : Seed c row (1 : Cˣ) F)
    (S : Set {i : I // i ∉ Set.range row}) (x : I → R) (x' : K → R)
    (hx : ∀ i, algebraMap R F (x i) = (s.chart.monomial (Finsupp.single i 1) : F))
    (hx' : ∀ k, algebraMap R F (x' k) = s.exchangeElement k)
    (hS : ∀ j ∈ S, IsUnit (x j))
    (hdepth : ∀ p : PrimeSpectrum R, p ∉ starfishOpen row x x' →
      2 ≤ depth (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal))) :
    s.clusterAlgebra S ≤ (IsScalarTower.toAlgHom C R F).range :=
  (s.clusterAlgebra_le_upperClusterAlgebra_of_commRing S).trans
    (s.upperClusterAlgebra_le_of_two_le_depth S x x' hx hx' hS hdepth)

/-- **Starfish inclusion for the cluster algebra (`S₂` case).** Over a commutative coefficient
ring `C`, under the hypotheses of `TauCeti.Seed.upperBound_le_of_starfish`, the cluster algebra
`s.clusterAlgebra S` lies in `R` inside `F`. -/
theorem clusterAlgebra_le_of_starfish
    {c : CoefficientSystem 𝕂 C} (s : Seed c row (1 : Cˣ) F)
    (S : Set {i : I // i ∉ Set.range row}) (hS₂ : Module.SatisfiesSerreS 2 R R)
    (x : I → R) (x' : K → R)
    (hx : ∀ i, algebraMap R F (x i) = (s.chart.monomial (Finsupp.single i 1) : F))
    (hx' : ∀ k, algebraMap R F (x' k) = s.exchangeElement k)
    (hS : ∀ j ∈ S, IsUnit (x j))
    (hcover : ∀ p : Ideal R, p.IsPrime → p.height = 1 →
      (∀ i j : K, i ≠ j → x (row i) ∉ p ∨ x (row j) ∉ p) ∧
      (∀ i, x (row i) ∉ p ∨ x' i ∉ p)) :
    s.clusterAlgebra S ≤ (IsScalarTower.toAlgHom C R F).range :=
  (s.clusterAlgebra_le_upperClusterAlgebra_of_commRing S).trans
    (s.upperClusterAlgebra_le_of_starfish S hS₂ x x' hx hx' hS hcover)

/-- **Starfish inclusion for the cluster algebra (normal Noetherian case).** For a Noetherian
integrally closed domain `R` and a commutative coefficient ring `C`, the height-one coprimality
hypothesis implies `s.clusterAlgebra S ≤ R` inside `Frac(R)`. -/
theorem clusterAlgebra_le_of_starfish_of_isIntegrallyClosed
    [IsIntegrallyClosed R] {c : CoefficientSystem 𝕂 C} (s : Seed c row (1 : Cˣ) F)
    (S : Set {i : I // i ∉ Set.range row}) (x : I → R) (x' : K → R)
    (hx : ∀ i, algebraMap R F (x i) = (s.chart.monomial (Finsupp.single i 1) : F))
    (hx' : ∀ k, algebraMap R F (x' k) = s.exchangeElement k)
    (hS : ∀ j ∈ S, IsUnit (x j))
    (hcover : ∀ p : Ideal R, p.IsPrime → p.height = 1 →
      (∀ i j : K, i ≠ j → x (row i) ∉ p ∨ x (row j) ∉ p) ∧
      (∀ i, x (row i) ∉ p ∨ x' i ∉ p)) :
    s.clusterAlgebra S ≤ (IsScalarTower.toAlgHom C R F).range :=
  (s.clusterAlgebra_le_upperClusterAlgebra_of_commRing S).trans
    (s.upperClusterAlgebra_le_of_starfish_of_isIntegrallyClosed S x x' hx hx' hS hcover)

end ClusterAlgebrasCommRing

section Generators

/-! ### Equality from generators

Once the (upper) cluster algebra lies in the image of `R`, a generating family of `R` inside it
forces equality. Together with `Subalgebra.codRestrictOfInjective` and `AlgHom.equivOfRangeEq`,
this identifies the algebras with `R`. -/

variable {𝕂 C R B I K : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Semiring B]
  [Algebra R B] [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}

section CommSemiring

variable [CommSemiring C] [Algebra C R] [Algebra C B] [IsScalarTower C R B]
  {c : CoefficientSystem 𝕂 C} {u : Cˣ}

/-- If the upper cluster algebra lies in the image of `R` and an algebra generating family of
`R` lies in the upper cluster algebra, then the upper cluster algebra is the image of `R`. -/
theorem upperClusterAlgebra_eq_range_of_adjoin_eq_top (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row})
    (hle : s.upperClusterAlgebra S ≤ (IsScalarTower.toAlgHom C R B).range)
    {T : Set R} (hT : Algebra.adjoin C T = ⊤)
    (hmem : ∀ r ∈ T, algebraMap R B r ∈ s.upperClusterAlgebra S) :
    s.upperClusterAlgebra S = (IsScalarTower.toAlgHom C R B).range := by
  refine le_antisymm hle ?_
  rw [← Algebra.adjoin_image_eq_range _ hT]
  exact Algebra.adjoin_le (Set.image_subset_iff.mpr hmem)

/-- If the upper bound lies in the image of `R` and an algebra generating family of `R` lies in
the upper cluster algebra, then the upper cluster algebra equals the upper bound. -/
theorem upperClusterAlgebra_eq_upperBound_of_adjoin_eq_top (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row})
    (hle : s.upperBound S ≤ (IsScalarTower.toAlgHom C R B).range)
    {T : Set R} (hT : Algebra.adjoin C T = ⊤)
    (hmem : ∀ r ∈ T, algebraMap R B r ∈ s.upperClusterAlgebra S) :
    s.upperClusterAlgebra S = s.upperBound S := by
  have h := s.upperClusterAlgebra_eq_range_of_adjoin_eq_top S
    ((s.upperClusterAlgebra_le_upperBound S).trans hle) hT hmem
  exact le_antisymm (s.upperClusterAlgebra_le_upperBound S) (h ▸ hle)

/-- If the cluster algebra lies in the image of `R` and an algebra generating family of `R` lies
in the cluster algebra, then the cluster algebra is the image of `R`. -/
theorem clusterAlgebra_eq_range_of_adjoin_eq_top (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row})
    (hle : s.clusterAlgebra S ≤ (IsScalarTower.toAlgHom C R B).range)
    {T : Set R} (hT : Algebra.adjoin C T = ⊤)
    (hmem : ∀ r ∈ T, algebraMap R B r ∈ s.clusterAlgebra S) :
    s.clusterAlgebra S = (IsScalarTower.toAlgHom C R B).range := by
  refine le_antisymm hle ?_
  rw [← Algebra.adjoin_image_eq_range _ hT]
  exact Algebra.adjoin_le (Set.image_subset_iff.mpr hmem)

end CommSemiring

/-- **The cluster algebra equals the upper cluster algebra.** Over a commutative coefficient
ring, if the upper cluster algebra lies in the image of `R` and an algebra generating family of
`R` lies in the cluster algebra, then the cluster algebra and the upper cluster algebra agree. -/
theorem clusterAlgebra_eq_upperClusterAlgebra_of_adjoin_eq_top [CommRing C] [Algebra C R]
    [Algebra C B] [IsScalarTower C R B] {c : CoefficientSystem 𝕂 C} (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row})
    (hle : s.upperClusterAlgebra S ≤ (IsScalarTower.toAlgHom C R B).range)
    {T : Set R} (hT : Algebra.adjoin C T = ⊤)
    (hmem : ∀ r ∈ T, algebraMap R B r ∈ s.clusterAlgebra S) :
    s.clusterAlgebra S = s.upperClusterAlgebra S := by
  have hAU := s.clusterAlgebra_le_upperClusterAlgebra_of_commRing S
  rw [s.clusterAlgebra_eq_range_of_adjoin_eq_top S (hAU.trans hle) hT hmem,
    s.upperClusterAlgebra_eq_range_of_adjoin_eq_top S hle hT fun r hr ↦ hAU (hmem r hr)]

end Generators

section Examples

-- Rank zero: `starfishOpen` is the whole spectrum.
example {R I : Type*} [CommRing R] (row : Empty ↪ I) (x : I → R) (x' : Empty → R) :
    starfishOpen row x x' = ⊤ :=
  starfishOpen_of_isEmpty row x x'

end Examples

end TauCeti.Seed
