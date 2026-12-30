/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
public import TauCeti.Probability.Gibbs.Potential.FiniteRange
public import TauCeti.Probability.Gibbs.Potential.Specification
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Data.Int.Interval
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# An inhomogeneous Ising chain with two Gibbs measures

A potential of finite range on `ℤ` with uniformly bounded energies has exactly one Gibbs
probability measure (`TauCeti.Potential.existsUnique_isGibbs_of_finiteRange_int`). This file shows
that the uniform bound on the energies cannot be dropped.

The example is the nearest-neighbour Ising chain without field, with energy `-J i σ_i σ_{i+1}` on
the bond `{i, i + 1}`, for couplings `J : ℤ → ℝ` that depend on the bond. The potential has range
`1` and is absolutely summable for every `J`. If `∑ e^{-2 J i}` converges over `ℤ`, then for each
spin value `s` there is a Gibbs probability measure under which the spin at `k` differs from `s`
with probability tending to `0` as `k → ± ∞`; so there are two Gibbs measures.

The proof is Peierls' argument in one dimension. If the spin at `k` differs from a constant
boundary condition `s`, the spins disagree across a bond on either side of `k`. Flipping the spins
between two such bonds `i` and `j` lowers the energy by `2 J i + 2 J j`. So the probability that the
spin at `k` differs from `s` is at most `(∑_{i ≥ k} e^{-2 J i}) (∑_{j < k} e^{-2 J j})`, in every
finite interval and hence in the limit.

As in `TauCeti.spin`, spins are encoded in `Bool`, with `false` for `+1` and `true` for `-1`.

## Main definitions

* `TauCeti.Examples.InhomogeneousChain.chainPotential`: the potential of the chain.

## Main results

* `chainPotential_pair`, `chainPotential_eq_zero`, `chainPotential_eq_zero_of_one_lt_abs_sub`,
  `isAbsSummable_chainPotential`: the energies, the range `1` and absolute summability.
* `hamiltonian_chainPotential`: the energy in a finite volume as a finite sum over bonds.
* `gibbsDistribution_chainPotential_setOf_ne_and_ne_le`: for `j < i` and a volume containing
  `(j, i]`, the spins disagree across both bonds `{j, j + 1}` and `{i, i + 1}` with probability at
  most `e^{-2 J i} e^{-2 J j}`.
* `gibbsDistribution_chainPotential_setOf_ne_le`: the finite-volume estimate above.
* `exists_isGibbs_chainPotential_forall_le`: the same estimate for a Gibbs measure.
* `exists_isGibbs_chainPotential_tendsto`: long-range order if `∑ e^{-2 J i}` converges.
* `not_existsUnique_isGibbs_chainPotential`: the Gibbs probability measure is then not unique.
* `exists_finiteRange_int_not_existsUnique_isGibbs`: a potential of range `1` on `ℤ` without a
  unique Gibbs probability measure, given by the couplings `J i = |i|`.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Corollary 6.41, p. 295.
* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011), Section 6.1,
  which treats the inhomogeneous chain on a half-line.

## Related work

M. Cipollina's GibbsMeasure (`github.com/or4nge19/GibbsMeasure`,
`GibbsMeasure/Model/InhomogeneousIsingChain.lean`) follows Georgii: the sites are `ℕ`, and the
Gibbs measures come from exact formulas for the partition functions. Here the sites are `ℤ` and the
proof is an energy estimate. No code from that project is used.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace TauCeti.Examples.InhomogeneousChain

/-! ### The potential -/

/-- The bond `{i, i + 1}` of the integer line determines `i`. -/
private theorem bond_injective : Injective fun i : ℤ ↦ ({i, i + 1} : Finset ℤ) := by
  intro i j h
  have h' := Set.pair_eq_pair_iff.1 (by simpa using congrArg (SetLike.coe (B := ℤ)) h)
  omega

/-- The nearest-neighbour potential of the Ising chain on `ℤ` with couplings `J` and no field: the
bond `{i, i + 1}` has energy `-J i σ_i σ_{i+1}`, and every other set has energy `0`. The sum over
`i ∈ B` has at most one nonzero term. -/
noncomputable def chainPotential (J : ℤ → ℝ) : Potential ℤ Bool where
  toFun B ω := ∑ i ∈ B, if B = {i, i + 1} then -J i * (spin ω i * spin ω (i + 1)) else 0
  dependsOn' B ω η h := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    split_ifs with hB
    · have hi' : i + 1 ∈ B := by rw [hB]; simp
      simp only [spin_def, h i (Finset.mem_coe.2 hi), h (i + 1) (Finset.mem_coe.2 hi')]
    · rfl
  toFun_empty' := funext fun _ ↦ Finset.sum_empty

theorem chainPotential_apply (J : ℤ → ℝ) (B : Finset ℤ) (ω : ℤ → Bool) :
    chainPotential J B ω =
      ∑ i ∈ B, if B = {i, i + 1} then -J i * (spin ω i * spin ω (i + 1)) else 0 :=
  (rfl)

/-- The bond `{i, i + 1}` has energy `-J i σ_i σ_{i+1}`. -/
@[simp]
theorem chainPotential_pair (J : ℤ → ℝ) (i : ℤ) (ω : ℤ → Bool) :
    chainPotential J {i, i + 1} ω = -J i * (spin ω i * spin ω (i + 1)) := by
  rw [chainPotential_apply, Finset.sum_eq_single_of_mem i (by simp), ite_eq_left rfl]
  exact fun j _ hj ↦ ite_eq_right fun h ↦ hj (bond_injective h).symm

/-- A finite set that is not a bond has energy `0`. -/
theorem chainPotential_eq_zero (J : ℤ → ℝ) {B : Finset ℤ} (hB : ∀ i, B ≠ {i, i + 1}) :
    chainPotential J B = 0 := by
  funext ω
  rw [chainPotential_apply]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (hB i)

/-- The chain has range `1`, whatever the size of the couplings. -/
theorem chainPotential_eq_zero_of_one_lt_abs_sub (J : ℤ → ℝ) (B : Finset ℤ) (ω : ℤ → Bool)
    (hB : ∃ i ∈ B, ∃ j ∈ B, ((1 : ℕ) : ℤ) < |i - j|) : chainPotential J B ω = 0 := by
  obtain ⟨i, hi, j, hj, hij⟩ := hB
  refine congrFun (chainPotential_eq_zero J fun k hk ↦ ?_) ω
  rw [hk, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rw [Nat.cast_one, lt_abs] at hij
  omega

/-- The chain potential is absolutely summable for all couplings: a site lies in two bonds. -/
theorem isAbsSummable_chainPotential (J : ℤ → ℝ) : (chainPotential J).IsAbsSummable :=
  Potential.isAbsSummable_of_finiteRange_int (chainPotential_eq_zero_of_one_lt_abs_sub J)

/-- The energy of the chain in a finite volume `Λ` is the sum of the energies of the bonds
`{i, i + 1}` with `i ∈ Λ` or `i + 1 ∈ Λ`. -/
theorem hamiltonian_chainPotential (J : ℤ → ℝ) (Λ : Finset ℤ) (ω : ℤ → Bool) :
    (chainPotential J).hamiltonian Λ ω =
      ∑ i ∈ Λ ∪ Λ.image (· - 1), -J i * (spin ω i * spin ω (i + 1)) := by
  classical
  have hmem (i : ℤ) : i ∈ Λ ∪ Λ.image (· - 1) ↔ ¬Disjoint ({i, i + 1} : Finset ℤ) Λ := by
    simp [Finset.disjoint_left, sub_eq_iff_eq_add]
    tauto
  rw [Potential.hamiltonian_def,
    tsum_subtype {B : Finset ℤ | ¬Disjoint B Λ} (fun B ↦ chainPotential J B ω),
    tsum_eq_sum (s := (Λ ∪ Λ.image (· - 1)).image fun i ↦ {i, i + 1}),
    Finset.sum_image bond_injective.injOn]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [indicator_of_mem (s := {B : Finset ℤ | ¬Disjoint B Λ}) ((hmem i).1 hi),
      chainPotential_pair]
  · refine fun B hB ↦ indicator_apply_eq_zero.2 fun hBΛ ↦
      congrFun (chainPotential_eq_zero J fun i hi ↦ hB ?_) ω
    subst hi
    exact Finset.mem_image_of_mem _ ((hmem i).2 hBΛ)

/-! ### The finite-volume estimate -/

/-- The configuration `x` with the spins in `(j, i]` flipped. -/
private def flipIoc (j i : ℤ) (x : ℤ → Bool) : ℤ → Bool :=
  fun m ↦ if j < m ∧ m ≤ i then !x m else x m

private theorem flipIoc_apply (j i : ℤ) (x : ℤ → Bool) (m : ℤ) :
    flipIoc j i x m = if j < m ∧ m ≤ i then !x m else x m :=
  (rfl)

private theorem flipIoc_flipIoc (j i : ℤ) (x : ℤ → Bool) : flipIoc j i (flipIoc j i x) = x := by
  funext m
  by_cases h : j < m ∧ m ≤ i <;> simp [flipIoc_apply, h]

/-- Flipping the spins in `(j, i]` only changes the energies of the bonds at `j` and at `i`. If the
spins disagree across both bonds, it lowers the energy by `2 J i + 2 J j`. -/
private theorem hamiltonian_flipIoc (J : ℤ → ℝ) {Λ : Finset ℤ} {j i : ℤ} (hji : j < i)
    (hj : j + 1 ∈ Λ) (hi : i ∈ Λ) {x : ℤ → Bool} (hxj : x j ≠ x (j + 1)) (hxi : x i ≠ x (i + 1)) :
    (chainPotential J).hamiltonian Λ (flipIoc j i x) + 2 * (J i + J j) =
      (chainPotential J).hamiltonian Λ x := by
  have hterm (m : ℤ) : -J m * (spin x m * spin x (m + 1)) =
      -J m * (spin (flipIoc j i x) m * spin (flipIoc j i x) (m + 1)) +
        ((if m = i then 2 * J m else 0) + if m = j then 2 * J m else 0) := by
    simp only [spin_eq_boolSign, flipIoc_apply]
    rcases eq_or_ne m i with rfl | hmi
    · rw [Bool.eq_not_of_ne hxi.symm]
      simp [hji, hji.ne', boolSign_not, boolSign_mul_self]
      ring
    rcases eq_or_ne m j with rfl | hmj
    · rw [Bool.eq_not_of_ne hxj.symm]
      simp [hji, hji.ne, boolSign_not, boolSign_mul_self]
      ring
    · have hiff : (j < m + 1 ∧ m + 1 ≤ i) ↔ (j < m ∧ m ≤ i) := by omega
      simp only [hiff, hmi, hmj, ite_false, add_zero]
      split_ifs
      · rw [boolSign_not, boolSign_not, neg_mul_neg]
      · rfl
  have hi' : i ∈ Λ ∪ Λ.image (· - 1) := Finset.mem_union_left _ hi
  have hj' : j ∈ Λ ∪ Λ.image (· - 1) :=
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨j + 1, hj, by ring⟩)
  rw [hamiltonian_chainPotential, hamiltonian_chainPotential,
    Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' _ i, Finset.sum_ite_eq' _ j, ite_eq_left hi', ite_eq_left hj', mul_add]

/-- Let `j < i`, and let the finite volume `Λ` contain the sites in `(j, i]`. Under the Gibbs
distribution of the chain in `Λ`, with any boundary condition, the spins disagree across both bonds
`{j, j + 1}` and `{i, i + 1}` with probability at most `e^{-2 J i} e^{-2 J j}`. -/
theorem gibbsDistribution_chainPotential_setOf_ne_and_ne_le (J : ℤ → ℝ) {Λ : Finset ℤ} {j i : ℤ}
    (hji : j < i) (hΛ : Finset.Ioc j i ⊆ Λ) (ω : ℤ → Bool) :
    (chainPotential J).gibbsDistribution Λ ω {x | x j ≠ x (j + 1) ∧ x i ≠ x (i + 1)} ≤
      ENNReal.ofReal (Real.exp (-2 * J i)) * ENNReal.ofReal (Real.exp (-2 * J j)) := by
  have hflip {x : ℤ → Bool} (hx : ∀ m ∉ Λ, x m = ω m) : ∀ m ∉ Λ, flipIoc j i x m = ω m :=
    fun m hm ↦ by
      rw [flipIoc_apply, ite_eq_right fun h ↦ hm (hΛ (Finset.mem_Ioc.2 h)), hx m hm]
  have h := (chainPotential J).gibbsDistribution_apply_le_of_injOn (Λ := Λ) (ω := ω)
    (A := {x | x j ≠ x (j + 1) ∧ x i ≠ x (i + 1)}) (B := univ) (e := flipIoc j i)
    (c := 2 * (J i + J j)) (fun x hx ↦ ⟨mem_univ _, hflip hx.2⟩)
    (LeftInverse.injective (flipIoc_flipIoc j i)).injOn fun x hx _ ↦
      (hamiltonian_flipIoc J hji (hΛ (Finset.mem_Ioc.2 (by omega)))
        (hΛ (Finset.mem_Ioc.2 (by omega))) hx.1 hx.2).le
  rwa [measure_univ, mul_one, show -(2 * (J i + J j)) = -2 * J i + -2 * J j by ring, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le] at h

/-- **The finite-volume estimate.** If the boundary condition of `[a, b]` is `s` at `a - 1` and at
`b + 1`, the spin at a site `k` of `[a, b]` differs from `s` with probability at most
`(∑_{i ≥ k} e^{-2 J i}) (∑_{j < k} e^{-2 J j})`, a bound that does not depend on `[a, b]`. -/
theorem gibbsDistribution_chainPotential_setOf_ne_le (J : ℤ → ℝ) {a b k : ℤ}
    (hk : k ∈ Finset.Icc a b) {ω : ℤ → Bool} {s : Bool} (ha : ω (a - 1) = s)
    (hb : ω (b + 1) = s) :
    (chainPotential J).gibbsDistribution (Finset.Icc a b) ω {x | x k ≠ s} ≤
      (∑' i : Ici k, ENNReal.ofReal (Real.exp (-2 * J i))) *
        ∑' j : Iio k, ENNReal.ofReal (Real.exp (-2 * J j)) := by
  set P := (chainPotential J).gibbsDistribution (Finset.Icc a b) ω
  set f : ℤ → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (Real.exp (-2 * J i))
  obtain ⟨hak, hkb⟩ := Finset.mem_Icc.1 hk
  have hsub : {x : ℤ → Bool | x k ≠ s} ∩ {x | ∀ m ∉ Finset.Icc a b, x m = ω m} ⊆
      ⋃ i ∈ Finset.Ico k (b + 1), ⋃ j ∈ Finset.Ico (a - 1) k,
        {x : ℤ → Bool | x j ≠ x (j + 1) ∧ x i ≠ x (i + 1)} := by
    rintro x ⟨hxk, hx⟩
    -- if the spins at `c < d` differ, they differ across a bond in between
    have hex {c d : ℤ} (hcd : c ≤ d) (h : x d ≠ x c) : ∃ i, c ≤ i ∧ i < d ∧ x i ≠ x (i + 1) := by
      by_contra! hc
      exact h (eq_of_forall_eq_add_one hc hcd le_rfl)
    have hxa : x (a - 1) = s := (hx _ (by simp)).trans ha
    have hxb : x (b + 1) = s := (hx _ (by simp)).trans hb
    obtain ⟨i, hki, hib, hi⟩ := hex (c := k) (d := b + 1) (by omega)
      (by rw [hxb]; exact Ne.symm hxk)
    obtain ⟨j, haj, hjk, hj⟩ := hex (c := a - 1) (d := k) (by omega) (by rwa [hxa])
    simp only [mem_iUnion, Finset.mem_Ico]
    exact ⟨i, ⟨hki, hib⟩, j, ⟨haj, hjk⟩, hj, hi⟩
  have hle (s : Set ℤ) (t : Finset ℤ) (ht : (t : Set ℤ) ⊆ s) : ∑ i ∈ t, f i ≤ ∑' i : s, f i :=
    (Finset.tsum_subtype' t f).symm.trans_le (tsum_mono_subtype f ht)
  calc P {x | x k ≠ s}
      = P ({x | x k ≠ s} ∩ {x | ∀ m ∉ Finset.Icc a b, x m = ω m}) :=
        (measure_inter_conull
          (Potential.gibbsDistribution_compl_setOf_forall_notMem_eq_eq_zero _ _ _)).symm
    _ ≤ ∑ i ∈ Finset.Ico k (b + 1), ∑ j ∈ Finset.Ico (a - 1) k, f i * f j := by
        refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
        refine Finset.sum_le_sum fun i hi ↦ (measure_biUnion_finset_le _ _).trans ?_
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hi hj
        refine gibbsDistribution_chainPotential_setOf_ne_and_ne_le J (by omega) (fun m hm ↦ ?_) ω
        rw [Finset.mem_Ioc] at hm
        exact Finset.mem_Icc.2 (by omega)
    _ = (∑ i ∈ Finset.Ico k (b + 1), f i) * ∑ j ∈ Finset.Ico (a - 1) k, f j :=
        (Finset.sum_mul_sum _ _ _ _).symm
    _ ≤ _ := by
        gcongr
        · exact hle _ _ fun i hi ↦ (Finset.mem_Ico.1 hi).1
        · exact hle _ _ fun j hj ↦ (Finset.mem_Ico.1 hj).2

/-! ### The Gibbs measures -/

variable (Γ : Type*) [Group Γ] [MulAction Γ ℤ] {J : ℤ → ℝ}

/-- For all couplings and each spin value `s`, the chain has a Gibbs probability measure under which
the spin at every site `k` differs from `s` with probability at most
`(∑_{i ≥ k} e^{-2 J i}) (∑_{j < k} e^{-2 J j})`. The sums are taken in `ℝ≥0∞`, so the bound says
nothing when it is at least `1`, for example for `J = 0`. -/
theorem exists_isGibbs_chainPotential_forall_le (J : ℤ → ℝ) (s : Bool) :
    ∃ μ : Measure (⊤ : Subshift Γ ℤ Bool), IsProbabilityMeasure μ ∧
      (Potential.gibbsSpecification Γ (isAbsSummable_chainPotential J)).IsGibbs μ ∧
      ∀ k : ℤ, μ {x | x.val k ≠ s} ≤
        (∑' i : Ici k, ENNReal.ofReal (Real.exp (-2 * J i))) *
          ∑' j : Iio k, ENNReal.ofReal (Real.exp (-2 * J j)) := by
  set γ := Potential.gibbsSpecification Γ (isAbsSummable_chainPotential J)
  let ω : (⊤ : Subshift Γ ℤ Bool) := ⟨fun _ ↦ s, Subshift.mem_top _⟩
  let Λ (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) n
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace
    (map (fun n ↦ (γ.kernel (Λ n) ω).toProbabilityMeasure) atTop)
  -- The limit point `μ` of the distributions in `[-n, n]` with boundary condition `s`.
  refine ⟨μ, inferInstance, Specification.isGibbs_of_mapClusterPt
    (Potential.isQuasilocal_gibbsSpecification Γ _) Finset.tendsto_Icc_neg ω hμ, fun k ↦ ?_⟩
  -- The event is a cylinder event, so its mass is a weakly continuous function of the measure.
  have hcyl : {x : (⊤ : Subshift Γ ℤ Bool) | x.val k ≠ s} =
      Subtype.val ⁻¹' cylinder (α := fun _ : ℤ ↦ Bool) {k} {η | η ⟨k, by simp⟩ ≠ s} := by
    ext x
    simp
  rw [hcyl]
  refine (isClosed_Iic.preimage (continuous_measure_preimage_cylinder _ _)).mem_of_mapClusterPt hμ
    ?_
  filter_upwards [eventually_ge_atTop k.natAbs] with n hn
  rw [mem_preimage, mem_Iic, Measure.coe_toProbabilityMeasure, Potential.gibbsSpecification_kernel]
  refine (Potential.gibbsKernel_apply_preimage Γ _ _ ω _).trans_le <|
    (measure_mono fun x hx ↦ ?_).trans
    (gibbsDistribution_chainPotential_setOf_ne_le J (Finset.mem_Icc.2 (by omega)) rfl rfl)
  simpa using hx

/-- The bound `(∑_{i ≥ k} e^{-2 J i}) (∑_{j < k} e^{-2 J j})` tends to `0` as `k → ± ∞` when
`∑ e^{-2 J i}` converges. -/
private theorem tendsto_tsum_Ici_mul_tsum_Iio (hJ : Summable fun i ↦ Real.exp (-2 * J i)) :
    Tendsto (fun k : ℤ ↦ (∑' i : Ici k, ENNReal.ofReal (Real.exp (-2 * J i))) *
      ∑' j : Iio k, ENNReal.ofReal (Real.exp (-2 * J j))) cofinite (𝓝 0) := by
  set f : ℤ → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (Real.exp (-2 * J i))
  have hf : ∑' i : (univ : Set ℤ), f i ≠ ∞ := by
    rw [tsum_univ]
    exact hJ.tsum_ofReal_ne_top
  have hlim {l : Filter ℤ} (S : ℤ → Set ℤ) (S₀ : Set ℤ) (h : ∀ i, ∀ᶠ k in l, i ∈ S k ↔ i ∈ S₀) :
      Tendsto (fun k ↦ ∑' i : S k, f i) l (𝓝 (∑' i : S₀, f i)) :=
    ENNReal.tendsto_tsum_subtype_of_ne_top hf h (Eventually.of_forall fun _ ↦ subset_univ _)
  rw [Int.cofinite_eq, tendsto_sup]
  constructor
  · have h₁ := hlim (l := atBot) Ici univ fun i ↦
      (eventually_le_atBot i).mono fun k hk ↦ by simpa using hk
    have h₂ := hlim (l := atBot) Iio ∅ fun i ↦
      (eventually_le_atBot i).mono fun k hk ↦ by simpa using hk
    simpa only [tsum_empty, mul_zero] using ENNReal.Tendsto.mul h₁ (.inr (by simp)) h₂ (.inr hf)
  · have h₁ := hlim (l := atTop) Ici ∅ fun i ↦
      (eventually_gt_atTop i).mono fun k hk ↦ by simpa using hk
    have h₂ := hlim (l := atTop) Iio univ fun i ↦
      (eventually_gt_atTop i).mono fun k hk ↦ by simpa using hk
    simpa only [tsum_empty, zero_mul] using ENNReal.Tendsto.mul h₁ (.inr hf) h₂ (.inr (by simp))

/-- **Long-range order in the chain.** If `∑ e^{-2 J i}` converges over `ℤ`, then for each spin
value `s` the chain has a Gibbs probability measure under which the spin at `k` differs from `s`
with probability tending to `0` as `k → ± ∞`. -/
theorem exists_isGibbs_chainPotential_tendsto (hJ : Summable fun i ↦ Real.exp (-2 * J i))
    (s : Bool) :
    ∃ μ : Measure (⊤ : Subshift Γ ℤ Bool), IsProbabilityMeasure μ ∧
      (Potential.gibbsSpecification Γ (isAbsSummable_chainPotential J)).IsGibbs μ ∧
      Tendsto (fun k : ℤ ↦ μ {x | x.val k ≠ s}) cofinite (𝓝 0) := by
  obtain ⟨μ, hμ, hγ, hle⟩ := exists_isGibbs_chainPotential_forall_le Γ J s
  exact ⟨μ, hμ, hγ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_tsum_Ici_mul_tsum_Iio hJ) (fun _ ↦ zero_le) hle⟩

/-- **An Ising chain with a phase transition.** If `∑ e^{-2 J i}` converges over `ℤ`, the
nearest-neighbour chain with couplings `J` does not have a unique Gibbs probability measure. -/
theorem not_existsUnique_isGibbs_chainPotential (hJ : Summable fun i ↦ Real.exp (-2 * J i)) :
    ¬∃! μ : Measure (⊤ : Subshift Γ ℤ Bool), IsProbabilityMeasure μ ∧
      (Potential.gibbsSpecification Γ (isAbsSummable_chainPotential J)).IsGibbs μ := by
  intro h
  obtain ⟨μ, hμ, hγμ, hμlim⟩ := exists_isGibbs_chainPotential_tendsto Γ hJ false
  obtain ⟨ν, hν, hγν, hνlim⟩ := exists_isGibbs_chainPotential_tendsto Γ hJ true
  obtain rfl := h.unique ⟨hμ, hγμ⟩ ⟨hν, hγν⟩
  -- The two events cover the whole space, so their probabilities cannot both tend to `0`.
  have hle : (1 : ℝ≥0∞) ≤ 0 + 0 := by
    refine ge_of_tendsto (hμlim.add hνlim) (Eventually.of_forall fun k ↦ ?_)
    rw [← measure_univ (μ := μ)]
    exact (measure_mono fun x _ ↦ by cases hx : x.val k <;> simp [hx]).trans (measure_union_le _ _)
  simp at hle

/-- **The uniform energy bound is needed for uniqueness on the line.** There is a potential on
`ℤ → Bool` of range `1` which does not have a unique Gibbs probability measure: without
the hypothesis `|Φ_B| ≤ M`, `TauCeti.Potential.existsUnique_isGibbs_of_finiteRange_int` is false. -/
theorem exists_finiteRange_int_not_existsUnique_isGibbs :
    ∃ (Φ : Potential ℤ Bool)
      (hR : ∀ B ω, (∃ i ∈ B, ∃ j ∈ B, ((1 : ℕ) : ℤ) < |i - j|) → Φ B ω = 0),
      ¬∃! μ : Measure (⊤ : Subshift Γ ℤ Bool), IsProbabilityMeasure μ ∧
        (Potential.gibbsSpecification Γ
          (Potential.isAbsSummable_of_finiteRange_int hR)).IsGibbs μ := by
  refine ⟨chainPotential fun i ↦ |(i : ℝ)|, chainPotential_eq_zero_of_one_lt_abs_sub _,
    not_existsUnique_isGibbs_chainPotential Γ ?_⟩
  have h : Summable fun n : ℕ ↦ Real.exp (-2 * |((n : ℤ) : ℝ)|) := by
    refine (Real.summable_exp_nat_mul_iff.2 (show (-2 : ℝ) < 0 by norm_num)).congr fun n ↦ ?_
    simp [mul_comm]
  exact .of_nat_of_neg h (h.congr fun n ↦ by simp)

end TauCeti.Examples.InhomogeneousChain
