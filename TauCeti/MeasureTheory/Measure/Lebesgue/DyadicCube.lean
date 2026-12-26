/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.PiSystem

/-!
# Dyadic cubes in `ι → ℝ`

For `k : ℤ` and `m : ι → ℤ`, the **dyadic cube** of level `k` at position `m` is the half-open box

`Q(k, m) = ∏ᵢ [mᵢ 2ᵏ, (mᵢ + 1) 2ᵏ)`

(`TauCeti.dyadicCube`). The cubes of a fixed level partition `ι → ℝ`, the cube of level `k`
containing `x` being `Q(k, ⌊x / 2ᵏ⌋)` (`TauCeti.dyadicIndex`), and the levels are nested: two
dyadic cubes are either disjoint or one contains the other. Together with the **Lebesgue
differentiation theorem along dyadic cubes**, which says that the averages of a locally integrable
function over the dyadic cubes containing `x` converge to its value at `x` as the level tends to
`-∞`, this is what the stopping-time arguments of harmonic analysis need, starting with the
Calderón–Zygmund decomposition.

The ambient space carries the sup norm, for which closed balls are closed boxes. A dyadic cube is
therefore a closed ball up to a null set of its boundary
(`TauCeti.dyadicCube_ae_eq_closedBall`), and the differentiation theorem along dyadic cubes is
Mathlib's differentiation theorem along closed balls with moving centres.

## Main declarations

* `TauCeti.dyadicIndex`, `TauCeti.dyadicCube`, `TauCeti.dyadicCube_eq_pi`: dyadic cubes and the
  position of the cube of a given level containing a point.
* `TauCeti.dyadicCube_nonempty`, `TauCeti.centre_mem_dyadicCube`: dyadic cubes are nonempty, and
  contain their centres.
* `TauCeti.dyadicIndex_add_one`, `TauCeti.dyadicCube_subset_dyadicCube`,
  `TauCeti.dyadicCube_subset_or_disjoint`, `TauCeti.disjoint_dyadicCube`,
  `TauCeti.le_of_dyadicCube_subset`: the nesting of the dyadic levels.
* `TauCeti.dyadicCube_eq_biUnion_dyadicCube_subset`,
  `TauCeti.setLIntegral_dyadicCube_eq_tsum_dyadicCube_subset`,
  `TauCeti.lintegral_eq_tsum_dyadicCube`: a cube is the union of the cubes of any finer level
  contained in it, and the integral over it, or over the whole space, is the sum of the integrals
  over the cubes of that level.
* `TauCeti.isPiSystem_dyadicCube`: the dyadic cubes form a π-system. They generate the Borel
  σ-algebra (`TauCeti.generateFrom_shiftedDyadicCube` with the zero shift).
* `TauCeti.closure_dyadicCube`: the closure of a dyadic cube is a closed sup-norm ball.
* `TauCeti.interior_dyadicCube`, `TauCeti.apply_ne_zero_of_mem_interior_dyadicCube`: the interior
  of a dyadic cube is the open box with the same corners, so it misses the coordinate hyperplanes
  through the origin.
* `TauCeti.ball_subset_dyadicCube`: a dyadic cube contains the open sup-norm ball of half its side
  length around its centre.
* `TauCeti.dist_lt_of_mem_dyadicCube`: two points of a cube of level `k` are at sup distance less
  than `2ᵏ`.
* `Bornology.IsBounded.finite_image_dyadicIndex`,
  `TauCeti.exists_card_le_ball_subset_biUnion_dyadicCube`: a bounded set meets finitely many cubes
  of each level, and a sup-norm ball of radius `ρ` with `2 ρ ≤ 2ᵏ` meets at most `2ⁿ` of them.
* `TauCeti.dyadicCube_subset_ball_two_mul`: a ball centred outside the concentric cube of three
  times the side of `Q` that meets `Q` contains `Q` once its radius is doubled.
* `TauCeti.dyadicCube_eq_closedBall_of_isEmpty`: over an empty index type every dyadic cube is
  every closed ball of nonnegative radius.
* `TauCeti.volume_dyadicCube`, `TauCeti.volume_dyadicCube_add_one`: a cube of level `k` has
  volume `(2ᵏ)ⁿ`, so its parent is `2ⁿ` times larger.
* `TauCeti.map_volume_floor_div`: more generally, the cells `∏ᵢ [mᵢ r, (mᵢ + 1) r)` of side `r`
  all have volume `rⁿ`: the map `x ↦ (⌊xᵢ / r⌋)ᵢ` carries Lebesgue measure to `rⁿ` times counting
  measure.
* `TauCeti.map_volume_floor_sub_div`: the same for the cells of a lattice `∏ᵢ (aᵢ + hᵢ ℤ)`, whose
  spans `hᵢ ≠ 0` may depend on the coordinate: they have volume `|∏ᵢ hᵢ|`.
* `TauCeti.volume_closedBall_dyadicCube_le`, `TauCeti.volume_ball_dyadicCube_le`: the concentric
  cube of `c` times the side, a sup-norm ball, has at most `cⁿ` times the volume.
* `TauCeti.exists_forall_lt_of_mul_volume_dyadicCube_lt`: in positive dimension, the dyadic cubes
  `Q` with `δ |Q| < a`, for `δ ≠ 0` and `a` finite, have bounded level.
* `TauCeti.exists_subset_pairwiseDisjoint_forall_dyadicCube_subset`: in a family of dyadic cubes
  of bounded level, the maximal cubes are pairwise disjoint and contain every cube of the family.
* `TauCeti.ae_tendsto_setLAverage_dyadicCube`: the Lebesgue differentiation theorem along dyadic
  cubes.

## References

* E. Stein, *Harmonic Analysis*, Chapter I, §3.
* L. Grafakos, *Classical Fourier Analysis*, Section 2.1.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {ι : Type*}

/-- The position of the dyadic cube of level `k` containing `x`: its `i`-th coordinate is
`⌊xᵢ / 2ᵏ⌋`. -/
noncomputable def dyadicIndex (k : ℤ) (x : ι → ℝ) : ι → ℤ :=
  fun i => ⌊x i / 2 ^ k⌋

@[simp]
theorem dyadicIndex_apply (k : ℤ) (x : ι → ℝ) (i : ι) : dyadicIndex k x i = ⌊x i / 2 ^ k⌋ :=
  (rfl)

/-- The **dyadic cube** of level `k` at position `m`: the points whose dyadic index of level `k`
is `m`, that is, the half-open box `∏ᵢ [mᵢ 2ᵏ, (mᵢ + 1) 2ᵏ)` (`TauCeti.dyadicCube_eq_pi`). -/
def dyadicCube (k : ℤ) (m : ι → ℤ) : Set (ι → ℝ) :=
  {x | dyadicIndex k x = m}

variable {j k : ℤ} {m m' : ι → ℤ} {x y : ι → ℝ}

@[simp]
theorem mem_dyadicCube : x ∈ dyadicCube k m ↔ dyadicIndex k x = m :=
  Iff.rfl

/-- In dimension zero every dyadic cube is the whole space. -/
@[simp]
theorem dyadicCube_eq_univ [IsEmpty ι] (k : ℤ) (m : ι → ℤ) : dyadicCube k m = univ :=
  eq_univ_of_forall fun _ => mem_dyadicCube.2 (Subsingleton.elim _ _)

/-- Every point lies in the dyadic cube of each level indexed by its own dyadic index. -/
theorem mem_dyadicCube_dyadicIndex (k : ℤ) (x : ι → ℝ) : x ∈ dyadicCube k (dyadicIndex k x) :=
  mem_dyadicCube.2 rfl

/-- A dyadic cube is the half-open box `∏ᵢ [mᵢ 2ᵏ, (mᵢ + 1) 2ᵏ)`. -/
theorem dyadicCube_eq_pi (k : ℤ) (m : ι → ℤ) :
    dyadicCube k m = univ.pi fun i => Ico ((m i : ℝ) * 2 ^ k) ((m i + 1) * 2 ^ k) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  ext x
  simp only [mem_dyadicCube, funext_iff, dyadicIndex_apply, Int.floor_eq_iff, mem_univ_pi, mem_Ico,
    le_div_iff₀ h2, div_lt_iff₀ h2]

/-- Dyadic dilation preserves a cube's integer position and adds to its scale. -/
theorem mem_dyadicCube_smul_iff (j k : ℤ) (m : ι → ℤ) (x : ι → ℝ) :
    (2 : ℝ) ^ j • x ∈ dyadicCube (j + k) m ↔ x ∈ dyadicCube k m := by
  rw [dyadicCube_eq_pi, dyadicCube_eq_pi]
  simp only [mem_univ_pi, mem_Ico, Pi.smul_apply, smul_eq_mul,
    zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  apply forall_congr'
  intro i
  rw [mul_left_comm (m i : ℝ) ((2 : ℝ) ^ j),
    mul_left_comm ((m i : ℝ) + 1) ((2 : ℝ) ^ j)]
  simp only [mul_le_mul_iff_right₀ (zpow_pos (two_pos : (0 : ℝ) < 2) j),
    mul_lt_mul_iff_right₀ (zpow_pos (two_pos : (0 : ℝ) < 2) j)]

/-- Dyadic cubes are measurable. -/
theorem measurableSet_dyadicCube [Countable ι] (k : ℤ) (m : ι → ℤ) :
    MeasurableSet (dyadicCube k m) := by
  rw [dyadicCube_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- The level-`k` dyadic index map `x ↦ (⌊xᵢ / 2ᵏ⌋)ᵢ` is measurable. -/
@[fun_prop]
theorem measurable_dyadicIndex (k : ℤ) : Measurable (dyadicIndex (ι := ι) k) :=
  .of_eval fun i => by
    simp only [dyadicIndex_apply]
    exact Int.measurable_floor.comp ((measurable_pi_apply i).div_const _)

/-- The dyadic index of level `k + 1` is obtained from the one of level `k` by halving and rounding
down: the parent of a dyadic cube. -/
theorem dyadicIndex_add_one (k : ℤ) (x : ι → ℝ) :
    dyadicIndex (k + 1) x = fun i => dyadicIndex k x i / 2 := by
  ext i
  rw [dyadicIndex_apply, dyadicIndex_apply, zpow_add_one₀ two_ne_zero, ← div_div]
  exact_mod_cast Int.floor_div_natCast (x i / 2 ^ k) 2

/-- Points in the same dyadic cube of level `j` are in the same dyadic cube of every level
`k ≥ j`. -/
theorem dyadicIndex_eq_of_le (hjk : j ≤ k) (h : dyadicIndex j x = dyadicIndex j y) :
    dyadicIndex k x = dyadicIndex k y := by
  induction k, hjk using Int.leInduction with
  | base => exact h
  | succ k _ ih => rw [dyadicIndex_add_one, dyadicIndex_add_one, ih]

/-- A dyadic cube of level `j` is contained in the dyadic cube of each level `k ≥ j` that meets
it. -/
theorem dyadicCube_subset_dyadicCube (hjk : j ≤ k) (hx : x ∈ dyadicCube j m) :
    dyadicCube j m ⊆ dyadicCube k (dyadicIndex k x) :=
  fun _ hy => dyadicIndex_eq_of_le hjk (hy.trans hx.symm)

/-- Dyadic cubes are nonempty: the cube `Q(k, m)` contains its corner `m 2ᵏ`. -/
theorem dyadicCube_nonempty (k : ℤ) (m : ι → ℤ) : (dyadicCube k m).Nonempty :=
  ⟨fun i => m i * 2 ^ k, funext fun i => by
    rw [dyadicIndex_apply, mul_div_cancel_right₀ _ (zpow_ne_zero k two_ne_zero), Int.floor_intCast]⟩

/-- The centre `(m + 1/2) 2ᵏ` of a dyadic cube lies in it. -/
theorem centre_mem_dyadicCube (k : ℤ) (m : ι → ℤ) :
    (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k) ∈ dyadicCube k m := by
  rw [dyadicCube_eq_pi]
  intro i _
  have h := zpow_pos (two_pos : (0 : ℝ) < 2) k
  constructor <;> nlinarith

/-- Two dyadic cubes of the same level are disjoint if and only if they are distinct. -/
@[simp]
theorem disjoint_dyadicCube : Disjoint (dyadicCube k m) (dyadicCube k m') ↔ m ≠ m' := by
  refine ⟨fun h hm => ?_, fun h => Set.disjoint_left.2 fun _ hx hx' => h (hx.symm.trans hx')⟩
  subst hm
  exact (dyadicCube_nonempty k m).ne_empty (disjoint_self.1 h)

/-- Of two dyadic cubes, either the one of lower level is contained in the other or they are
disjoint. -/
theorem dyadicCube_subset_or_disjoint (hjk : j ≤ k) (m m' : ι → ℤ) :
    dyadicCube j m ⊆ dyadicCube k m' ∨ Disjoint (dyadicCube j m) (dyadicCube k m') := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨x, hxj, hxk⟩
  rw [← mem_dyadicCube.1 hxk]
  exact dyadicCube_subset_dyadicCube hjk hxj

/-- A dyadic cube is the union of the dyadic cubes of any finer level contained in it. -/
theorem dyadicCube_eq_biUnion_dyadicCube_subset (hjk : j ≤ k) (m : ι → ℤ) :
    dyadicCube k m =
      ⋃ m' ∈ {m' : ι → ℤ | dyadicCube j m' ⊆ dyadicCube k m}, dyadicCube j m' := by
  refine Subset.antisymm (fun x hx => mem_biUnion (x := dyadicIndex j x) ?_
    (mem_dyadicCube_dyadicIndex j x)) (iUnion₂_subset fun _ hm' => hm')
  have hsub := dyadicCube_subset_dyadicCube hjk (mem_dyadicCube_dyadicIndex j x)
  rw [mem_dyadicCube.1 hx] at hsub
  exact hsub

/-- The integral of an `ℝ≥0∞`-valued function over a dyadic cube of level `k` is the sum of its
integrals over the dyadic cubes of a finer level `j ≤ k` contained in it, for every measure. -/
theorem setLIntegral_dyadicCube_eq_tsum_dyadicCube_subset [Finite ι] {μ : Measure (ι → ℝ)}
    (hjk : j ≤ k) (m : ι → ℤ) (f : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ x in dyadicCube k m, f x ∂μ =
      ∑' m' : {m' : ι → ℤ | dyadicCube j m' ⊆ dyadicCube k m},
        ∫⁻ x in dyadicCube j m', f x ∂μ := by
  conv_lhs => rw [dyadicCube_eq_biUnion_dyadicCube_subset hjk m]
  exact lintegral_biUnion (Set.to_countable _) (fun _ _ => measurableSet_dyadicCube _ _)
    (fun _ _ _ _ hne => disjoint_dyadicCube.2 hne) f

/-- The integral of an `ℝ≥0∞`-valued function is the sum of its integrals over the dyadic cubes of
any level `k`, for every measure. -/
theorem lintegral_eq_tsum_dyadicCube [Finite ι] {μ : Measure (ι → ℝ)} (k : ℤ)
    (f : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ∑' m : ι → ℤ, ∫⁻ x in dyadicCube k m, f x ∂μ := by
  have hunion : ⋃ m : ι → ℤ, dyadicCube k m = univ :=
    iUnion_eq_univ_iff.2 fun x => ⟨_, mem_dyadicCube_dyadicIndex k x⟩
  rw [← lintegral_iUnion (measurableSet_dyadicCube k)
    (fun _ _ hne => disjoint_dyadicCube.2 hne) f, hunion, setLIntegral_univ]

/-- In positive dimension, a dyadic cube contained in another one has at most its level. -/
theorem le_of_dyadicCube_subset [Nonempty ι] (h : dyadicCube j m ⊆ dyadicCube k m') : j ≤ k := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h2j : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  have hne := dyadicCube_nonempty j m
  rw [dyadicCube_eq_pi] at hne
  rw [dyadicCube_eq_pi, dyadicCube_eq_pi] at h
  obtain ⟨ha, hb⟩ := (Ico_subset_Ico_iff (by nlinarith)).1
    ((pi_subset_pi_iff.1 h).resolve_right hne.ne_empty i (mem_univ i))
  rw [← zpow_le_zpow_iff_right₀ (one_lt_two (α := ℝ))]
  nlinarith

/-- The dyadic cubes of all levels form a π-system: two dyadic cubes that meet are nested, so
their intersection is one of them. -/
theorem isPiSystem_dyadicCube : IsPiSystem {s : Set (ι → ℝ) | ∃ k m, dyadicCube k m = s} := by
  -- A dyadic cube is a fibre of the dyadic index map.
  have hcube (k : ℤ) (m : ι → ℤ) : dyadicCube k m = dyadicIndex k ⁻¹' {m} :=
    Set.ext fun _ => mem_dyadicCube
  -- Lower levels are finer, so the levels are indexed by `ℤᵒᵈ`.
  convert isPiSystem_setOf_preimage_singleton (ι := ℤᵒᵈ) (X := ι → ℝ)
    (f := fun k => dyadicIndex (OrderDual.ofDual k))
    fun _ _ hkj _ _ h => dyadicIndex_eq_of_le (OrderDual.ofDual_le_ofDual.2 hkj) h using 1
  ext s
  simp only [hcube, Set.mem_ofPred_eq, OrderDual.exists, OrderDual.ofDual_toDual,
    eq_comm (a := s)]

/-- **Maximal dyadic cubes.** In a family `T` of dyadic cubes, recorded by level and position, whose
levels are bounded above, the cubes maximal for inclusion form a pairwise disjoint subfamily `T'`,
and every cube of `T` lies in a cube of `T'`. -/
theorem exists_subset_pairwiseDisjoint_forall_dyadicCube_subset {T : Set (ℤ × (ι → ℤ))} {N : ℤ}
    (hT : ∀ p ∈ T, p.1 ≤ N) :
    ∃ T' ⊆ T, T'.PairwiseDisjoint (fun p => dyadicCube p.1 p.2) ∧
      ∀ p ∈ T, ∃ p' ∈ T', dyadicCube p.1 p.2 ⊆ dyadicCube p'.1 p'.2 := by
  -- `T'` consists of the cubes of `T` contained in no cube of `T` of higher level.
  refine ⟨{p ∈ T | ∀ p' ∈ T, dyadicCube p.1 p.2 ⊆ dyadicCube p'.1 p'.2 → p'.1 ≤ p.1},
    sep_subset _ _, ?_, fun p hp => ?_⟩
  · have key : ∀ p ∈ {p ∈ T | ∀ p' ∈ T, dyadicCube p.1 p.2 ⊆ dyadicCube p'.1 p'.2 → p'.1 ≤ p.1},
        ∀ p' ∈ T, p.1 ≤ p'.1 → p ≠ p' → Disjoint (dyadicCube p.1 p.2) (dyadicCube p'.1 p'.2) := by
      intro p hp p' hp' hle hne
      refine (dyadicCube_subset_or_disjoint hle p.2 p'.2).resolve_left fun hsub => hne ?_
      -- A cube of `T'` inside another cube of `T` has the same level, hence is equal to it.
      have heq : p.1 = p'.1 := le_antisymm hle (hp.2 p' hp' hsub)
      rw [← heq] at hsub
      exact Prod.ext heq (not_not.1 fun h =>
        (dyadicCube_nonempty _ _).ne_empty ((disjoint_dyadicCube.2 h).eq_bot_of_le hsub))
    intro p hp p' hp' hne
    rcases le_total p.1 p'.1 with h | h
    · exact key p hp p' hp'.1 h hne
    · exact (key p' hp' p hp.1 h hne.symm).symm
  · -- The cube of `T` containing `p` of greatest level is maximal.
    obtain ⟨j₀, ⟨p₀, hp₀T, rfl, hp₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
      (P := fun j => ∃ p' ∈ T, p'.1 = j ∧ dyadicCube p.1 p.2 ⊆ dyadicCube p'.1 p'.2)
      ⟨N, fun j ⟨p', hp', hpj, _⟩ => hpj ▸ hT p' hp'⟩ ⟨p.1, p, hp, rfl, subset_rfl⟩
    exact ⟨p₀, ⟨hp₀T, fun p' hp' hsub => hmax _ ⟨p', hp', rfl, hp₀.trans hsub⟩⟩, hp₀⟩

/-- The interior of a dyadic cube is the open box with the same corners. -/
theorem interior_dyadicCube [Finite ι] (k : ℤ) (m : ι → ℤ) :
    interior (dyadicCube k m) = univ.pi fun i => Ioo ((m i : ℝ) * 2 ^ k) ((m i + 1) * 2 ^ k) := by
  rw [dyadicCube_eq_pi, interior_pi_set finite_univ]
  simp only [interior_Ico]

/-- No coordinate of an interior point of a dyadic cube vanishes: the coordinate hyperplanes
through the origin lie on the boundaries of the dyadic cubes. -/
theorem apply_ne_zero_of_mem_interior_dyadicCube [Finite ι] (hx : x ∈ interior (dyadicCube k m))
    (i : ι) : x i ≠ 0 := by
  rw [interior_dyadicCube] at hx
  obtain ⟨hl, hr⟩ := hx i (mem_univ i)
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  intro h0
  rw [h0] at hl hr
  have hl' : (m i : ℝ) < 0 := by nlinarith
  have hr' : (0 : ℝ) < m i + 1 := by nlinarith
  have : m i < 0 := by exact_mod_cast hl'
  have : 0 < m i + 1 := by exact_mod_cast hr'
  omega

section Fintype

variable [Fintype ι]

private theorem closedBall_dyadicCenter (k : ℤ) (m : ι → ℤ) :
    closedBall (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k) (2 ^ k / 2) =
      univ.pi fun i => Icc ((m i : ℝ) * 2 ^ k) ((m i + 1) * 2 ^ k) := by
  rw [closedBall_pi _ (by positivity)]
  refine pi_congr rfl fun i _ => ?_
  rw [Real.closedBall_eq_Icc]
  congr 1 <;> ring

/-- A dyadic cube is contained in the closed sup-norm ball around its centre whose radius is half
its side length. -/
theorem dyadicCube_subset_closedBall (k : ℤ) (m : ι → ℤ) :
    dyadicCube k m ⊆ closedBall (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k) (2 ^ k / 2) := by
  rw [closedBall_dyadicCenter, dyadicCube_eq_pi]
  exact pi_mono fun _ _ => Ico_subset_Icc_self

/-- A dyadic cube contains the open sup-norm ball around its centre whose radius is half its side
length. -/
theorem ball_subset_dyadicCube (k : ℤ) (m : ι → ℤ) :
    ball (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k) (2 ^ k / 2) ⊆ dyadicCube k m := by
  intro x hx
  rw [dyadicCube_eq_pi]
  intro i _
  have hi := (dist_le_pi_dist x _ i).trans_lt hx
  rw [Real.dist_eq, abs_sub_lt_iff] at hi
  constructor <;> linarith

/-- Up to a null set, a dyadic cube is the closed sup-norm ball around its centre whose radius is
half its side length. -/
theorem dyadicCube_ae_eq_closedBall (k : ℤ) (m : ι → ℤ) :
    dyadicCube k m =ᵐ[volume] closedBall (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k) (2 ^ k / 2) := by
  rw [closedBall_dyadicCenter, dyadicCube_eq_pi, volume_pi]
  exact Measure.pi_Ico_ae_eq_pi_Icc

/-- The closure of a dyadic cube is the closed sup-norm ball around its centre whose radius is half
its side length. -/
theorem closure_dyadicCube (k : ℤ) (m : ι → ℤ) :
    closure (dyadicCube k m) = closedBall (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k) (2 ^ k / 2) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  rw [closedBall_dyadicCenter, dyadicCube_eq_pi, closure_pi_set]
  exact pi_congr rfl fun i _ => closure_Ico (mul_lt_mul_of_pos_right (lt_add_one _) h2).ne

/-- Over an empty index type, every dyadic cube is the closed ball `closedBall c r` for `0 ≤ r`. -/
theorem dyadicCube_eq_closedBall_of_isEmpty [IsEmpty ι] {c : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) (k : ℤ)
    (m : ι → ℤ) : dyadicCube k m = closedBall c r := by
  ext x
  simp [mem_closedBall, Subsingleton.elim x c, hr]

/-- Two points of a dyadic cube of level `k` are at sup distance less than its side length `2ᵏ`. -/
theorem dist_lt_of_mem_dyadicCube (hx : x ∈ dyadicCube k m) (hy : y ∈ dyadicCube k m) :
    dist x y < 2 ^ k := by
  rw [dyadicCube_eq_pi] at hx hy
  rw [dist_pi_lt_iff (zpow_pos two_pos k)]
  intro i
  have hxi := hx i (mem_univ i)
  have hyi := hy i (mem_univ i)
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> nlinarith [hxi.1, hxi.2, hyi.1, hyi.2]

omit [Fintype ι] in
/-- A bounded set meets only finitely many dyadic cubes of each level. -/
theorem _root_.Bornology.IsBounded.finite_image_dyadicIndex [Finite ι] {s : Set (ι → ℝ)}
    (hs : Bornology.IsBounded s) (k : ℤ) : (dyadicIndex k '' s).Finite := by
  have := Fintype.ofFinite ι
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  refine (Set.Finite.pi (t := fun _ : ι => Icc ⌊-R / 2 ^ k⌋ ⌊R / 2 ^ k⌋)
    fun _ => finite_Icc _ _).subset ?_
  rintro _ ⟨x, hx, rfl⟩ i -
  have hxi : |x i| ≤ R := by
    simpa using (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 (hR hx))
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  rw [dyadicIndex_apply]
  exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right (neg_le_of_abs_le hxi) h2.le),
    Int.floor_le_floor (div_le_div_of_nonneg_right (le_of_abs_le hxi) h2.le)⟩

/-- A sup-norm ball of radius `ρ` with `2 ρ ≤ 2ᵏ` meets at most `2ⁿ` dyadic cubes of level `k`. -/
theorem exists_card_le_ball_subset_biUnion_dyadicCube (x : ι → ℝ) {ρ : ℝ} {k : ℤ}
    (h : 2 * ρ ≤ 2 ^ k) :
    ∃ Y : Finset (ι → ℤ), Y.card ≤ 2 ^ Fintype.card ι ∧ ball x ρ ⊆ ⋃ y ∈ Y, dyadicCube k y := by
  classical
  set a : ι → ℤ := fun i => ⌊(x i - ρ) / 2 ^ k⌋
  refine ⟨Finset.univ.image fun b : ι → Fin 2 => fun i => a i + b i,
    Finset.card_image_le.trans (by simp), fun z hz => ?_⟩
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  -- in each coordinate the dyadic index of `z` is `a i` or `a i + 1`, since an open interval of
  -- length at most `2ᵏ` meets at most two dyadic intervals of length `2ᵏ`
  have hbd (i : ι) : a i ≤ dyadicIndex k z i ∧ dyadicIndex k z i ≤ a i + 1 := by
    have hzi := (dist_le_pi_dist z x i).trans_lt (mem_ball.1 hz)
    rw [Real.dist_eq, abs_sub_lt_iff] at hzi
    rw [dyadicIndex_apply]
    refine ⟨Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) h2.le), ?_⟩
    rw [← Int.floor_add_one]
    refine Int.floor_le_floor ?_
    rw [div_add_one h2.ne', div_le_div_iff_of_pos_right h2]
    linarith
  refine mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ
    fun i => if dyadicIndex k z i = a i then 0 else 1), mem_dyadicCube.2 (funext fun i => ?_)⟩
  obtain ⟨h1, h2⟩ := hbd i
  split_ifs with hi <;> simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    add_zero] <;> omega

/-- If `x` lies outside the open sup-norm ball of radius `3 · 2ᵏ / 2` about the centre of a
dyadic cube `Q` of level `k`, the concentric cube of three times its side, and the ball `B(x, ρ)`
meets `Q`, then `Q ⊆ B(x, 2 ρ)`. -/
theorem dyadicCube_subset_ball_two_mul {ρ : ℝ}
    (hx : x ∉ ball (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k) (3 * (2 ^ k / 2)))
    (hne : (ball x ρ ∩ dyadicCube k m).Nonempty) : dyadicCube k m ⊆ ball x (2 * ρ) := by
  obtain ⟨y, hyB, hyQ⟩ := hne
  have hxc := le_of_not_gt (mt mem_ball.2 hx)
  have hyc := mem_closedBall.1 (dyadicCube_subset_closedBall k m hyQ)
  have hxy := mem_ball.1 hyB
  intro z hz
  have hyz := dist_lt_of_mem_dyadicCube hyQ hz
  rw [mem_ball]
  linarith [dist_triangle x y (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k), dist_triangle z y x,
    dist_comm z y, dist_comm y x]

/-- A dyadic cube of level `k` has volume `(2ᵏ)ⁿ`. -/
theorem volume_dyadicCube (k : ℤ) (m : ι → ℤ) :
    volume (dyadicCube k m) = ENNReal.ofReal ((2 ^ k) ^ Fintype.card ι) := by
  simp [dyadicCube_eq_pi, Real.volume_pi_Ico, add_one_mul, ENNReal.ofReal_pow, zpow_nonneg]

/-- Dyadic cubes have positive volume. -/
theorem volume_dyadicCube_pos (k : ℤ) (m : ι → ℤ) : 0 < volume (dyadicCube k m) := by
  rw [volume_dyadicCube]
  exact ENNReal.ofReal_pos.2 (by positivity)

/-- Dyadic cubes have finite volume. -/
theorem volume_dyadicCube_ne_top (k : ℤ) (m : ι → ℤ) : volume (dyadicCube k m) ≠ ∞ := by
  rw [volume_dyadicCube]
  exact ENNReal.ofReal_ne_top

/-- The sum of the real volumes of a pairwise disjoint family of dyadic cubes equals the real
volume of their union. -/
theorem tsum_volume_real_dyadicCube {T : Set (ℤ × (ι → ℤ))}
    (hdisj : T.PairwiseDisjoint (fun p => dyadicCube p.1 p.2)) :
    (∑' p : T, volume.real (dyadicCube p.val.1 p.val.2)) =
      volume.real (⋃ p ∈ T, dyadicCube p.1 p.2) := by
  have h1 := measure_biUnion (μ := volume) (Set.to_countable T) hdisj
    (fun p _ => measurableSet_dyadicCube p.1 p.2)
  rw [Measure.real_def, h1, ENNReal.tsum_toReal_eq (fun p => volume_dyadicCube_ne_top _ _)]
  rfl

/-- Passing to the next dyadic level multiplies the volume of a cube by `2ⁿ`. -/
theorem volume_dyadicCube_add_one (k : ℤ) (m m' : ι → ℤ) :
    volume (dyadicCube (k + 1) m') = 2 ^ Fintype.card ι * volume (dyadicCube k m) := by
  simp [volume_dyadicCube, zpow_add_one₀, mul_pow, ENNReal.ofReal_mul, mul_comm]

/-- The position of the cell of a lattice that contains a point depends measurably on the point. -/
theorem measurable_floor_sub_div {ι : Type*} (a h : ι → ℝ) :
    Measurable fun (x : ι → ℝ) i ↦ ⌊(x i - a i) / h i⌋ :=
  .of_eval fun i ↦ Int.measurable_floor.comp (by fun_prop)

/-- **The cells of a lattice all have the same volume.** For spans `h i ≠ 0` of any sign and centres
`a i`, the map `x ↦ (⌊(xᵢ - aᵢ) / hᵢ⌋)ᵢ`, sending a point to the position of its cell in the lattice
`∏ᵢ (aᵢ + hᵢ ℤ)`, carries Lebesgue measure on `ι → ℝ` to `|∏ᵢ hᵢ|` times counting measure on
`ι → ℤ`. -/
theorem map_volume_floor_sub_div (a : ι → ℝ) {h : ι → ℝ} (hh : ∀ i, h i ≠ 0) :
    (volume : Measure (ι → ℝ)).map (fun x i ↦ ⌊(x i - a i) / h i⌋) =
      ENNReal.ofReal |∏ i, h i| • Measure.count := by
  refine Measure.ext_of_singleton fun m ↦ ?_
  have hpre : (fun (x : ι → ℝ) (i : ι) ↦ ⌊(x i - a i) / h i⌋) ⁻¹' {m} =
      univ.pi fun i ↦ (· + -a i) ⁻¹' ((· * (h i)⁻¹) ⁻¹' Ico (m i : ℝ) (m i + 1)) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, funext_iff, Int.floor_eq_iff, mem_univ_pi, mem_Ico,
      div_eq_mul_inv, sub_eq_add_neg]
  have hvol (i : ι) : volume ((· + -a i) ⁻¹' ((· * (h i)⁻¹) ⁻¹' Ico (m i : ℝ) (m i + 1))) =
      ENNReal.ofReal |h i| := by
    rw [measure_preimage_add_right, Real.volume_preimage_mul_right (inv_ne_zero (hh i)), inv_inv]
    simp
  rw [Measure.map_apply (measurable_floor_sub_div a h) (measurableSet_singleton m), hpre,
    volume_pi_pi, Finset.prod_congr rfl fun i _ ↦ hvol i,
    ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ abs_nonneg _, ← Finset.abs_prod]
  simp

/-- **The cells of side `r` all have volume `rⁿ`.** For `r > 0`, the map `x ↦ (⌊xᵢ / r⌋)ᵢ`,
sending a point to the position of the cell `∏ᵢ [mᵢ r, (mᵢ + 1) r)` containing it, carries
Lebesgue measure on `ι → ℝ` to `rⁿ` times counting measure on `ι → ℤ`. For `r = 2ᵏ` the map is
`TauCeti.dyadicIndex k`. -/
theorem map_volume_floor_div {r : ℝ} (hr : 0 < r) :
    (volume : Measure (ι → ℝ)).map (fun x i ↦ ⌊x i / r⌋) =
      ENNReal.ofReal (r ^ Fintype.card ι) • Measure.count := by
  simpa [abs_of_pos hr] using map_volume_floor_sub_div (0 : ι → ℝ) fun _ ↦ hr.ne'

/-- The closed sup-norm ball about the centre of a dyadic cube of level `k` whose radius is `c`
times half the side of the cube, the concentric cube of `c` times its side, has at most `cⁿ` times
the volume of the cube. -/
theorem volume_closedBall_dyadicCube_le (c : ℝ) (k : ℤ) (m : ι → ℤ) :
    volume (closedBall (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k) (c * (2 ^ k / 2))) ≤
      ENNReal.ofReal c ^ Fintype.card ι * volume (dyadicCube k m) := by
  rcases lt_or_ge c 0 with hc | hc
  · rw [closedBall_eq_empty.2 (mul_neg_of_neg_of_pos hc (by positivity)), measure_empty]
    exact zero_le
  have hr : (2 : ℝ) * (c * (2 ^ k / 2)) = c * 2 ^ k := by ring
  rw [Real.volume_pi_closedBall _ (by positivity), volume_dyadicCube, hr, mul_pow,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hc]

/-- The open sup-norm ball about the centre of a dyadic cube of level `k` whose radius is `c` times
half the side of the cube has at most `cⁿ` times the volume of the cube. -/
theorem volume_ball_dyadicCube_le (c : ℝ) (k : ℤ) (m : ι → ℤ) :
    volume (ball (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k) (c * (2 ^ k / 2))) ≤
      ENNReal.ofReal c ^ Fintype.card ι * volume (dyadicCube k m) :=
  (measure_mono ball_subset_closedBall).trans (volume_closedBall_dyadicCube_le c k m)

/-- In positive dimension, dyadic cubes become arbitrarily large as the level tends to `+∞`. -/
theorem tendsto_volume_dyadicCube_atTop [Nonempty ι] (m : ℤ → ι → ℤ) :
    Tendsto (fun k => volume (dyadicCube k (m k))) atTop (𝓝 ∞) := by
  simp_rw [volume_dyadicCube]
  refine ENNReal.tendsto_ofReal_atTop.comp <|
    (tendsto_pow_atTop Fintype.card_ne_zero).comp <|
      tendsto_atTop_atTop_of_monotone (fun _ _ h => zpow_le_zpow_right₀ one_le_two h) fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt b
  exact ⟨n, hn.le.trans <| by exact_mod_cast (Nat.lt_two_pow_self).le⟩

/-- In positive dimension, the dyadic cubes `Q` with `δ |Q| < a`, for `δ ≠ 0` and `a` finite, have
bounded level. -/
theorem exists_forall_lt_of_mul_volume_dyadicCube_lt [Nonempty ι] {a δ : ℝ≥0∞} (hδ : δ ≠ 0)
    (ha : a ≠ ∞) : ∃ N : ℤ, ∀ (k : ℤ) (m : ι → ℤ), δ * volume (dyadicCube k m) < a → k < N := by
  have h : Tendsto (fun k : ℤ => δ * volume (dyadicCube k fun _ : ι => (0 : ℤ))) atTop (𝓝 ∞) := by
    have h := ENNReal.Tendsto.const_mul (a := δ)
      (tendsto_volume_dyadicCube_atTop fun _ (_ : ι) => (0 : ℤ)) (.inl ENNReal.top_ne_zero)
    rwa [ENNReal.mul_top hδ] at h
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h).1 a ha.lt_top)
  refine ⟨N, fun k m hk => lt_of_not_ge fun hNk => ?_⟩
  have hlt := hN k hNk
  rw [volume_dyadicCube] at hlt hk
  exact (hlt.trans hk).false

/-- Lebesgue's differentiation theorem along dyadic cubes for an integrable `g`. -/
private theorem ae_tendsto_setLAverage_dyadicCube_of_lintegral_ne_top {g : (ι → ℝ) → ℝ≥0∞}
    (hg : AEMeasurable g) (hg' : ∫⁻ x, g x ≠ ∞) :
    ∀ᵐ x, Tendsto (fun k => ⨍⁻ y in dyadicCube k (dyadicIndex k x), g y ∂volume) atBot
      (𝓝 (g x)) := by
  let c : ℤ → (ι → ℝ) → ι → ℝ := fun k x i => ((dyadicIndex k x i : ℝ) + 2⁻¹) * 2 ^ k
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily volume 1).ae_tendsto_lintegral_div hg hg']
    with x hx
  have hδ : Tendsto (fun k : ℤ => (2 : ℝ) ^ k / 2) atBot (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => mem_Ioi.2 (by positivity)⟩
    have htwo : Tendsto (fun k : ℤ => (2 : ℝ) ^ k) atBot (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, Real.rpow_intCast] using
        (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
          ((tendsto_intCast_atBot_iff (R := ℝ)).2 tendsto_id)
    simpa using htwo.div_const 2
  have hball := IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt volume (c · x) _ hδ
    (Eventually.of_forall fun k => by
      rw [one_mul]
      exact dyadicCube_subset_closedBall k _ (mem_dyadicCube_dyadicIndex k x))
  refine (hx.comp hball).congr fun k => ?_
  simp only [Function.comp_apply, setLAverage_eq]
  rw [setLIntegral_congr (dyadicCube_ae_eq_closedBall k (dyadicIndex k x)),
    measure_congr (dyadicCube_ae_eq_closedBall k (dyadicIndex k x))]

/-- **Lebesgue's differentiation theorem along dyadic cubes**: for a locally integrable `g`, at
almost every `x` the averages of `g` over the dyadic cubes containing `x` converge to `g x` as the
level tends to `-∞`. -/
theorem ae_tendsto_setLAverage_dyadicCube {g : (ι → ℝ) → ℝ≥0∞} (hg : LocallyIntegrable g) :
    ∀ᵐ x, Tendsto (fun k => ⨍⁻ y in dyadicCube k (dyadicIndex k x), g y ∂volume) atBot
      (𝓝 (g x)) := by
  -- On each cube `Q` of level `0`, apply the integrable case to `g` restricted to `Q`; the cubes
  -- of level at most `0` containing a point of `Q` lie in `Q`.
  have hQ (m : ι → ℤ) : ∀ᵐ x, x ∈ dyadicCube 0 m → Tendsto
      (fun k => ⨍⁻ y in dyadicCube k (dyadicIndex k x), g y ∂volume) atBot (𝓝 (g x)) := by
    have hm := measurableSet_dyadicCube (0 : ℤ) m
    have hint : ∫⁻ x, (dyadicCube 0 m).indicator g x ≠ ∞ := by
      rw [lintegral_indicator hm]
      refine ne_top_of_le_ne_top ?_ (lintegral_mono_set (dyadicCube_subset_closedBall 0 m))
      simpa only [eNorm_eq_self] using (hg.integrableOn_isCompact (isCompact_closedBall _ _)).2.ne
    filter_upwards [ae_tendsto_setLAverage_dyadicCube_of_lintegral_ne_top
      (hg.aestronglyMeasurable.aemeasurable.indicator hm) hint]
      with x hx hxm
    rw [indicator_of_mem hxm] at hx
    refine hx.congr' ?_
    filter_upwards [eventually_le_atBot 0] with k hk
    have hsub : dyadicCube k (dyadicIndex k x) ⊆ dyadicCube 0 m := by
      simpa only [mem_dyadicCube.1 hxm] using
        dyadicCube_subset_dyadicCube hk (mem_dyadicCube_dyadicIndex k x)
    simp only [setLAverage_eq]
    rw [setLIntegral_indicator hm, inter_eq_right.2 hsub]
  filter_upwards [ae_all_iff.2 hQ] with x hx using hx _ (mem_dyadicCube_dyadicIndex 0 x)

end Fintype

end TauCeti
