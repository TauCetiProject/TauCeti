/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import TauCeti.MeasureTheory.Constructions.Polish.SeparatesPoints
import TauCeti.MeasureTheory.MeasurableSpace.Comap
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Shifted dyadic grids

A single dyadic grid is badly placed for some cubes: a small cube straddling the hyperplane
`x₁ = 0` lies in no dyadic cube of comparable size. The remedy, the *one-third trick*, uses
`3ⁿ` translates of the dyadic grid instead of one. For a shift parameter `a : ι → Fin 3` the
cubes of level `k` are the half-open boxes

`Qᵃ(k, m) = ∏ᵢ [(mᵢ + (-1)ᵏ aᵢ / 3) 2ᵏ, (mᵢ + 1 + (-1)ᵏ aᵢ / 3) 2ᵏ)`

(`TauCeti.shiftedDyadicCube`), so the grid of level `k` is the standard one translated by
`(-1)ᵏ a 2ᵏ / 3`. The shift `a = 0` gives the standard dyadic cubes. Because three times each
shift is an integer, the alternating sign makes the levels of each shifted grid nested, exactly
as for the standard grid (`TauCeti.shiftedDyadicIndex_add_one`,
`TauCeti.shiftedDyadicCube_subset_or_disjoint`).

The point of the construction is `TauCeti.exists_Icc_subset_shiftedDyadicCube_of_le`: every box
whose sides are at most `r > 0` lies in a cube of one of these grids whose side `2ᵏ` satisfies
`3r/2 < 2ᵏ ≤ 3r`. This is what lets averages over arbitrary cubes be compared with averages
over the cubes of the `3ⁿ` shifted dyadic grids, each of which is nested like the standard one.

## Main declarations

* `TauCeti.shiftedDyadicIndex`, `TauCeti.shiftedDyadicCube`,
  `TauCeti.shiftedDyadicCube_eq_pi`: the shifted dyadic cubes and the position of the cube of
  a given level containing a point.
* `TauCeti.shiftedDyadicCube_eq_preimage_dyadicCube`, `TauCeti.shiftedDyadicCube_zero`: a
  shifted dyadic cube is a translate of a standard one, and the zero shift gives the standard
  dyadic cubes.
* `TauCeti.shiftedDyadicIndex_add_one`, `TauCeti.shiftedDyadicCube_subset_shiftedDyadicCube`,
  `TauCeti.shiftedDyadicCube_subset_or_disjoint`: the levels of a shifted grid are nested.
* `TauCeti.volume_shiftedDyadicCube`: a shifted dyadic cube of level `k` has volume `(2ᵏ)ⁿ`, and
  `TauCeti.shiftedDyadicCube_subset_closedBall` places it in the closed sup-norm ball of the same
  volume around its centre. It contains the open ball (`TauCeti.ball_subset_shiftedDyadicCube`),
  so it agrees with it up to a null set for every additive Haar measure
  (`TauCeti.shiftedDyadicCube_ae_eq_ball`).
* `TauCeti.comap_shiftedDyadicIndex_eq_generateFrom`, `TauCeti.antitone_comap_shiftedDyadicIndex`:
  the σ-algebra of the cubes of level `k` of a grid, which decreases as `k` grows.
* `TauCeti.iSup_comap_shiftedDyadicIndex`, `TauCeti.generateFrom_shiftedDyadicCube`: the cubes of
  a shifted dyadic grid generate the Borel σ-algebra.
* `TauCeti.exists_Icc_subset_shiftedDyadicCube`: a box whose sides are at most `2 · 2ᵏ / 3` lies
  in a shifted dyadic cube of level `k`.
* `TauCeti.exists_Icc_subset_shiftedDyadicCube_of_le`,
  `TauCeti.exists_closedBall_subset_shiftedDyadicCube`: a box of sides at most `r`, or a closed
  sup-norm ball of radius `ρ`, lies in a shifted dyadic cube of side at most `3r`, respectively
  `6ρ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.2, pp. 193–196.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal

variable {ι : Type*}

/-- The position of the cube of level `k` of the shifted dyadic grid with shift `a` containing
`x`: its `i`-th coordinate is `⌊xᵢ / 2ᵏ - (-1)ᵏ aᵢ / 3⌋`. -/
noncomputable def shiftedDyadicIndex (a : ι → Fin 3) (k : ℤ) (x : ι → ℝ) : ι → ℤ :=
  fun i => ⌊x i / 2 ^ k - (-1) ^ k * (a i : ℕ) / 3⌋

@[simp]
theorem shiftedDyadicIndex_apply (a : ι → Fin 3) (k : ℤ) (x : ι → ℝ) (i : ι) :
    shiftedDyadicIndex a k x i = ⌊x i / 2 ^ k - (-1) ^ k * (a i : ℕ) / 3⌋ :=
  (rfl)

/-- The **shifted dyadic cube** of level `k` at position `m` in the grid with shift `a`: the
points whose shifted dyadic index of level `k` is `m`, that is, the half-open box
`∏ᵢ [(mᵢ + (-1)ᵏ aᵢ / 3) 2ᵏ, (mᵢ + 1 + (-1)ᵏ aᵢ / 3) 2ᵏ)` (`TauCeti.shiftedDyadicCube_eq_pi`). -/
def shiftedDyadicCube (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) : Set (ι → ℝ) :=
  {x | shiftedDyadicIndex a k x = m}

variable {a : ι → Fin 3} {j k : ℤ} {m m' : ι → ℤ} {x y : ι → ℝ}

@[simp]
theorem mem_shiftedDyadicCube : x ∈ shiftedDyadicCube a k m ↔ shiftedDyadicIndex a k x = m :=
  Iff.rfl

/-- Every point lies in the shifted dyadic cube of each level indexed by its own shifted dyadic
index. -/
theorem mem_shiftedDyadicCube_shiftedDyadicIndex (a : ι → Fin 3) (k : ℤ) (x : ι → ℝ) :
    x ∈ shiftedDyadicCube a k (shiftedDyadicIndex a k x) :=
  mem_shiftedDyadicCube.2 rfl

/-- The shifted dyadic cubes of level `k` are the fibres of the shifted dyadic index of
level `k`. -/
@[simp]
theorem preimage_shiftedDyadicIndex_singleton (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    shiftedDyadicIndex a k ⁻¹' {m} = shiftedDyadicCube a k m := by
  ext x
  simp

/-- The zero shift gives the standard dyadic index. -/
@[simp]
theorem shiftedDyadicIndex_zero (k : ℤ) (x : ι → ℝ) :
    shiftedDyadicIndex 0 k x = dyadicIndex k x := by
  ext i
  simp

/-- The zero shift gives the standard dyadic cubes. -/
@[simp]
theorem shiftedDyadicCube_zero (k : ℤ) (m : ι → ℤ) :
    shiftedDyadicCube 0 k m = dyadicCube k m := by
  ext x
  simp

/-- The shifted dyadic index of level `k` is the dyadic index of level `k` of the point translated
by `-(-1)ᵏ a 2ᵏ / 3`. -/
theorem shiftedDyadicIndex_eq_dyadicIndex_sub (a : ι → Fin 3) (k : ℤ) (x : ι → ℝ) :
    shiftedDyadicIndex a k x =
      dyadicIndex k (x - fun i => (-1 : ℝ) ^ k * (a i : ℕ) / 3 * 2 ^ k) := by
  ext i
  rw [shiftedDyadicIndex_apply, dyadicIndex_apply, Pi.sub_apply, sub_div,
    mul_div_cancel_right₀ _ (zpow_ne_zero k two_ne_zero)]

/-- The shifted dyadic grid of level `k` is the standard dyadic grid of level `k` translated by
`(-1)ᵏ a 2ᵏ / 3`. -/
theorem shiftedDyadicCube_eq_preimage_dyadicCube (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    shiftedDyadicCube a k m =
      (· - fun i => (-1 : ℝ) ^ k * (a i : ℕ) / 3 * 2 ^ k) ⁻¹' dyadicCube k m := by
  ext x
  rw [mem_preimage, mem_shiftedDyadicCube, mem_dyadicCube, shiftedDyadicIndex_eq_dyadicIndex_sub]

/-- In dimension zero every shifted dyadic cube is the whole space. -/
@[simp]
theorem shiftedDyadicCube_eq_univ [IsEmpty ι] (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    shiftedDyadicCube a k m = univ :=
  eq_univ_of_forall fun _ => mem_shiftedDyadicCube.2 (Subsingleton.elim _ _)

/-- A shifted dyadic cube is the half-open box
`∏ᵢ [(mᵢ + (-1)ᵏ aᵢ / 3) 2ᵏ, (mᵢ + 1 + (-1)ᵏ aᵢ / 3) 2ᵏ)`. -/
theorem shiftedDyadicCube_eq_pi (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    shiftedDyadicCube a k m = univ.pi fun i =>
      Ico (((m i : ℝ) + (-1) ^ k * (a i : ℕ) / 3) * 2 ^ k)
        (((m i : ℝ) + 1 + (-1) ^ k * (a i : ℕ) / 3) * 2 ^ k) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  ext x
  simp only [mem_shiftedDyadicCube, funext_iff, shiftedDyadicIndex_apply, Int.floor_eq_iff,
    mem_univ_pi, mem_Ico, le_sub_iff_add_le, sub_lt_iff_lt_add, le_div_iff₀ h2, div_lt_iff₀ h2]

/-- Shifted dyadic cubes are measurable. -/
theorem measurableSet_shiftedDyadicCube [Countable ι] (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    MeasurableSet (shiftedDyadicCube a k m) := by
  rw [shiftedDyadicCube_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- Shifted dyadic cubes are bounded. -/
theorem isBounded_shiftedDyadicCube (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    Bornology.IsBounded (shiftedDyadicCube a k m) := by
  rw [shiftedDyadicCube_eq_pi]
  exact Bornology.IsBounded.pi fun _ => isBounded_Ico _ _

/-- In finite dimension, shifted dyadic cubes have finite measure for every measure that is
finite on compact sets. -/
@[simp]
theorem measure_shiftedDyadicCube_ne_top [Finite ι] {μ : Measure (ι → ℝ)}
    [IsFiniteMeasureOnCompacts μ] (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    μ (shiftedDyadicCube a k m) ≠ ∞ := by
  have := Fintype.ofFinite ι
  exact (isBounded_shiftedDyadicCube a k m).measure_lt_top.ne

/-- In finite dimension, a locally integrable function is integrable on every shifted dyadic cube,
since the cube is bounded. -/
theorem _root_.MeasureTheory.LocallyIntegrable.integrableOn_shiftedDyadicCube [Finite ι]
    {E : Type*} [NormedAddCommGroup E] {μ : Measure (ι → ℝ)} {f : (ι → ℝ) → E}
    (hf : LocallyIntegrable f μ) (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    IntegrableOn f (shiftedDyadicCube a k m) μ := by
  have := Fintype.ofFinite ι
  exact hf.integrableOn_isCompact (isBounded_shiftedDyadicCube a k m).isCompact_closure
    |>.mono_set subset_closure

/-- A shifted dyadic cube of level `k` has volume `(2ᵏ)ⁿ`. -/
theorem volume_shiftedDyadicCube [Fintype ι] (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    volume (shiftedDyadicCube a k m) = ENNReal.ofReal ((2 ^ k) ^ Fintype.card ι) := by
  have h : ∀ i, (m i + 1 + (-1) ^ k * (a i : ℕ) / 3 : ℝ) * 2 ^ k -
      (m i + (-1) ^ k * (a i : ℕ) / 3) * 2 ^ k = 2 ^ k := fun i => by ring
  simp [shiftedDyadicCube_eq_pi, Real.volume_pi_Ico, h, ENNReal.ofReal_pow, zpow_nonneg]

/-- A shifted dyadic cube is contained in the closed sup-norm ball around its centre whose radius
is half its side length. -/
theorem shiftedDyadicCube_subset_closedBall [Fintype ι] (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    shiftedDyadicCube a k m ⊆
      closedBall (fun i => ((m i : ℝ) + (-1) ^ k * (a i : ℕ) / 3 + 2⁻¹) * 2 ^ k) (2 ^ k / 2) := by
  rw [shiftedDyadicCube_eq_pi, closedBall_pi _ (by positivity)]
  refine pi_mono fun i _ y hy => ?_
  rw [Real.closedBall_eq_Icc]
  constructor <;> linarith [hy.1, hy.2]

/-- A shifted dyadic cube contains the open sup-norm ball around its centre whose radius is half
its side length. -/
theorem ball_subset_shiftedDyadicCube [Fintype ι] (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    ball (fun i => ((m i : ℝ) + (-1) ^ k * (a i : ℕ) / 3 + 2⁻¹) * 2 ^ k) (2 ^ k / 2) ⊆
      shiftedDyadicCube a k m := by
  rw [shiftedDyadicCube_eq_pi, ball_pi _ (by positivity)]
  refine pi_mono fun i _ y hy => ?_
  rw [Real.ball_eq_Ioo] at hy
  constructor <;> linarith [hy.1, hy.2]

/-- For an additive Haar measure, a shifted dyadic cube agrees almost everywhere with the open
sup-norm ball around its centre whose radius is half its side length: it lies between that ball
and the closed ball, whose boundary is null. -/
theorem shiftedDyadicCube_ae_eq_ball [Fintype ι] (μ : Measure (ι → ℝ)) [μ.IsAddHaarMeasure]
    (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    shiftedDyadicCube a k m =ᵐ[μ]
      ball (fun i => ((m i : ℝ) + (-1) ^ k * (a i : ℕ) / 3 + 2⁻¹) * 2 ^ k) (2 ^ k / 2) :=
  ((shiftedDyadicCube_subset_closedBall a k m).eventuallySubset.congr .rfl
    (μ.addHaar_closedBall_ae_eq_ball_of_ne_zero _ _
      (by positivity : (0 : ℝ) < 2 ^ k / 2).ne')).antisymm
    (ball_subset_shiftedDyadicCube a k m).eventuallySubset

/-- Shifted dyadic cubes are nonempty: the cube `Qᵃ(k, m)` contains its corner. -/
theorem shiftedDyadicCube_nonempty (a : ι → Fin 3) (k : ℤ) (m : ι → ℤ) :
    (shiftedDyadicCube a k m).Nonempty := by
  refine ⟨fun i => ((m i : ℝ) + (-1) ^ k * (a i : ℕ) / 3) * 2 ^ k, ?_⟩
  rw [shiftedDyadicCube_eq_pi]
  intro i _
  have h := zpow_pos (two_pos : (0 : ℝ) < 2) k
  constructor <;> nlinarith

/-- Two shifted dyadic cubes of the same grid and level are disjoint if and only if they are
distinct. -/
@[simp]
theorem disjoint_shiftedDyadicCube :
    Disjoint (shiftedDyadicCube a k m) (shiftedDyadicCube a k m') ↔ m ≠ m' := by
  refine ⟨fun h hm => ?_, fun h => Set.disjoint_left.2 fun _ hx hx' => h (hx.symm.trans hx')⟩
  subst hm
  exact (shiftedDyadicCube_nonempty a k m).ne_empty (disjoint_self.1 h)

/-! ### Nesting of the levels -/

/-- The shifted dyadic index of level `k + 1` is obtained from the one of level `k` by adding
`(-1)ᵏ aᵢ`, halving and rounding down: the parent of a shifted dyadic cube. -/
theorem shiftedDyadicIndex_add_one (a : ι → Fin 3) (k : ℤ) (x : ι → ℝ) :
    shiftedDyadicIndex a (k + 1) x =
      fun i => (shiftedDyadicIndex a k x i + k.negOnePow * (a i : ℕ)) / 2 := by
  ext i
  have h : x i / 2 ^ (k + 1) - (-1) ^ (k + 1) * ((a i : ℕ) : ℝ) / 3 =
      (x i / 2 ^ k - (-1) ^ k * (a i : ℕ) / 3 +
        ((k.negOnePow * (a i : ℕ) : ℤ) : ℝ)) / (2 : ℕ) := by
    push_cast [Int.cast_negOnePow, zpow_add_one₀ (two_ne_zero' ℝ),
      zpow_add_one₀ (neg_ne_zero.2 (one_ne_zero' ℝ))]
    ring
  rw [shiftedDyadicIndex_apply, shiftedDyadicIndex_apply, h, Int.floor_div_natCast,
    Int.floor_add_intCast, Nat.cast_ofNat]

/-- Points in the same shifted dyadic cube of level `j` are in the same shifted dyadic cube of
every level `k ≥ j` of the same grid. -/
theorem shiftedDyadicIndex_eq_of_le (hjk : j ≤ k)
    (h : shiftedDyadicIndex a j x = shiftedDyadicIndex a j y) :
    shiftedDyadicIndex a k x = shiftedDyadicIndex a k y := by
  induction k, hjk using Int.leInduction with
  | base => exact h
  | succ k _ ih => rw [shiftedDyadicIndex_add_one, shiftedDyadicIndex_add_one, ih]

/-- A shifted dyadic cube of level `j` is contained in the cube of the same grid of each level
`k ≥ j` that meets it. -/
theorem shiftedDyadicCube_subset_shiftedDyadicCube (hjk : j ≤ k)
    (hx : x ∈ shiftedDyadicCube a j m) :
    shiftedDyadicCube a j m ⊆ shiftedDyadicCube a k (shiftedDyadicIndex a k x) :=
  fun _ hy => shiftedDyadicIndex_eq_of_le hjk (hy.trans hx.symm)

/-- Of two cubes of the same shifted dyadic grid, either the one of lower level is contained in
the other or they are disjoint. -/
theorem shiftedDyadicCube_subset_or_disjoint (hjk : j ≤ k) (m m' : ι → ℤ) :
    shiftedDyadicCube a j m ⊆ shiftedDyadicCube a k m' ∨
      Disjoint (shiftedDyadicCube a j m) (shiftedDyadicCube a k m') := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨x, hxj, hxk⟩
  rw [← mem_shiftedDyadicCube.1 hxk]
  exact shiftedDyadicCube_subset_shiftedDyadicCube hjk hxj

/-! ### The σ-algebras of the levels -/

/-- The σ-algebra generated by the shifted dyadic index of level `k` decreases as `k` grows: every
cube of a coarser level is a union of cubes of a finer level. -/
theorem antitone_comap_shiftedDyadicIndex (a : ι → Fin 3) :
    Antitone fun k => MeasurableSpace.comap (shiftedDyadicIndex a k) ⊤ := by
  intro j k hjk s hs
  refine MeasurableSpace.measurableSet_comap.2
    ⟨shiftedDyadicIndex a j '' s, trivial, Subset.antisymm ?_ (subset_preimage_image _ _)⟩
  rintro y ⟨x, hx, hxy⟩
  exact hs.preimage_singleton_subset_of_comap hx (shiftedDyadicIndex_eq_of_le hjk hxy).symm

section Finite

variable [Finite ι]

/-- In finite dimension the shifted dyadic index of each level is measurable: its fibres are the
cubes of that level. -/
theorem measurable_shiftedDyadicIndex (a : ι → Fin 3) (k : ℤ) :
    Measurable (shiftedDyadicIndex a k) :=
  measurable_to_countable' fun m => by simpa using measurableSet_shiftedDyadicCube a k m

/-- In finite dimension the shifted dyadic index of each level is measurable for the discrete
σ-algebra on positions: every set of positions has a Borel preimage. -/
theorem comap_shiftedDyadicIndex_le (a : ι → Fin 3) (k : ℤ) :
    MeasurableSpace.comap (shiftedDyadicIndex a k) ⊤ ≤
      (inferInstance : MeasurableSpace (ι → ℝ)) :=
  (@measurable_to_countable' (ι → ℤ) _ ⊤ _ _ _ fun m => by
    simpa using measurableSet_shiftedDyadicCube a k m).comap_le

/-- The σ-algebra generated by the shifted dyadic index of level `k` is the σ-algebra generated by
the cubes of level `k`. -/
theorem comap_shiftedDyadicIndex_eq_generateFrom (a : ι → Fin 3) (k : ℤ) :
    MeasurableSpace.comap (shiftedDyadicIndex a k) ⊤ =
      MeasurableSpace.generateFrom (range (shiftedDyadicCube a k)) := by
  refine le_antisymm (@measurable_to_countable' (ι → ℤ) (ι → ℝ) ⊤ _
    (.generateFrom (range (shiftedDyadicCube a k))) _ fun m => ?_).comap_le
    (MeasurableSpace.generateFrom_le ?_)
  · rw [preimage_shiftedDyadicIndex_singleton]
    exact MeasurableSpace.measurableSet_generateFrom (mem_range_self m)
  · rintro _ ⟨m, rfl⟩
    exact MeasurableSpace.measurableSet_comap.2
      ⟨{m}, trivial, preimage_shiftedDyadicIndex_singleton ..⟩

/-- **The levels of a shifted dyadic grid generate the Borel σ-algebra.** The shifted dyadic
indices of all levels separate points, since two points in the same cube of level `k` are within
`2ᵏ` of each other, so they generate the σ-algebra of the standard Borel space `ι → ℝ`
(`TauCeti.measurableSpace_eq_iSup_comap_of_separatesPoints`). -/
theorem iSup_comap_shiftedDyadicIndex (a : ι → Fin 3) :
    ⨆ k, MeasurableSpace.comap (shiftedDyadicIndex a k) ⊤ =
      (inferInstance : MeasurableSpace (ι → ℝ)) := by
  have := Fintype.ofFinite ι
  have htop : (inferInstance : MeasurableSpace (ι → ℤ)) = ⊤ :=
    eq_top_iff.2 fun _ _ => MeasurableSet.of_discrete
  rw [← htop]
  refine (measurableSpace_eq_iSup_comap_of_separatesPoints (β := fun _ : ℤ => ι → ℤ)
    (measurable_shiftedDyadicIndex a) fun x y hxy => ?_).symm
  refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  have hx := mem_shiftedDyadicCube_shiftedDyadicIndex a (-n) x
  have hy := mem_shiftedDyadicCube_shiftedDyadicIndex a (-n) y
  rw [hxy] at hx
  rw [shiftedDyadicCube_eq_preimage_dyadicCube] at hx hy
  have := dist_lt_of_mem_dyadicCube hx hy
  rw [dist_sub_right, zpow_neg, zpow_natCast, ← inv_pow] at this
  linarith

/-- In finite dimension, the cubes of a shifted dyadic grid generate the Borel σ-algebra of
`ι → ℝ`. The zero shift gives the standard dyadic cubes (`TauCeti.shiftedDyadicCube_zero`). -/
theorem generateFrom_shiftedDyadicCube (a : ι → Fin 3) :
    MeasurableSpace.generateFrom {s : Set (ι → ℝ) | ∃ k m, shiftedDyadicCube a k m = s} =
      MeasurableSpace.pi := by
  have h : {s : Set (ι → ℝ) | ∃ k m, shiftedDyadicCube a k m = s} =
      ⋃ k, range (shiftedDyadicCube a k) := by
    ext
    simp
  rw [h, ← MeasurableSpace.iSup_generateFrom]
  simp_rw [← comap_shiftedDyadicIndex_eq_generateFrom]
  exact iSup_comap_shiftedDyadicIndex a

end Finite

/-! ### Capturing boxes -/

/-- The shifted dyadic index is monotone in the point. -/
theorem monotone_shiftedDyadicIndex (a : ι → Fin 3) (k : ℤ) :
    Monotone (shiftedDyadicIndex a k) := fun _ _ hxy i =>
  Int.floor_mono (sub_le_sub_right (div_le_div_of_nonneg_right (hxy i) (zpow_nonneg zero_le_two k))
    _)

/-- If the two corners of a box lie in the same shifted dyadic cube, so does the whole box. -/
theorem Icc_subset_shiftedDyadicCube (h : shiftedDyadicIndex a k x = shiftedDyadicIndex a k y) :
    Icc x y ⊆ shiftedDyadicCube a k (shiftedDyadicIndex a k x) := fun _ hz =>
  le_antisymm (h ▸ monotone_shiftedDyadicIndex a k hz.2) (monotone_shiftedDyadicIndex a k hz.1)

/-- The one-dimensional one-third trick: if `U ≤ V ≤ U + 2/3`, one of the three shifts
`ε b / 3`, `b ∈ {0, 1, 2}`, puts no integer translate in `(U, V]`, for either sign `ε`. -/
private theorem exists_floor_sub_eq_floor_sub {U V : ℝ} (hUV : U ≤ V) (hV : V ≤ U + 2 / 3)
    {ε : ℤ} (hε : ε * ε = 1) :
    ∃ b : Fin 3, ⌊U - ε * (b : ℕ) / 3⌋ = ⌊V - ε * (b : ℕ) / 3⌋ := by
  set n := ⌊3 * U⌋
  have hn : (n : ℝ) ≤ 3 * U := Int.floor_le _
  have hn' : 3 * U < n + 1 := Int.lt_floor_add_one _
  have hr0 : 0 ≤ ε * n % 3 := Int.emod_nonneg _ (by norm_num)
  have : ε * n % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  refine ⟨⟨(ε * n % 3).toNat, by omega⟩, ?_⟩
  have hb : (((ε * n % 3).toNat : ℕ) : ℝ) = ((ε * n % 3 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hr0
  -- `ε b = n - 3 ε q` with `q = ε n / 3`, so the shift is `n / 3` up to an integer.
  have hεb : (ε : ℝ) * ((ε * n % 3 : ℤ) : ℝ) = n - 3 * ((ε * (ε * n / 3) : ℤ) : ℝ) := by
    have h1 := Int.emod_add_mul_ediv (ε * n) 3
    have : ε * (ε * n % 3) = n - 3 * (ε * (ε * n / 3)) := by
      linear_combination ε * h1 + n * hε
    exact_mod_cast this
  have key : ∀ W : ℝ, U ≤ W → W ≤ U + 2 / 3 →
      ⌊W - ε * (((ε * n % 3).toNat : ℕ) : ℝ) / 3⌋ = ε * (ε * n / 3) := fun W hUW hW => by
    rw [Int.floor_eq_iff, hb, hεb]
    push_cast
    constructor <;> linarith
  exact (key U le_rfl (by linarith)).trans (key V hUV hV).symm

/-- **The one-third trick.** A box whose sides are all at most `2 · 2ᵏ / 3` lies in a cube of
level `k` of one of the `3ⁿ` shifted dyadic grids. -/
theorem exists_Icc_subset_shiftedDyadicCube (k : ℤ) (h : ∀ i, y i - x i ≤ 2 / 3 * 2 ^ k) :
    ∃ (a : ι → Fin 3) (m : ι → ℤ), Icc x y ⊆ shiftedDyadicCube a k m := by
  by_cases hxy : x ≤ y
  · have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
    have hε : (-1 : ℝ) ^ k = ((k.negOnePow : ℤ) : ℝ) := (Int.cast_negOnePow ℝ k).symm
    have hεε : (k.negOnePow : ℤ) * k.negOnePow = 1 := by rw [← Units.val_mul, ← sq,
      Int.units_sq, Units.val_one]
    have hb : ∀ i, ∃ b : Fin 3, ⌊x i / 2 ^ k - (k.negOnePow : ℤ) * (b : ℕ) / 3⌋ =
        ⌊y i / 2 ^ k - (k.negOnePow : ℤ) * (b : ℕ) / 3⌋ := fun i =>
      exists_floor_sub_eq_floor_sub (div_le_div_of_nonneg_right (hxy i) h2.le)
        (by rw [div_add' _ _ _ h2.ne', div_le_div_iff_of_pos_right h2]; linarith [h i]) hεε
    choose a ha using hb
    refine ⟨a, _, Icc_subset_shiftedDyadicCube (funext fun i => ?_)⟩
    simpa only [shiftedDyadicIndex_apply, hε] using ha i
  · exact ⟨0, 0, fun z hz => absurd (hz.1.trans hz.2) hxy⟩

/-- **The one-third trick at a fixed scale.** A box whose sides are at most `r > 0` lies in a
shifted dyadic cube whose side `2ᵏ` satisfies `3r / 2 < 2ᵏ ≤ 3r`. -/
theorem exists_Icc_subset_shiftedDyadicCube_of_le {r : ℝ} (hr : 0 < r) (h : ∀ i, y i - x i ≤ r) :
    ∃ (k : ℤ) (a : ι → Fin 3) (m : ι → ℤ), 3 * r / 2 < 2 ^ k ∧ (2 : ℝ) ^ k ≤ 3 * r ∧
      Icc x y ⊆ shiftedDyadicCube a k m := by
  obtain ⟨k, hk, hk'⟩ := exists_mem_Ico_zpow (by positivity : 0 < 3 * r) one_lt_two
  rw [zpow_add_one₀ two_ne_zero] at hk'
  obtain ⟨a, m, hsub⟩ := exists_Icc_subset_shiftedDyadicCube (x := x) (y := y) k
    fun i => by linarith [h i]
  exact ⟨k, a, m, by linarith, hk, hsub⟩

/-- A closed sup-norm ball of radius `ρ > 0` lies in a shifted dyadic cube whose side `2ᵏ`
satisfies `3ρ < 2ᵏ ≤ 6ρ`. -/
theorem exists_closedBall_subset_shiftedDyadicCube [Fintype ι] (c : ι → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ (k : ℤ) (a : ι → Fin 3) (m : ι → ℤ), 3 * ρ < 2 ^ k ∧ (2 : ℝ) ^ k ≤ 6 * ρ ∧
      closedBall c ρ ⊆ shiftedDyadicCube a k m := by
  have hball : closedBall c ρ = Icc (c - fun _ => ρ) (c + fun _ => ρ) := by
    rw [closedBall_pi _ hρ.le, ← pi_univ_Icc]
    simp only [Real.closedBall_eq_Icc, Pi.sub_apply, Pi.add_apply]
  obtain ⟨k, a, m, hk, hk', hsub⟩ := exists_Icc_subset_shiftedDyadicCube_of_le
    (x := c - fun _ => ρ) (y := c + fun _ => ρ) (by positivity : 0 < 2 * ρ)
    fun i => by simp only [Pi.add_apply, Pi.sub_apply]; linarith
  exact ⟨k, a, m, by linarith, by linarith, hball ▸ hsub⟩

end TauCeti
