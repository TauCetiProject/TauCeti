/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.MetricSpace.PiNat
public import TauCeti.MeasureTheory.MeasurableSpace.List
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Constructions.PiNat
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat
import TauCeti.Probability.Kernel.IonescuTulcea.Maps
import TauCeti.Topology.MetricSpace.PiNat

/-!
# Finite measures on rays from flows on the Ulam–Harris tree

Words `u : List ℕ` of positive integers are the vertices of the infinitely branching Ulam–Harris
tree: the root is `[]` and the children of `u` are `u ++ [j + 1]`. A *ray* `r : ℕ → ℕ` lists slots
numbered from zero, and passes through the generation-`n` address `TauCeti.rayAddress r n`, whose
letters are `r i + 1` for `i < n`. The cylinder `TauCeti.rayCylinder u` is the set of rays through
`u`; it is empty when `u` contains the letter zero.

A *flow* (`TauCeti.IsRayFlow`) assigns masses in `[0, ∞]` to words, with a finite value at the root,
zero on words containing zero, and at every word the sum of the values at its children. This file
shows that flows are exactly the cylinder masses of finite measures on rays, and that the measure
`TauCeti.rayMeasure f` realizing a flow `f` depends measurably on `f`. This is the extension used
to turn a consistent family of masses of subtrees, such as the limits of additive martingales of a
branching process in every subtree, into a random measure on the rays of the genealogy.

The atoms, the support and the scaling of the extension are read off the masses: a single ray
carries the limit of the masses along it, so the extension charges no single ray when some positive
power of the masses is summable; almost every ray avoids the words of zero mass; and multiplying
the masses by a finite constant multiplies the extension by it.

## Main definitions

* `TauCeti.rayAddress r n`: the address of generation `n` along the ray `r`.
* `TauCeti.rayCylinder u`: the rays through the address `u`.
* `TauCeti.IsRayFlow f`: `f` is a flow of finite strength on the Ulam–Harris tree.
* `TauCeti.rayMeasure f`: the finite measure on rays with cylinder masses `f`, or zero when `f` is
  not a flow.

## Main statements

* `TauCeti.measurableSpace_pi_eq_generateFrom_rayCylinder` and `TauCeti.isPiSystem_rayCylinder`:
  the cylinders form a π-system generating the product σ-algebra on `ℕ → ℕ`.
* `TauCeti.measure_ext_of_rayCylinder`: a finite measure on rays is determined by its cylinder
  masses.
* `TauCeti.IsRayFlow.rayMeasure_rayCylinder`: `TauCeti.rayMeasure f` realizes a flow `f`.
* `TauCeti.isRayFlow_iff_existsUnique`: `f` is a flow exactly when a unique finite measure on rays
  has cylinder masses `f`.
* `TauCeti.measurable_rayMeasure`: the extension is measurable in the masses.
* `TauCeti.IsRayFlow.rayMeasure_singleton`: the mass of a single ray is the infimum of the masses
  of the flow along it.
* `TauCeti.IsRayFlow.nullSingletonClass_rayMeasure_iff`: the extension charges no single ray
  exactly when the masses vanish in the limit along every ray, and
  `TauCeti.nullSingletonClass_rayMeasure_of_tsum_rpow_ne_top`: this holds when some positive power
  of the masses is summable.
* `TauCeti.ae_rayMeasure_apply_rayAddress_pos`: almost every ray passes only through words of
  positive mass.
* `TauCeti.rayMeasure_smul`: scaling the masses by a finite constant scales the extension.

## Implementation notes

For a flow `f` with `0 < f []`, the normalized masses of the words of length `n + 1` form a
coherent family of probability laws on the prefixes through time `n`, which Kolmogorov's extension
theorem for sequences (`TauCeti.Measure.exists_map_frestrictLe_eq`) realizes as a probability
measure on `ℕ → ℕ`. Uniqueness and measurability come from the cylinders forming a generating
π-system.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  for the correspondence between flows on a tree and measures on its boundary.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti

variable {r s : ℕ → ℕ} {m n : ℕ} {u v : List ℕ}

/-! ### Addresses along a ray -/

/-- The address of generation `n` along the ray `r`. Slots are numbered from zero and letters
from one, so its letters are `r i + 1` for `i < n`. -/
def rayAddress (r : ℕ → ℕ) (n : ℕ) : List ℕ :=
  List.ofFn fun i : Fin n ↦ r i + 1

@[simp]
theorem length_rayAddress (r : ℕ → ℕ) (n : ℕ) : (rayAddress r n).length = n := by
  simp [rayAddress]

@[simp]
theorem getElem_rayAddress (r : ℕ → ℕ) (n i : ℕ) (hi : i < (rayAddress r n).length) :
    (rayAddress r n)[i] = r i + 1 := by
  simp [rayAddress]

@[simp]
theorem rayAddress_zero (r : ℕ → ℕ) : rayAddress r 0 = [] := by
  simp [rayAddress]

theorem rayAddress_succ (r : ℕ → ℕ) (n : ℕ) :
    rayAddress r (n + 1) = rayAddress r n ++ [r n + 1] := by
  simp only [rayAddress, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]

/-- The earlier addresses along a ray are the prefixes of the later ones. -/
theorem take_rayAddress (r : ℕ → ℕ) (h : m ≤ n) : (rayAddress r n).take m = rayAddress r m := by
  refine List.ext_getElem (by simp [h]) fun i h₁ h₂ ↦ ?_
  simp

theorem rayAddress_eq_rayAddress_iff : rayAddress r n = rayAddress s n ↔ ∀ i < n, r i = s i := by
  simp only [rayAddress, List.ofFn_inj, funext_iff, Nat.add_right_cancel_iff, Fin.forall_iff]

/-- The address of generation `n` along a ray depends measurably on the ray. -/
@[fun_prop]
theorem measurable_rayAddress (n : ℕ) : Measurable fun r : ℕ → ℕ ↦ rayAddress r n :=
  measurable_list_ofFn.comp (by fun_prop)

/-! ### Cylinders of rays -/

/-- The rays through the address `u`. This is empty exactly when `u` contains the letter zero. -/
def rayCylinder (u : List ℕ) : Set (ℕ → ℕ) :=
  {r | rayAddress r u.length = u}

theorem mem_rayCylinder : r ∈ rayCylinder u ↔ rayAddress r u.length = u :=
  Iff.rfl

/-- A ray lies in the cylinder of `u` when its slots are the letters of `u`, decreased by one. -/
theorem mem_rayCylinder_iff_getElem :
    r ∈ rayCylinder u ↔ ∀ i (hi : i < u.length), r i + 1 = u[i] := by
  rw [mem_rayCylinder, List.ext_getElem_iff]
  simp

@[simp]
theorem rayCylinder_nil : rayCylinder [] = univ := by
  ext r
  simp [mem_rayCylinder]

@[simp]
theorem mem_rayCylinder_rayAddress (r : ℕ → ℕ) (n : ℕ) : r ∈ rayCylinder (rayAddress r n) := by
  rw [mem_rayCylinder, length_rayAddress]

theorem rayCylinder_eq_empty_of_zero_mem (h : 0 ∈ u) : rayCylinder u = ∅ := by
  refine eq_empty_of_forall_notMem fun r hr ↦ ?_
  rw [mem_rayCylinder] at hr
  rw [← hr, rayAddress] at h
  simp at h

/-- A word without the letter zero is the address of a ray: the ray reading its letters,
decreased by one. -/
theorem rayCylinder_nonempty (h : 0 ∉ u) : (rayCylinder u).Nonempty := by
  refine ⟨fun i ↦ if hi : i < u.length then u[i] - 1 else 0, ?_⟩
  rw [mem_rayCylinder_iff_getElem]
  intro i hi
  have : u[i] ≠ 0 := fun h' ↦ h (h' ▸ List.getElem_mem hi)
  simp only [dite_eq_left hi]
  omega

/-- The cylinder of `u` is empty exactly when `u` contains the letter zero. -/
theorem rayCylinder_eq_empty_iff : rayCylinder u = ∅ ↔ 0 ∈ u :=
  ⟨fun h ↦ by_contra fun h0 ↦ (rayCylinder_nonempty h0).ne_empty h,
    rayCylinder_eq_empty_of_zero_mem⟩

/-- Mathlib's cylinder `PiNat.cylinder r n` of the sequences agreeing with `r` below `n` is the
cylinder of the address of generation `n` along `r`. -/
theorem rayCylinder_rayAddress (r : ℕ → ℕ) (n : ℕ) :
    rayCylinder (rayAddress r n) = PiNat.cylinder r n := by
  ext s
  rw [mem_rayCylinder, length_rayAddress, rayAddress_eq_rayAddress_iff, PiNat.mem_cylinder_iff]

@[simp]
theorem mem_rayCylinder_append_singleton {j : ℕ} :
    r ∈ rayCylinder (u ++ [j]) ↔ r ∈ rayCylinder u ∧ r u.length + 1 = j := by
  simp only [mem_rayCylinder, List.length_append, List.length_singleton, rayAddress_succ]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
    exact ⟨h₁, List.singleton_inj.mp h₂⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]

/-- The cylinder of `u` is the union of the cylinders of its children. -/
theorem rayCylinder_eq_iUnion (u : List ℕ) : rayCylinder u = ⋃ j, rayCylinder (u ++ [j + 1]) := by
  ext r
  simp only [mem_iUnion, mem_rayCylinder_append_singleton, Nat.add_right_cancel_iff]
  exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩

/-- The cylinders of distinct children are disjoint. -/
theorem pairwise_disjoint_rayCylinder_append (u : List ℕ) :
    Pairwise (Function.onFun Disjoint fun j ↦ rayCylinder (u ++ [j + 1])) := by
  refine fun i j hij ↦ disjoint_left.2 fun r hi hj ↦ hij ?_
  rw [mem_rayCylinder_append_singleton] at hi hj
  omega

theorem rayCylinder_subset_rayCylinder (h : u <+: v) : rayCylinder v ⊆ rayCylinder u := by
  intro r hr
  rw [mem_rayCylinder] at hr ⊢
  rw [← take_rayAddress r h.length_le, hr]
  exact (List.prefix_iff_eq_take.1 h).symm

/-- Of two addresses on the same ray, the shorter is a prefix of the longer. -/
theorem prefix_of_mem_rayCylinder (hu : r ∈ rayCylinder u) (hv : r ∈ rayCylinder v)
    (h : u.length ≤ v.length) : u <+: v := by
  rw [mem_rayCylinder] at hu hv
  rw [List.prefix_iff_eq_take, ← hv, take_rayAddress r h]
  exact hu.symm

theorem measurableSet_rayCylinder (u : List ℕ) : MeasurableSet (rayCylinder u) := by
  have : rayCylinder u = ⋂ (i : ℕ) (hi : i < u.length), (fun r : ℕ → ℕ ↦ r i + 1) ⁻¹' {u[i]} := by
    ext r
    simp [mem_rayCylinder_iff_getElem]
  rw [this]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    ((measurable_pi_apply i).add_const 1) (measurableSet_singleton _)

/-- The ray cylinders are closed under nonempty intersection: two cylinders that meet are nested,
so their intersection is the cylinder of the longer address. -/
theorem isPiSystem_rayCylinder : IsPiSystem (range rayCylinder) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ ⟨r, hu, hv⟩
  rcases le_total u.length v.length with h | h
  · exact ⟨v, (inter_eq_right.2 (rayCylinder_subset_rayCylinder
      (prefix_of_mem_rayCylinder hu hv h))).symm⟩
  · exact ⟨u, (inter_eq_left.2 (rayCylinder_subset_rayCylinder
      (prefix_of_mem_rayCylinder hv hu h))).symm⟩

/-- The cylinders of rays generate the product σ-algebra on `ℕ → ℕ`. -/
theorem measurableSpace_pi_eq_generateFrom_rayCylinder :
    (inferInstance : MeasurableSpace (ℕ → ℕ)) =
      MeasurableSpace.generateFrom (range rayCylinder) := by
  refine le_antisymm (MeasurableSpace.comap_id.symm.trans_le (Measurable.comap_le ?_))
    (MeasurableSpace.generateFrom_le ?_)
  · -- Every Baire-space cylinder is a ray cylinder.
    exact @PiNat.measurable_of_measurableSet_inter_preimage_cylinder _
      (MeasurableSpace.generateFrom (range rayCylinder)) univ id 0
      (fun w n ↦ by
        rw [univ_inter, preimage_id, ← rayCylinder_rayAddress]
        exact MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩)
      (fun _ h ↦ absurd (mem_univ _) h)
  · rintro _ ⟨u, rfl⟩
    exact measurableSet_rayCylinder u

/-- **A finite measure on rays is determined by its cylinder masses.** -/
theorem measure_ext_of_rayCylinder {μ ν : Measure (ℕ → ℕ)} [IsFiniteMeasure μ]
    (h : ∀ u, μ (rayCylinder u) = ν (rayCylinder u)) : μ = ν :=
  ext_of_generate_finite _ measurableSpace_pi_eq_generateFrom_rayCylinder isPiSystem_rayCylinder
    (fun _ ⟨u, hu⟩ ↦ hu ▸ h u) (by simpa using h [])

/-! ### Flows -/

/-- A flow of finite strength on the Ulam–Harris tree: masses in `[0, ∞]` on words, finite at the
root, zero on words containing the letter zero, and at every word the sum of the masses of its
children. -/
structure IsRayFlow (f : List ℕ → ℝ≥0∞) : Prop where
  /-- The total mass is finite. -/
  apply_nil_lt_top : f [] < ∞
  /-- A word with the letter zero is not a vertex and carries no mass. -/
  apply_eq_zero_of_zero_mem : ∀ u, 0 ∈ u → f u = 0
  /-- The mass of a word is the sum of the masses of its children. -/
  apply_eq_tsum : ∀ u, f u = ∑' j, f (u ++ [j + 1])

/-- **The cylinder masses of a finite measure on rays form a flow.** -/
theorem isRayFlow_measure_rayCylinder (μ : Measure (ℕ → ℕ)) [IsFiniteMeasure μ] :
    IsRayFlow fun u ↦ μ (rayCylinder u) where
  apply_nil_lt_top := by simp
  apply_eq_zero_of_zero_mem u h := by simp [rayCylinder_eq_empty_of_zero_mem h]
  apply_eq_tsum u := by
    conv_lhs => rw [rayCylinder_eq_iUnion u]
    exact measure_iUnion (pairwise_disjoint_rayCylinder_append u)
      fun _ ↦ measurableSet_rayCylinder _

namespace IsRayFlow

variable {f : List ℕ → ℝ≥0∞}

theorem apply_append_singleton_le (hf : IsRayFlow f) (u : List ℕ) (j : ℕ) :
    f (u ++ [j]) ≤ f u := by
  cases j with
  | zero => simp [hf.apply_eq_zero_of_zero_mem]
  | succ j => exact (hf.apply_eq_tsum u).symm ▸ le_tsum (fun j ↦ f (u ++ [j + 1])) j

/-- The mass of a flow decreases along the tree. -/
theorem apply_le_of_prefix (hf : IsRayFlow f) (h : u <+: v) : f v ≤ f u := by
  obtain ⟨t, rfl⟩ := h
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t j ih =>
    rw [← List.append_assoc]
    exact (hf.apply_append_singleton_le _ j).trans ih

theorem apply_lt_top (hf : IsRayFlow f) (u : List ℕ) : f u < ∞ :=
  (hf.apply_le_of_prefix u.nil_prefix).trans_lt hf.apply_nil_lt_top

end IsRayFlow

/-- The set of flows is measurable for the product σ-algebra on masses. -/
theorem measurableSet_setOf_isRayFlow : MeasurableSet {f : List ℕ → ℝ≥0∞ | IsRayFlow f} := by
  have : {f : List ℕ → ℝ≥0∞ | IsRayFlow f} = {f | f [] < ∞} ∩
      (⋂ u, ⋂ (_ : 0 ∈ u), {f | f u = 0}) ∩ ⋂ u, {f | f u = ∑' j, f (u ++ [j + 1])} := by
    ext f
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun hf ↦ ⟨⟨hf.apply_nil_lt_top, hf.apply_eq_zero_of_zero_mem⟩, hf.apply_eq_tsum⟩,
      fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩
  rw [this]
  refine (((measurable_pi_apply _) measurableSet_Iio).inter (MeasurableSet.iInter fun u ↦
    MeasurableSet.iInter fun _ ↦ (measurable_pi_apply u) (measurableSet_singleton 0))).inter
    (MeasurableSet.iInter fun u ↦ measurableSet_eq_fun (measurable_pi_apply u)
      (Measurable.tsum fun j ↦ measurable_pi_apply _))

/-! ### Extension from cylinders -/

/-- The address read off a prefix through time `n` of a ray. -/
private def prefixAddress (n : ℕ) (w : Finset.Iic n → ℕ) : List ℕ :=
  List.ofFn fun i : Fin (n + 1) ↦ w ⟨i, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.isLt)⟩ + 1

private theorem prefixAddress_frestrictLe (r : ℕ → ℕ) (n : ℕ) :
    prefixAddress n (Preorder.frestrictLe (π := fun _ ↦ ℕ) n r) = rayAddress r (n + 1) := by
  simp [prefixAddress, rayAddress, Preorder.frestrictLe_apply]

private theorem prefixAddress_injective (n : ℕ) : Function.Injective (prefixAddress n) := by
  intro w w' h
  simp only [prefixAddress, List.ofFn_inj, funext_iff, Nat.add_right_cancel_iff] at h
  exact funext fun i ↦ by
    simpa using h ⟨i, Nat.lt_succ_iff.2 (Finset.mem_Iic.1 i.property)⟩

private theorem prefixAddress_succ (n : ℕ) (w : Finset.Iic (n + 1) → ℕ) :
    prefixAddress (n + 1) w =
      prefixAddress n (Preorder.frestrictLe₂ (π := fun _ ↦ ℕ) n.le_succ w) ++
      [w ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩ + 1] := by
  rw [prefixAddress, prefixAddress, List.ofFn_succ', List.concat_eq_append]
  simp [Preorder.frestrictLe₂_apply]

/-- The unnormalized law of the prefix through time `n`: each prefix carries the mass of its
address. -/
private def prefixMass (f : List ℕ → ℝ≥0∞) (n : ℕ) : Measure (Finset.Iic n → ℕ) :=
  Measure.sum fun w ↦ f (prefixAddress n w) • Measure.dirac w

private theorem prefixMass_apply (f : List ℕ → ℝ≥0∞) (n : ℕ) (S : Set (Finset.Iic n → ℕ)) :
    prefixMass f n S = ∑' w, S.indicator (fun w ↦ f (prefixAddress n w)) w := by
  rw [prefixMass, Measure.sum_apply _ (Set.to_countable S).measurableSet]
  refine tsum_congr fun w ↦ ?_
  by_cases hw : w ∈ S <;> simp [hw]

variable {f : List ℕ → ℝ≥0∞}

/-- Summing the masses of the extensions of a prefix by one slot gives the mass of the prefix. -/
private theorem map_prefixMass_succ (hf : IsRayFlow f) (n : ℕ) :
    (prefixMass f (n + 1)).map (Preorder.frestrictLe₂ (π := fun _ ↦ ℕ) n.le_succ) =
      prefixMass f n := by
  ext S hS
  rw [Measure.map_apply (Preorder.measurable_frestrictLe₂ (X := fun _ ↦ ℕ) _) hS, prefixMass_apply,
    prefixMass_apply, MeasurableEquiv.tsum_IicProdSucc (X := fun _ ↦ ℕ)]
  refine tsum_congr fun v ↦ ?_
  by_cases hv : v ∈ S
  · rw [indicator_of_mem hv, hf.apply_eq_tsum (prefixAddress n v)]
    refine tsum_congr fun j ↦ ?_
    rw [indicator_of_mem (by rwa [mem_preimage, MeasurableEquiv.frestrictLe₂_IicProdSucc]),
      prefixAddress_succ, MeasurableEquiv.frestrictLe₂_IicProdSucc,
      MeasurableEquiv.IicProdSucc_apply_last]
  · rw [indicator_of_notMem hv]
    exact tsum_eq_zero_iff.2 fun j ↦
      indicator_of_notMem (by rwa [mem_preimage, MeasurableEquiv.frestrictLe₂_IicProdSucc]) _

/-- The total mass of the prefixes through time `n` is the mass of the root. -/
private theorem prefixMass_univ (hf : IsRayFlow f) (n : ℕ) : prefixMass f n univ = f [] := by
  induction n with
  | zero =>
    rw [prefixMass_apply,
      ← (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ ℕ).symm.toEquiv.tsum_eq,
      hf.apply_eq_tsum []]
    simp [prefixAddress]
  | succ n ih => rw [← ih, ← map_prefixMass_succ hf n, Measure.map_apply_of_aemeasurable
      (Preorder.measurable_frestrictLe₂ (X := fun _ ↦ ℕ) _).aemeasurable MeasurableSet.univ,
      preimage_univ]

/-- The prefixes through time `n` with a given address of length `n + 1` carry its mass. -/
private theorem prefixMass_setOf_eq (hf : IsRayFlow f) (hu : u.length = n + 1) :
    prefixMass f n {w | prefixAddress n w = u} = f u := by
  by_cases h0 : 0 ∈ u
  · rw [hf.apply_eq_zero_of_zero_mem u h0, measure_eq_zero_iff_ae_notMem]
    refine Filter.Eventually.of_forall fun w (hw : prefixAddress n w = u) ↦ ?_
    rw [← hw, prefixAddress] at h0
    simp at h0
  · -- The unique prefix with address `u` is the prefix of any ray through `u`.
    obtain ⟨r, hr⟩ := rayCylinder_nonempty h0
    let w₀ := Preorder.frestrictLe (π := fun _ ↦ ℕ) n r
    have hw₀ : prefixAddress n w₀ = u := by
      rw [prefixAddress_frestrictLe, ← hu]
      exact hr
    have : {w | prefixAddress n w = u} = {w₀} := by
      ext w
      rw [mem_ofPred_eq, mem_singleton_iff, ← hw₀]
      exact (prefixAddress_injective n).eq_iff
    rw [this, prefixMass_apply, tsum_eq_single w₀ fun w hw ↦ indicator_of_notMem hw _,
      indicator_of_mem rfl, hw₀]

/-- **Existence of the extension.** Every flow is the family of cylinder masses of a finite measure
on rays. -/
theorem IsRayFlow.exists_measure (hf : IsRayFlow f) :
    ∃ μ : Measure (ℕ → ℕ), IsFiniteMeasure μ ∧ ∀ u, μ (rayCylinder u) = f u := by
  rcases eq_or_ne (f []) 0 with h0 | h0
  · refine ⟨0, inferInstance, fun u ↦ ?_⟩
    rw [FunLike.coe_zero, Pi.zero_apply, eq_comm, ← nonpos_iff_eq_zero, ← h0]
    exact hf.apply_le_of_prefix u.nil_prefix
  have htop := hf.apply_nil_lt_top.ne
  -- Normalize the prefix masses to a coherent family of probability laws and extend it.
  let P : ∀ n, Measure (Finset.Iic n → ℕ) := fun n ↦ (f [])⁻¹ • prefixMass f n
  have hP : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ ⟨by
    simp [P, prefixMass_univ hf, ENNReal.inv_mul_cancel h0 htop]⟩
  obtain ⟨ν, hν, hνP⟩ := Measure.exists_map_frestrictLe_eq (X := fun _ ↦ ℕ) P fun n ↦ by
    rw [Measure.map_smul, map_prefixMass_succ hf]
    exact (Preorder.measurable_frestrictLe₂ (X := fun _ ↦ ℕ) _).aemeasurable
  refine ⟨f [] • ν, ⟨by simpa using hf.apply_nil_lt_top⟩, fun u ↦ ?_⟩
  rw [smul_apply, smul_eq_mul]
  rcases u.eq_nil_or_concat' with rfl | ⟨u', j, rfl⟩
  · simp
  -- The cylinder of an address of length `n + 1` is read off the prefix through time `n`.
  have hcyl : rayCylinder (u' ++ [j]) =
      Preorder.frestrictLe u'.length ⁻¹' {w | prefixAddress u'.length w = u' ++ [j]} := by
    ext r
    simp [mem_rayCylinder, prefixAddress_frestrictLe]
  rw [hcyl, ← Measure.map_apply (Preorder.measurable_frestrictLe (X := fun _ ↦ ℕ) _)
    (Set.to_countable _).measurableSet, hνP, smul_apply, smul_eq_mul,
    prefixMass_setOf_eq hf (by simp), ← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]

/-- The finite measure on rays whose cylinder masses are `f`, when `f` is a flow, and zero
otherwise. -/
def rayMeasure (f : List ℕ → ℝ≥0∞) : Measure (ℕ → ℕ) :=
  open scoped Classical in if hf : IsRayFlow f then hf.exists_measure.choose else 0

instance isFiniteMeasure_rayMeasure (f : List ℕ → ℝ≥0∞) : IsFiniteMeasure (rayMeasure f) := by
  rw [rayMeasure]
  split_ifs with hf
  · exact hf.exists_measure.choose_spec.left
  · infer_instance

/-- **The extension realizes the flow.** -/
@[simp]
theorem IsRayFlow.rayMeasure_rayCylinder (hf : IsRayFlow f) (u : List ℕ) :
    rayMeasure f (rayCylinder u) = f u := by
  rw [rayMeasure, dite_eq_left hf]
  exact hf.exists_measure.choose_spec.right u

/-- The total mass of the extension of a flow is its mass at the root. -/
@[simp]
theorem IsRayFlow.rayMeasure_univ (hf : IsRayFlow f) : rayMeasure f univ = f [] :=
  rayCylinder_nil ▸ hf.rayMeasure_rayCylinder []

@[simp]
theorem rayMeasure_of_not_isRayFlow (hf : ¬IsRayFlow f) : rayMeasure f = 0 :=
  by rw [rayMeasure, dite_eq_right hf]

/-- **Uniqueness of the extension.** Any measure on rays with the cylinder masses of a flow is its
extension. -/
theorem IsRayFlow.eq_rayMeasure (hf : IsRayFlow f) {μ : Measure (ℕ → ℕ)}
    (hμ : ∀ u, μ (rayCylinder u) = f u) : μ = rayMeasure f :=
  (measure_ext_of_rayCylinder fun u ↦ by rw [hf.rayMeasure_rayCylinder, hμ]).symm

/-- A finite measure on rays is the extension of its own cylinder masses. -/
@[simp]
theorem rayMeasure_measure_rayCylinder (μ : Measure (ℕ → ℕ)) [IsFiniteMeasure μ] :
    rayMeasure (fun u ↦ μ (rayCylinder u)) = μ :=
  ((isRayFlow_measure_rayCylinder μ).eq_rayMeasure fun _ ↦ rfl).symm

/-- **Flows are exactly cylinder masses.** A family `f` of masses on words is a flow if and only if
there is a unique finite measure on rays giving every cylinder `rayCylinder u` mass `f u`. -/
theorem isRayFlow_iff_existsUnique :
    IsRayFlow f ↔ ∃! μ : Measure (ℕ → ℕ), IsFiniteMeasure μ ∧ ∀ u, μ (rayCylinder u) = f u := by
  refine ⟨fun hf ↦ ⟨rayMeasure f, ⟨inferInstance, hf.rayMeasure_rayCylinder⟩,
    fun μ hμ ↦ hf.eq_rayMeasure hμ.right⟩, fun ⟨μ, ⟨_, hμ⟩, _⟩ ↦ ?_⟩
  rw [show f = fun u ↦ μ (rayCylinder u) from funext fun u ↦ (hμ u).symm]
  exact isRayFlow_measure_rayCylinder μ

/-- **The extension is measurable in the masses**, for the product σ-algebra on families of masses
and the Giry σ-algebra on measures. -/
theorem measurable_rayMeasure : Measurable rayMeasure := by
  -- On cylinders, the extension is the mass on flows and zero elsewhere.
  have h (u : List ℕ) : (fun f ↦ rayMeasure f (rayCylinder u)) =
      {f | IsRayFlow f}.indicator fun f ↦ f u := by
    ext f
    by_cases hf : IsRayFlow f
    · simp [hf, hf.rayMeasure_rayCylinder]
    · simp [hf]
  refine .measure_of_isPiSystem measurableSpace_pi_eq_generateFrom_rayCylinder
    isPiSystem_rayCylinder (fun _ ⟨u, hu⟩ ↦ ?_) ?_
  · rw [← hu, h]
    exact (measurable_pi_apply u).indicator measurableSet_setOf_isRayFlow
  · rw [← rayCylinder_nil, h]
    exact (measurable_pi_apply _).indicator measurableSet_setOf_isRayFlow

/-! ### Atoms, support and scaling -/

/-- The address map along a ray is injective: addresses of distinct generations have distinct
lengths. -/
theorem rayAddress_injective (r : ℕ → ℕ) : Function.Injective (rayAddress r) :=
  fun m n h ↦ by simpa using congrArg List.length h

/-- The cylinders along a ray decrease. -/
theorem antitone_rayCylinder_rayAddress (r : ℕ → ℕ) :
    Antitone fun n ↦ rayCylinder (rayAddress r n) := fun _ _ h ↦ by
  simpa only [rayCylinder_rayAddress] using PiNat.cylinder_anti r h

/-- The cylinders along a ray shrink to the ray itself. -/
theorem iInter_rayCylinder_rayAddress (r : ℕ → ℕ) : ⋂ n, rayCylinder (rayAddress r n) = {r} := by
  simpa only [rayCylinder_rayAddress] using PiNat.iInter_cylinder r

/-- **The mass of a single ray is the infimum of the masses of the cylinders along it**, as soon as
one of them has finite mass. -/
theorem measure_singleton_eq_iInf_measure_rayCylinder {μ : Measure (ℕ → ℕ)} (r : ℕ → ℕ)
    (h : ∃ n, μ (rayCylinder (rayAddress r n)) ≠ ∞) :
    μ {r} = ⨅ n, μ (rayCylinder (rayAddress r n)) := by
  rw [← iInter_rayCylinder_rayAddress r]
  exact (antitone_rayCylinder_rayAddress r).measure_iInter
    (fun _ ↦ (measurableSet_rayCylinder _).nullMeasurableSet) h

/-- The masses of the cylinders along a ray converge to the mass of the ray, as soon as one of them
is finite. -/
theorem tendsto_measure_rayCylinder_rayAddress {μ : Measure (ℕ → ℕ)} (r : ℕ → ℕ)
    (h : ∃ n, μ (rayCylinder (rayAddress r n)) ≠ ∞) :
    Tendsto (fun n ↦ μ (rayCylinder (rayAddress r n))) atTop (𝓝 (μ {r})) := by
  rw [← iInter_rayCylinder_rayAddress r]
  exact tendsto_measure_iInter_atTop (fun _ ↦ (measurableSet_rayCylinder _).nullMeasurableSet)
    (antitone_rayCylinder_rayAddress r) h

/-- **Almost every ray passes only through cylinders of positive mass.** -/
theorem ae_measure_rayCylinder_rayAddress_pos (μ : Measure (ℕ → ℕ)) :
    ∀ᵐ r ∂μ, ∀ n, 0 < μ (rayCylinder (rayAddress r n)) := by
  filter_upwards [Measure.support_mem_ae] with r hr n
  refine (Measure.mem_support_iff_forall r).1 hr _ ?_
  rw [rayCylinder_rayAddress]
  exact (PiNat.isOpen_cylinder (E := fun _ ↦ ℕ) r n).mem_nhds (PiNat.self_mem_cylinder r n)

namespace IsRayFlow

variable {f : List ℕ → ℝ≥0∞}

/-- **The atom of the extension of a flow at a ray** is the infimum of the masses along the ray. -/
theorem rayMeasure_singleton (hf : IsRayFlow f) (r : ℕ → ℕ) :
    rayMeasure f {r} = ⨅ n, f (rayAddress r n) := by
  simp only [measure_singleton_eq_iInf_measure_rayCylinder r ⟨0, measure_ne_top _ _⟩,
    hf.rayMeasure_rayCylinder]

/-- The masses of a flow along a ray converge to the atom of its extension at the ray. -/
theorem tendsto_apply_rayAddress (hf : IsRayFlow f) (r : ℕ → ℕ) :
    Tendsto (fun n ↦ f (rayAddress r n)) atTop (𝓝 (rayMeasure f {r})) := by
  simpa only [hf.rayMeasure_rayCylinder] using
    tendsto_measure_rayCylinder_rayAddress (μ := rayMeasure f) r ⟨0, measure_ne_top _ _⟩

/-- **The extension of a flow charges no single ray** exactly when the masses of the flow vanish
in the limit along every ray. -/
theorem nullSingletonClass_rayMeasure_iff (hf : IsRayFlow f) :
    NullSingletonClass (rayMeasure f) ↔
      ∀ r, Tendsto (fun n ↦ f (rayAddress r n)) atTop (𝓝 0) :=
  ⟨fun _ r ↦ measure_singleton (μ := rayMeasure f) r ▸ hf.tendsto_apply_rayAddress r,
    fun h ↦ ⟨fun r ↦ tendsto_nhds_unique (hf.tendsto_apply_rayAddress r) (h r)⟩⟩

end IsRayFlow

variable {f : List ℕ → ℝ≥0∞}

/-- If the masses tend to zero along the cofinite filter on words, then the extension charges no
single ray. Masses that are not a flow give the zero measure, which charges nothing. -/
theorem nullSingletonClass_rayMeasure_of_tendsto_cofinite (h : Tendsto f cofinite (𝓝 0)) :
    NullSingletonClass (rayMeasure f) := by
  by_cases hf : IsRayFlow f
  · refine hf.nullSingletonClass_rayMeasure_iff.2 fun r ↦ ?_
    rw [← Nat.cofinite_eq_atTop]
    exact h.comp (rayAddress_injective r).tendsto_cofinite
  · rw [rayMeasure_of_not_isRayFlow hf]
    exact ⟨fun _ ↦ by simp⟩

/-- **A summable power of the masses forces the extension to charge no single ray**: if
`∑' u, f u ^ p` is finite for some `p > 0`, then no single ray has positive mass under
`rayMeasure f`. -/
theorem nullSingletonClass_rayMeasure_of_tsum_rpow_ne_top {p : ℝ} (hp : 0 < p)
    (h : ∑' u, f u ^ p ≠ ∞) : NullSingletonClass (rayMeasure f) := by
  refine nullSingletonClass_rayMeasure_of_tendsto_cofinite ?_
  have := ((ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0).comp
    (ENNReal.tendsto_cofinite_zero_of_tsum_ne_top h)
  simpa [Function.comp_def, ← ENNReal.rpow_mul, hp.ne', ENNReal.zero_rpow_of_pos (inv_pos.2 hp)]
    using this

/-- **Almost every ray of the extension of a family of masses passes only through words of positive
mass.** Masses that are not a flow give the zero measure, for which this is vacuous. -/
theorem ae_rayMeasure_apply_rayAddress_pos (f : List ℕ → ℝ≥0∞) :
    ∀ᵐ r ∂rayMeasure f, ∀ n, 0 < f (rayAddress r n) := by
  by_cases hf : IsRayFlow f
  · simpa only [hf.rayMeasure_rayCylinder] using ae_measure_rayCylinder_rayAddress_pos
      (rayMeasure f)
  · simp [rayMeasure_of_not_isRayFlow hf]

/-- The zero family of masses is a flow. -/
theorem isRayFlow_zero : IsRayFlow (0 : List ℕ → ℝ≥0∞) :=
  ⟨by simp, by simp, by simp⟩

/-- The extension of the zero flow is the zero measure. -/
@[simp]
theorem rayMeasure_zero : rayMeasure 0 = 0 :=
  (isRayFlow_zero.eq_rayMeasure (μ := 0) fun _ ↦ by simp).symm

/-- A finite multiple of a flow is a flow. -/
theorem IsRayFlow.smul (hf : IsRayFlow f) {c : ℝ≥0∞} (hc : c ≠ ∞) : IsRayFlow (c • f) where
  apply_nil_lt_top := ENNReal.mul_lt_top hc.lt_top hf.apply_nil_lt_top
  apply_eq_zero_of_zero_mem u h := by simp [hf.apply_eq_zero_of_zero_mem u h]
  apply_eq_tsum u := by simp only [Pi.smul_apply, smul_eq_mul, hf.apply_eq_tsum u,
    ENNReal.tsum_mul_left]

/-- **Scaling the masses by a finite constant scales the extension.** -/
@[simp]
theorem rayMeasure_smul {c : ℝ≥0∞} (hc : c ≠ ∞) : rayMeasure (c • f) = c • rayMeasure f := by
  by_cases hf : IsRayFlow f
  · refine ((hf.smul hc).eq_rayMeasure fun u ↦ ?_).symm
    simp [hf.rayMeasure_rayCylinder]
  rcases eq_or_ne c 0 with rfl | hc₀
  · simp
  · -- Dividing by `c` recovers `f`, so `c • f` is not a flow either.
    have hcf : ¬IsRayFlow (c • f) := fun h ↦ hf <| by
      simpa [smul_smul, ENNReal.inv_mul_cancel hc₀ hc] using h.smul (ENNReal.inv_ne_top.2 hc₀)
    simp [rayMeasure_of_not_isRayFlow hf, rayMeasure_of_not_isRayFlow hcf]

end TauCeti
