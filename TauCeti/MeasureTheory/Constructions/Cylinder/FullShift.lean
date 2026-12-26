/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Update
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Probability.ProductMeasure
import TauCeti.Data.Finset.Update

/-!
# Cylinder sets of the full shift as measurable sets

Mathlib's cylinder set `SymbolicDynamics.FullShift.cylinder U x = {y : y = x on U}`, for a finite
set `U` of indices, is the cylinder event `MeasureTheory.cylinder U {x|_U}` of a single pattern.
This file records that cylinder sets are measurable when the alphabet has measurable singletons,
that the intersection of two cylinder sets is a cylinder set on the union of their supports, and
that the cylinder sets, and those of a fixed configuration, form π-systems. Under a product of
probability measures `μ i` on the coordinates, the cylinder set of `x` on `U` has measure
`∏ i ∈ U, μ i {x i}`; for a constant family `μ i = p` this is the Bernoulli measure of a cylinder.
Over the alphabet `Bool`, the cylinder sets `{x : x = 1 on F}` of the constant `1` alone generate
the product σ-algebra, so a finite measure on `I → Bool` is determined by its values on them, and a
finite measure on a set of such configurations by its values on their traces. On two-sided paths
`ℤ → A` over a countable alphabet with measurable singletons, a finite measure is determined by
the masses of the events fixing finitely many consecutive coordinates, the form in which the laws
of stationary Markov chains are specified.

## Main results

* `SymbolicDynamics.FullShift.cylinder_eq_cylinder_singleton`
* `SymbolicDynamics.FullShift.measurableSet_cylinder`
* `SymbolicDynamics.FullShift.cylinder_inter_cylinder`
* `SymbolicDynamics.FullShift.isPiSystem_cylinder`
* `SymbolicDynamics.FullShift.isPiSystem_cylinder_fixed`
* `SymbolicDynamics.FullShift.cylinder_sdiff_eq_iUnion_updateFinset`
* `SymbolicDynamics.FullShift.pairwise_disjoint_cylinder_updateFinset`
* `SymbolicDynamics.FullShift.infinitePi_cylinder`
* `SymbolicDynamics.FullShift.measure_ext_of_cylinder`: over a countable alphabet with measurable
  singletons, a finite measure is determined by its values on the cylinder sets.
* `TauCeti.measure_ext_of_forall_setOf_add_eq`: on integer-indexed paths over a countable
  alphabet with measurable singletons, a finite measure is determined by the masses of
  consecutive-coordinate windows.
* `TauCeti.measurableSpace_pi_eq_generateFrom_cylinder_true`: the cylinder sets of the constant
  `1` generate the product σ-algebra on `I → Bool`.
* `TauCeti.measure_ext_of_cylinder_true`: a finite measure on `I → Bool` is determined by its
  values on the cylinder sets of the constant `1`.
* `TauCeti.measure_ext_of_preimage_cylinder_true`: a finite measure on a set of `Bool`-valued
  configurations is determined by its values on the traces of these cylinder sets.
-/

public section

open MeasureTheory Set

namespace SymbolicDynamics.FullShift

variable {G A : Type*}

/-- A cylinder set is the cylinder event, in the sense of `MeasureTheory.cylinder`, of the single
pattern `x|_U`. -/
theorem cylinder_eq_cylinder_singleton (U : Finset G) (x : G → A) :
    FullShift.cylinder U x = MeasureTheory.cylinder (α := fun _ : G => A) U {U.restrict x} := by
  ext y
  simp [FullShift.mem_cylinder, funext_iff]

/-- Cylinder sets are measurable. -/
theorem measurableSet_cylinder [MeasurableSpace A] [MeasurableSingletonClass A] (U : Finset G)
    (x : G → A) : MeasurableSet (FullShift.cylinder U x) := by
  rw [cylinder_eq_cylinder_singleton]
  exact MeasurableSet.cylinder _ (measurableSet_singleton _)

/-- The intersection of two cylinder sets is the cylinder set, on the union of their supports, of
any configuration that lies in both. -/
theorem cylinder_inter_cylinder [DecidableEq G] {U V : Finset G} {x y z : G → A}
    (hzx : ∀ i ∈ U, z i = x i) (hzy : ∀ i ∈ V, z i = y i) :
    FullShift.cylinder U x ∩ FullShift.cylinder V y = FullShift.cylinder (U ∪ V) z := by
  ext w
  simp only [mem_inter_iff, FullShift.mem_cylinder, Finset.mem_union]
  constructor
  · rintro ⟨hwx, hwy⟩ j (hj | hj)
    · rw [hwx j hj, hzx j hj]
    · rw [hwy j hj, hzy j hj]
  · intro hw
    exact ⟨fun j hj => (hw j (Or.inl hj)).trans (hzx j hj),
      fun j hj => (hw j (Or.inr hj)).trans (hzy j hj)⟩

/-- The cylinder set of a configuration on a union is the intersection of its cylinder sets. -/
theorem cylinder_union [DecidableEq G] (U V : Finset G) (x : G → A) :
    FullShift.cylinder (U ∪ V) x = FullShift.cylinder U x ∩ FullShift.cylinder V x :=
  (cylinder_inter_cylinder (fun _ _ => rfl) fun _ _ => rfl).symm

/-- The cylinder sets form a π-system. -/
theorem isPiSystem_cylinder :
    IsPiSystem {C : Set (G → A) | ∃ (U : Finset G) (x : G → A), C = FullShift.cylinder U x} := by
  classical
  rintro _ ⟨U, x, rfl⟩ _ ⟨V, y, rfl⟩ ⟨z, hzx, hzy⟩
  exact ⟨U ∪ V, z, cylinder_inter_cylinder hzx hzy⟩

/-- The cylinder sets of a fixed configuration form a π-system. -/
theorem isPiSystem_cylinder_fixed (x : G → A) :
    IsPiSystem {C : Set (G → A) | ∃ U : Finset G, C = FullShift.cylinder U x} := by
  classical
  rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩ -
  exact ⟨U ∪ V, (cylinder_union U V x).symm⟩

/-- A cylinder on `V \ Λ` is the union of the cylinders on `V` obtained by prescribing the
coordinates in `Λ`; see `SymbolicDynamics.FullShift.pairwise_disjoint_cylinder_updateFinset` for
pairwise disjointness when `Λ ⊆ V`. -/
theorem cylinder_sdiff_eq_iUnion_updateFinset [DecidableEq G] (Λ V : Finset G) (y : G → A) :
    FullShift.cylinder (V \ Λ) y =
      ⋃ ζ : Λ → A, FullShift.cylinder V (Function.updateFinset y Λ ζ) := by
  ext ω
  simp only [FullShift.mem_cylinder, mem_iUnion]
  refine ⟨fun h ↦ ⟨Λ.restrict ω, fun j hj ↦ ?_⟩, ?_⟩
  · by_cases hjΛ : j ∈ Λ
    · simp [hjΛ]
    · rw [Function.updateFinset_apply_of_notMem hjΛ]
      exact h j (Finset.mem_sdiff.2 ⟨hj, hjΛ⟩)
  · rintro ⟨ζ, hζ⟩ j hj
    have hj' := Finset.mem_sdiff.1 hj
    have hm := hζ j hj'.1
    rwa [Function.updateFinset_apply_of_notMem hj'.2] at hm

/-- For `Λ ⊆ V`, the cylinders on `V` obtained by placing distinct configurations on `Λ` are
pairwise disjoint. -/
theorem pairwise_disjoint_cylinder_updateFinset [DecidableEq G] {Λ V : Finset G} (hΛV : Λ ⊆ V)
    (y : G → A) :
    Pairwise (Function.onFun Disjoint fun ζ : Λ → A ↦
      FullShift.cylinder V (Function.updateFinset y Λ ζ)) := by
  intro ζ₁ ζ₂ hne
  refine Set.disjoint_left.2 fun ω h₁ h₂ ↦ hne (funext fun j ↦ ?_)
  have e1 := h₁ j.val (hΛV j.property)
  have e2 := h₂ j.val (hΛV j.property)
  simp only [Function.updateFinset_apply_of_mem j.property] at e1 e2
  exact e1.symm.trans e2

/-- **Measure of a cylinder set.** Under the product `Measure.infinitePi μ` of probability measures,
the cylinder set of configurations agreeing with `x` on a finite set `U` of coordinates has measure
`∏ i ∈ U, μ i {x i}`. For `μ = fun _ ↦ p` this is the Bernoulli measure of a cylinder. -/
theorem infinitePi_cylinder [MeasurableSpace A] [MeasurableSingletonClass A] (μ : G → Measure A)
    [∀ i, IsProbabilityMeasure (μ i)] (U : Finset G) (x : G → A) :
    Measure.infinitePi μ (FullShift.cylinder U x) = ∏ i ∈ U, μ i {x i} := by
  rw [cylinder_eq_set_pi]
  exact Measure.infinitePi_pi _ fun i _ ↦ measurableSet_singleton (x i)

/-- **A finite measure is determined by its cylinder sets.** Over a countable alphabet with
measurable singletons, two measures, the first finite, that agree on every cylinder set are equal:
the law of the restriction to a finite set `U` of coordinates is determined by its values on
singletons, whose preimages are cylinder sets on `U`, and a finite measure on `G → A` is the
projective limit of these laws. -/
theorem measure_ext_of_cylinder [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {μ ν : Measure (G → A)} [IsFiniteMeasure μ]
    (h : ∀ (U : Finset G) (x : G → A), μ (FullShift.cylinder U x) = ν (FullShift.cylinder U x)) :
    μ = ν := by
  refine IsProjectiveLimit.unique (μ := μ) (ν := ν) (P := fun U : Finset G => μ.map U.restrict)
    (fun U => rfl) fun U => Measure.ext_of_singleton fun y => ?_
  rw [Measure.map_apply (Finset.measurable_restrict U) (measurableSet_singleton y),
    Measure.map_apply (Finset.measurable_restrict U) (measurableSet_singleton y)]
  -- The preimage of `y` is empty or the cylinder set on `U` of any of its points.
  rcases (U.restrict ⁻¹' {y} : Set (G → A)).eq_empty_or_nonempty with hy | ⟨x, hx⟩
  · rw [hy, measure_empty, measure_empty]
  · obtain rfl := mem_singleton_iff.1 (mem_preimage.1 hx)
    -- `MeasureTheory.cylinder U S` is by definition the preimage of `S` under `U.restrict`.
    have hxy : (U.restrict ⁻¹' {U.restrict x} : Set (G → A)) = FullShift.cylinder U x :=
      (cylinder_eq_cylinder_singleton U x).symm
    rw [hxy, h]

end SymbolicDynamics.FullShift

namespace TauCeti

open SymbolicDynamics

variable {I : Type*} {X : Set (I → Bool)}

/-- The cylinder sets of the constant `1` generate the product σ-algebra on `Bool`-valued
configurations. -/
theorem measurableSpace_pi_eq_generateFrom_cylinder_true :
    (inferInstance : MeasurableSpace (I → Bool)) = MeasurableSpace.generateFrom
      (range fun F : Finset I => FullShift.cylinder F fun _ => true) := by
  set C := range fun F : Finset I => FullShift.cylinder F fun _ => true
  refine le_antisymm (MeasurableSpace.comap_id.symm.trans_le (Measurable.comap_le ?_))
    (MeasurableSpace.generateFrom_le ?_)
  · -- The identity is measurable from the σ-algebra generated by `C` to the product σ-algebra:
    -- the set where a coordinate is `0` is the complement of the set where it is `1`.
    let : MeasurableSpace (I → Bool) := MeasurableSpace.generateFrom C
    refine measurable_pi_iff.mpr fun i => measurable_to_countable' fun b => ?_
    have h1 := MeasurableSpace.measurableSet_generateFrom (s := C) ⟨{i}, rfl⟩
    cases b
    · convert h1.compl using 1
      ext x
      simp [FullShift.mem_cylinder]
    · convert h1 using 1
      ext x
      simp [FullShift.mem_cylinder]
  · rintro _ ⟨F, rfl⟩
    exact FullShift.measurableSet_cylinder _ _

/-- **The cylinder sets of the constant `1` determine a finite measure.** Two measures on
`Bool`-valued configurations, the first finite, that give equal mass to the set of configurations
equal to `1` on `F`, for every finite set `F` of indices, are equal. -/
theorem measure_ext_of_cylinder_true {μ ν : Measure (I → Bool)} [IsFiniteMeasure μ]
    (h : ∀ F : Finset I,
      μ (FullShift.cylinder F fun _ => true) = ν (FullShift.cylinder F fun _ => true)) :
    μ = ν := by
  refine ext_of_generate_finite _ measurableSpace_pi_eq_generateFrom_cylinder_true ?_
    (fun _ ⟨F, hF⟩ => hF ▸ h F) (by simpa [FullShift.cylinder] using h ∅)
  convert FullShift.isPiSystem_cylinder_fixed fun _ : I => true using 1
  ext
  simp [eq_comm]

/-- **The traces of the cylinder sets of the constant `1` determine a finite measure.** Two
measures on a set of `Bool`-valued configurations, the first finite, that give equal mass to the
set of configurations equal to `1` on `F`, for every finite set `F` of indices, are equal. -/
theorem measure_ext_of_preimage_cylinder_true {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : ∀ F : Finset I, μ ((↑) ⁻¹' FullShift.cylinder F fun _ => true) =
      ν ((↑) ⁻¹' FullShift.cylinder F fun _ => true)) :
    μ = ν := by
  -- The pushforwards to the whole space of configurations agree on the cylinder sets.
  have hmap : μ.map ((↑) : X → I → Bool) = ν.map (↑) := measure_ext_of_cylinder_true fun F => by
    simpa only [Measure.map_apply measurable_subtypeVal (FullShift.measurableSet_cylinder _ _)]
      using h F
  -- Every measurable set of `X` is the trace of a measurable set of configurations.
  ext s hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  rw [← Measure.map_apply measurable_subtypeVal ht, hmap,
    Measure.map_apply measurable_subtypeVal ht]

/-- **A finite measure on two-sided paths is determined by its window cylinders.** Over a
countable alphabet with measurable singletons, two measures on `ℤ → A`, the first finite, that
give the same mass to every event `ω (i + k) = x k` for `k = 0, …, n` are equal. -/
theorem measure_ext_of_forall_setOf_add_eq {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] {μ ν : Measure (ℤ → A)} [IsFiniteMeasure μ]
    (h : ∀ (i : ℤ) (n : ℕ) (x : Fin (n + 1) → A),
      μ {ω | ∀ k : Fin (n + 1), ω (i + k) = x k} = ν {ω | ∀ k : Fin (n + 1), ω (i + k) = x k}) :
    μ = ν := by
  have hm (i : ℤ) (n : ℕ) : Measurable fun (ω : ℤ → A) (k : Fin (n + 1)) ↦ ω (i + k) := by
    fun_prop
  -- The laws of every window of consecutive coordinates agree, since they agree on singletons.
  have hw (i : ℤ) (n : ℕ) : μ.map (fun ω (k : Fin (n + 1)) ↦ ω (i + k)) =
      ν.map (fun ω (k : Fin (n + 1)) ↦ ω (i + k)) := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    have hx : (fun (ω : ℤ → A) (k : Fin (n + 1)) ↦ ω (i + k)) ⁻¹' {x} =
        {ω | ∀ k : Fin (n + 1), ω (i + k) = x k} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq]
    rw [Measure.map_apply (hm i n) (measurableSet_singleton x),
      Measure.map_apply (hm i n) (measurableSet_singleton x), hx, h]
  -- A cylinder set on a finite set `U` of coordinates is an event of a window containing `U`.
  refine FullShift.measure_ext_of_cylinder fun U x ↦ ?_
  have hU : ∀ u ∈ U, u.natAbs ≤ U.sup Int.natAbs := fun u hu ↦ Finset.le_sup hu
  set N := U.sup Int.natAbs
  have hc : SymbolicDynamics.FullShift.cylinder U x =
      (fun (ω : ℤ → A) (k : Fin (2 * N + 1)) ↦ ω (-N + k)) ⁻¹'
        {y | ∀ k : Fin (2 * N + 1), -(N : ℤ) + k ∈ U → y k = x (-N + k)} := by
    ext ω
    simp only [SymbolicDynamics.FullShift.mem_cylinder, Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨fun hω k hk ↦ hω _ hk, fun hω u hu ↦ ?_⟩
    have hu' := hU u hu
    have hk : -(N : ℤ) + ((⟨(u + N).toNat, by omega⟩ : Fin (2 * N + 1)) : ℕ) = u := by
      rw [Fin.val_mk]
      omega
    have := hω ⟨(u + N).toNat, by omega⟩
    rw [hk] at this
    exact this hu
  rw [hc, ← Measure.map_apply (hm _ _) (Set.to_countable _).measurableSet, hw,
    Measure.map_apply (hm _ _) (Set.to_countable _).measurableSet]

end TauCeti
