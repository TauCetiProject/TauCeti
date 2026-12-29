/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph
public import TauCeti.Probability.Gibbs.Potential.FKG
import Mathlib.Logic.Equiv.Bool
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# The Ising model: potential, kernels and monotonicity in finite volume

The Ising model on `ℤ^d` has spins `±1` at the sites `TauCeti.Site d = Fin d → ℤ`. Spins are
encoded in `Bool` with `false` for `+1` and `true` for `-1`, the convention of `TauCeti.spin`, so
that a
configuration is a point of the full shift `TauCeti.IsingConfig d` over `Bool`, with `ℤ^d` acting
by translation. With this encoding the order of `Bool` is the reverse of the order of the spins:
a function nondecreasing in the spins is `Antitone`, and the all-plus configuration
`TauCeti.plusConfig d` is the least configuration.

The nearest-neighbour potential `TauCeti.isingPotential d β h` at inverse temperature `β` and
field `h` has energy `-β σ_i σ_j` on the pairs `{i, j}` of sites at `ℓ¹` distance `1`, energy
`-h σ_i` on the singletons and `0` elsewhere. It is absolutely summable, and for `β ≥ 0` its
energies are submodular, so the finite-volume kernels `TauCeti.isingKernel d β h Λ` inherit the
FKG and Holley inequalities of `TauCeti.Potential.gibbsDistribution`.

The kernels are covariant under the translations of `ℤ^d`, and the global spin flip
`TauCeti.spinFlip` maps the kernels at field `h` with boundary condition `ω` to the kernels at field
`-h` with the flipped boundary condition.

## Main definitions

* `TauCeti.Site`, `TauCeti.IsingConfig`, `TauCeti.plusConfig`, `TauCeti.minusConfig`.
* `TauCeti.spinFlip`, `TauCeti.translate`: the global spin flip and the translations.
* `TauCeti.plusOn`: the event that the spins in a finite set are all `+1`.
* `TauCeti.isingPotential`: the nearest-neighbour Ising potential.
* `TauCeti.isingKernel`: its finite-volume Gibbs kernels on the full shift.
* `TauCeti.IsIsingGibbs`: the Gibbs probability measures of the Ising model.

## Main results

* `TauCeti.isAbsSummable_isingPotential`, `TauCeti.isSubmodular_isingPotential`.
* `TauCeti.abs_hamiltonian_isingPotential_sub_le`: two configurations that agree on a finite volume
  `Λ` have Ising energies in `Λ` that differ by at most `2 |β|` times the number of
  nearest-neighbour pairs crossing the boundary of `Λ`.
* `TauCeti.adj_and_eq_pair_of_isingPotential_ne_zero`: a set of nonzero energy containing two
  distinct sites `i` and `j` is the nearest-neighbour pair `{i, j}`.
* `TauCeti.isIsingGibbs_iff`: the Gibbs measures are the probability measures satisfying the
  integrated DLR equations for the Ising kernels.
* `TauCeti.isingKernel_fkg`: the FKG inequality `E[f] E[g] ≤ E[f g]` for functions nondecreasing
  in the spins, under any boundary condition, for `β ≥ 0`.
* `TauCeti.isingKernel_mono_boundary`: a boundary condition with more plus spins gives larger
  expectations of functions nondecreasing in the spins.
* `TauCeti.isingKernel_plus_antitone`: with the plus boundary condition, these expectations
  decrease as the volume grows.
* `TauCeti.measure_ext_of_plusOn`: a finite measure is determined by its masses of the events
  `TauCeti.plusOn A`.
* `TauCeti.isingKernel_mono_field`, `TauCeti.continuous_integral_isingKernel_field`: in finite
  volume, expectations of functions nondecreasing in the spins are nondecreasing in the field for
  `β ≥ 0`, and for every `β` all expectations are continuous in it, as the energy is affine in the
  field (`TauCeti.hamiltonian_isingPotential_eq_sub`).
* `MeasureTheory.Measure.integral_spin_eq_two_mul_measureReal_plusOn_sub_one`: the
  magnetization `E[σ_i] = 2 P(σ_i = +1) - 1`.
* `TauCeti.measure_plusOn_singleton_eq`: under a translation-invariant measure all spins have the
  same probability to be `+1`.
* `TauCeti.isingKernel_map_smul`, `TauCeti.isingKernel_map_spinFlip`: the images of the kernels
  under the translations and under the spin flip.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017: (6.26), p. 277; Theorem 3.21, p. 104; Lemma 3.22, p. 105; Lemma 3.23, p. 106.
* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, Theorem 4.4,
  p. 60.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory

namespace TauCeti

/-! ### Sites, configurations and spins -/

/-- The sites of `ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- The Ising configurations: the full shift over `ℤ^d` with spins in `Bool`, `ℤ^d` acting by
translation. -/
abbrev IsingConfig (d : ℕ) : Type := (⊤ : Subshift (Multiplicative (Site d)) (Site d) Bool)

/-- The all-plus configuration. -/
def plusConfig (d : ℕ) : IsingConfig d := ⟨fun _ ↦ false, Subshift.mem_top _⟩

theorem plusConfig_def (d : ℕ) : plusConfig d = ⟨fun _ ↦ false, Subshift.mem_top _⟩ :=
  (rfl)

@[simp]
theorem plusConfig_apply (d : ℕ) (i : Site d) : (plusConfig d).val i = false :=
  (rfl)

/-- The all-plus configuration has the least underlying function. -/
theorem plusConfig_val (d : ℕ) : (plusConfig d).val = ⊥ := by
  ext i
  simp only [plusConfig_apply, Pi.bot_apply, bot_eq_false]

/-- The all-plus configuration is the least configuration. -/
theorem plusConfig_le {d : ℕ} (ω : IsingConfig d) : plusConfig d ≤ ω := by
  apply Subtype.coe_le_coe.mp
  rw [plusConfig_val]
  exact bot_le

/-- The all-minus configuration. -/
def minusConfig (d : ℕ) : IsingConfig d := ⟨fun _ ↦ true, Subshift.mem_top _⟩

theorem minusConfig_def (d : ℕ) : minusConfig d = ⟨fun _ ↦ true, Subshift.mem_top _⟩ :=
  (rfl)

@[simp]
theorem minusConfig_apply (d : ℕ) (i : Site d) : (minusConfig d).val i = true :=
  (rfl)

/-- The all-minus configuration has the greatest underlying function. -/
theorem minusConfig_val (d : ℕ) : (minusConfig d).val = ⊤ := by
  ext i
  simp only [minusConfig_apply, Pi.top_apply, top_eq_true]

/-- The all-minus configuration is the greatest configuration. -/
theorem le_minusConfig {d : ℕ} (ω : IsingConfig d) : ω ≤ minusConfig d := by
  apply Subtype.coe_le_coe.mp
  rw [minusConfig_val]
  exact le_top

/-! ### The spin flip and the translations -/

section Symmetry

variable {d : ℕ}

/-- The global spin flip `σ ↦ -σ`. -/
def spinFlip (ω : IsingConfig d) : IsingConfig d := ⟨fun i ↦ !ω.val i, Subshift.mem_top _⟩

@[simp]
theorem spinFlip_apply (ω : IsingConfig d) (i : Site d) : (spinFlip ω).val i = !ω.val i :=
  (rfl)

@[simp]
theorem spinFlip_spinFlip (ω : IsingConfig d) : spinFlip (spinFlip ω) = ω :=
  Subtype.ext (funext fun i ↦ by simp)

theorem measurable_spinFlip : Measurable (spinFlip (d := d)) :=
  (measurable_pi_not.comp measurable_subtypeVal).subtype_mk

theorem continuous_spinFlip : Continuous (spinFlip (d := d)) :=
  continuous_induced_rng.2 (continuous_pi fun i ↦
    continuous_of_discreteTopology.comp ((continuous_apply i).comp continuous_subtypeVal))

/-- The spin flip reverses the order of the configurations. -/
theorem antitone_spinFlip : Antitone (spinFlip (d := d)) := fun ω ω' hω ↦ by
  refine Subtype.coe_le_coe.1 fun i ↦ ?_
  have hi := Subtype.coe_le_coe.2 hω i
  revert hi
  simp only [spinFlip_apply]
  cases ω.val i <;> cases ω'.val i <;> simp

/-- Flipping the spins twice gives back the measure. -/
@[simp]
theorem _root_.MeasureTheory.Measure.map_spinFlip_map_spinFlip (μ : Measure (IsingConfig d)) :
    (μ.map spinFlip).map spinFlip = μ := by
  have hinv : spinFlip (d := d) ∘ spinFlip = id := funext spinFlip_spinFlip
  rw [Measure.map_map measurable_spinFlip measurable_spinFlip, hinv, Measure.map_id]

/-- The spin flip of the all-plus configuration is the all-minus configuration. -/
@[simp]
theorem spinFlip_plusConfig : spinFlip (plusConfig d) = minusConfig d :=
  Subtype.ext (funext fun i ↦ by simp)

@[simp]
theorem spinFlip_minusConfig : spinFlip (minusConfig d) = plusConfig d := by
  rw [← spinFlip_plusConfig, spinFlip_spinFlip]

/-- The preimage of a cylinder event under the spin flip is a cylinder event. -/
theorem exists_preimage_spinFlip_eq {A : Set (Site d → Bool)}
    (hA : A ∈ measurableCylinders (fun _ : Site d ↦ Bool)) :
    ∃ B ∈ measurableCylinders (fun _ : Site d ↦ Bool),
      spinFlip ⁻¹' (Subtype.val ⁻¹' A : Set (IsingConfig d)) = Subtype.val ⁻¹' B := by
  obtain ⟨s, t, ht, rfl⟩ := (mem_measurableCylinders A).1 hA
  refine ⟨cylinder s ((fun x i ↦ !x i) ⁻¹' t),
    cylinder_mem_measurableCylinders _ _ (measurable_pi_not ht), ?_⟩
  ext ω
  have heq : s.restrict (spinFlip ω).val = fun i ↦ !s.restrict ω.val i :=
    funext fun i ↦ spinFlip_apply ω i
  simp only [Set.mem_preimage, mem_cylinder, heq]

/-- The translation of the configurations by `a`: `(translate a ω) i = ω (i + a)`. -/
def translate (a : Site d) (ω : IsingConfig d) : IsingConfig d :=
  ⟨fun i ↦ ω.val (i + a), Subshift.mem_top _⟩

@[simp]
theorem translate_apply (a : Site d) (ω : IsingConfig d) (i : Site d) :
    (translate a ω).val i = ω.val (i + a) :=
  (rfl)

/-- The translation by `a` is the action of `-a`. -/
theorem translate_eq_smul (a : Site d) :
    translate a = (Multiplicative.ofAdd (-a) • · : IsingConfig d → IsingConfig d) := by
  funext ω
  refine Subtype.ext (funext fun i ↦ ?_)
  simp [Subshift.smul_apply, ← toAdd_vadd, add_comm]

theorem measurable_translate (a : Site d) : Measurable (translate a) := by
  rw [translate_eq_smul]
  exact measurable_const_smul _

theorem continuous_translate (a : Site d) : Continuous (translate a) := by
  rw [translate_eq_smul]
  exact continuous_const_smul _

end Symmetry

/-! ### The events `plusOn A` -/

section PlusOn

variable {d : ℕ}

/-- The event that the spins in `A` are all `+1`. -/
def plusOn (A : Finset (Site d)) : Set (IsingConfig d) := {ω | ∀ i ∈ A, ω.val i = false}

@[simp]
theorem mem_plusOn {A : Finset (Site d)} {ω : IsingConfig d} :
    ω ∈ plusOn A ↔ ∀ i ∈ A, ω.val i = false :=
  Iff.rfl

theorem plusOn_eq_biInter (A : Finset (Site d)) :
    plusOn A = ⋂ i ∈ A, (fun ω : IsingConfig d ↦ ω.val i) ⁻¹' {false} := by
  ext ω
  simp

/-- The event `plusOn A` is the trace of the cylinder event of the all-plus pattern on `A`. -/
theorem plusOn_eq_preimage_cylinder (A : Finset (Site d)) :
    plusOn A = Subtype.val ⁻¹' cylinder (α := fun _ : Site d ↦ Bool) A {fun _ ↦ false} := by
  ext ω
  simp [mem_cylinder, funext_iff]

theorem measurableSet_plusOn (A : Finset (Site d)) : MeasurableSet (plusOn A) :=
  plusOn_eq_preimage_cylinder A ▸ measurableSet_preimage_cylinder A _

theorem isClopen_plusOn (A : Finset (Site d)) : IsClopen (plusOn A) :=
  plusOn_eq_preimage_cylinder A ▸ isClopen_preimage_cylinder A _

/-- The spin flip carries the events `plusOn A` to the cylinder events of the all-minus pattern. -/
theorem preimage_spinFlip_fullShift_cylinder_true (A : Finset (Site d)) :
    spinFlip ⁻¹' (Subtype.val ⁻¹'
      SymbolicDynamics.FullShift.cylinder A (fun _ ↦ true) : Set (IsingConfig d)) = plusOn A := by
  ext ω
  simp [SymbolicDynamics.FullShift.mem_cylinder]

/-- Lowering the Boolean configuration raises the physical spins, so `plusOn A` is a down-set. -/
theorem mem_plusOn_of_le {A : Finset (Site d)} {ω ω' : IsingConfig d} (hωω' : ω ≤ ω')
    (hω' : ω' ∈ plusOn A) : ω ∈ plusOn A := fun i hi ↦ by
  have := Subtype.coe_le_coe.2 hωω' i
  rw [hω' i hi] at this
  exact le_antisymm this (Bool.false_le _)

/-- The indicator of `plusOn A` is nondecreasing in the spins. -/
theorem antitone_indicator_plusOn (A : Finset (Site d)) :
    Antitone ((plusOn A).indicator (1 : IsingConfig d → ℝ)) := fun ω ω' hωω' ↦ by
  by_cases hω' : ω' ∈ plusOn A
  · rw [Set.indicator_of_mem hω', Set.indicator_of_mem (mem_plusOn_of_le hωω' hω')]
    exact le_rfl
  · rw [Set.indicator_of_notMem hω']
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- If the spins do not increase from `ω` to `ω'` and one spin in `A` changes from `+1` to `-1`, the
number of spins `+1` in `A` drops by at least `1`. -/
theorem sum_indicator_plusOn_add_one_le {A : Finset (Site d)} {ω ω' : IsingConfig d}
    (hω : ω ≤ ω') {j : Site d} (hjA : j ∈ A) (hj : ω ∈ plusOn {j}) (hj' : ω' ∉ plusOn {j}) :
    ∑ i ∈ A, (plusOn {i}).indicator (1 : IsingConfig d → ℝ) ω' + 1 ≤
      ∑ i ∈ A, (plusOn {i}).indicator 1 ω := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ A.erase j) ↦ antitone_indicator_plusOn {i} hω
  rw [← Finset.add_sum_erase _ _ hjA, ← Finset.add_sum_erase A _ hjA,
    Set.indicator_of_notMem hj', Set.indicator_of_mem hj, Pi.one_apply]
  linarith

/-- The number of spins `+1` in `A`, less the indicator that all of them are `+1`, is nondecreasing
in the spins. -/
theorem antitone_sum_indicator_plusOn_sub (A : Finset (Site d)) :
    Antitone (∑ i ∈ A, (plusOn {i}).indicator (1 : IsingConfig d → ℝ) -
      (plusOn A).indicator 1) := by
  intro ω ω' hω
  simp only [Pi.sub_apply, Finset.sum_apply]
  have hi (i : Site d) : (plusOn {i}).indicator (1 : IsingConfig d → ℝ) ω' ≤
      (plusOn {i}).indicator 1 ω := antitone_indicator_plusOn {i} hω
  by_cases hA : ω ∈ plusOn A
  · by_cases hA' : ω' ∈ plusOn A
    · simpa [Set.indicator_of_mem hA, Set.indicator_of_mem hA'] using
        Finset.sum_le_sum fun i (_ : i ∈ A) ↦ hi i
    · -- One spin in `A` changes, and this makes up for the indicator.
      obtain ⟨j, hj, hj'⟩ : ∃ j ∈ A, ω' ∉ plusOn {j} := by
        simpa [mem_plusOn] using hA'
      have h := sum_indicator_plusOn_add_one_le hω hj (by simpa using mem_plusOn.1 hA j hj) hj'
      rw [Set.indicator_of_notMem hA', Set.indicator_of_mem hA, Pi.one_apply]
      linarith
  · have hA' : ω' ∉ plusOn A := fun h ↦ hA (mem_plusOn_of_le hω h)
    simpa [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA'] using
      Finset.sum_le_sum fun i (_ : i ∈ A) ↦ hi i

/-- **The events `plusOn A` determine a finite measure.** -/
theorem measure_ext_of_plusOn {μ ν : Measure (IsingConfig d)} [IsFiniteMeasure μ]
    (h : ∀ A, μ (plusOn A) = ν (plusOn A)) : μ = ν := by
  -- Spin flip carries the events `plusOn A` to the all-true cylinders.
  have heq : μ.map spinFlip = ν.map spinFlip := by
    refine measure_ext_of_preimage_cylinder_true fun A ↦ ?_
    have hm := measurableSet_preimage_fullShift_cylinder
      (X := ((⊤ : Subshift (Multiplicative (Site d)) (Site d) Bool) : Set (Site d → Bool)))
      A (fun _ ↦ true)
    refine (Measure.map_apply measurable_spinFlip hm).trans
      (Eq.trans ?_ (Measure.map_apply measurable_spinFlip hm).symm)
    exact (preimage_spinFlip_fullShift_cylinder_true A).symm ▸ h A
  rw [← μ.map_spinFlip_map_spinFlip, heq, ν.map_spinFlip_map_spinFlip]

end PlusOn

/-- Under a translation-invariant measure all spins have the same probability to be `+1`. -/
theorem measure_plusOn_singleton_eq {μ : Measure (IsingConfig d)}
    (hμ : ∀ a : Site d, μ.map (translate a) = μ) (i : Site d) :
    μ (plusOn {i}) = μ (plusOn {0}) := by
  conv_rhs => rw [← hμ i, Measure.map_apply (measurable_translate i) (measurableSet_plusOn _)]
  congr 1
  ext ω
  simp

/-- The magnetization of a spin is determined by its probability to be `+1`:
`E[σ_i] = 2 P(σ_i = +1) - 1`. -/
theorem _root_.MeasureTheory.Measure.integral_spin_eq_two_mul_measureReal_plusOn_sub_one
    (μ : Measure (IsingConfig d)) [IsProbabilityMeasure μ] (i : Site d) :
    ∫ ω, spin ω.val i ∂μ = 2 * μ.real (plusOn {i}) - 1 := by
  have h (ω : IsingConfig d) :
      spin ω.val i = 2 * (plusOn {i}).indicator (1 : IsingConfig d → ℝ) ω - 1 := by
    by_cases hω : ω ∈ plusOn {i}
    · have : ω.val i = false := by simpa using hω
      rw [Set.indicator_of_mem hω, spin_def, this]
      norm_num
    · have : ω.val i = true := by simpa using hω
      rw [Set.indicator_of_notMem hω, spin_def, this]
      norm_num
  simp only [h]
  have hint : Integrable ((plusOn {i}).indicator (1 : IsingConfig d → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_plusOn _)
  rw [integral_sub (hint.const_mul 2) (integrable_const _), integral_const_mul,
    integral_indicator_one (measurableSet_plusOn _), integral_const, probReal_univ, one_smul]

/-- The spin flip exchanges the probabilities of the spins `+1` and `-1`. -/
theorem _root_.MeasureTheory.Measure.real_map_spinFlip_plusOn (μ : Measure (IsingConfig d))
    [IsProbabilityMeasure μ] (i : Site d) :
    (μ.map spinFlip).real (plusOn {i}) = 1 - μ.real (plusOn {i}) := by
  have hflip : spinFlip ⁻¹' plusOn {i} = (plusOn {i} : Set (IsingConfig d))ᶜ := by
    ext ω
    simp
  rw [map_measureReal_apply measurable_spinFlip (measurableSet_plusOn _), hflip,
    probReal_compl_eq_one_sub (measurableSet_plusOn _)]

/-! ### The potential -/

open Classical in
/-- The nearest-neighbour Ising potential at inverse temperature `β` and field `h`:
`-β σ_i σ_j` on nearest-neighbour pairs, `-h σ_i` on singletons. -/
noncomputable def isingPotential (d : ℕ) (β h : ℝ) : Potential (Site d) Bool where
  toFun B ω :=
    if ∃ i j : Site d, B = {i, j} ∧ (latticeGraph d).Adj i j then -β * ∏ i ∈ B, spin ω i
    else if ∃ i : Site d, B = {i} then -h * ∏ i ∈ B, spin ω i else 0
  dependsOn' B ω η hωη := by
    have : ∏ i ∈ B, spin ω i = ∏ i ∈ B, spin η i :=
      prod_congr rfl fun i hi ↦ by rw [spin_def, spin_def, hωη i (mem_coe.2 hi)]
    simp only [this]
  toFun_empty' := by
    funext ω
    rw [ite_eq_right, ite_eq_right]
    · rfl
    · rintro ⟨i, hi⟩
      exact (singleton_nonempty i).ne_empty hi.symm
    · rintro ⟨i, j, hij, -⟩
      exact (insert_nonempty i {j}).ne_empty hij.symm

variable {d : ℕ} {β h : ℝ}

open Classical in
theorem isingPotential_apply (B : Finset (Site d)) (ω : Site d → Bool) :
    isingPotential d β h B ω =
      if ∃ i j : Site d, B = {i, j} ∧ (latticeGraph d).Adj i j then -β * ∏ i ∈ B, spin ω i
      else if ∃ i : Site d, B = {i} then -h * ∏ i ∈ B, spin ω i else 0 :=
  (rfl)

/-- The energy of a nearest-neighbour pair is `-β σ_i σ_j`. -/
theorem isingPotential_pair {i j : Site d} (hij : (latticeGraph d).Adj i j) (ω : Site d → Bool) :
    isingPotential d β h {i, j} ω = -β * (spin ω i * spin ω j) := by
  rw [isingPotential_apply, ite_eq_left ⟨i, j, rfl, hij⟩, prod_pair hij.ne]

/-- The energy of a singleton is `-h σ_i`. -/
@[simp]
theorem isingPotential_singleton (i : Site d) (ω : Site d → Bool) :
    isingPotential d β h {i} ω = -h * spin ω i := by
  rw [isingPotential_apply, ite_eq_right, ite_eq_left ⟨i, rfl⟩, prod_singleton]
  rintro ⟨a, b, hab, hs⟩
  have ha : a ∈ ({i} : Finset (Site d)) := hab ▸ mem_insert_self a _
  have hb : b ∈ ({i} : Finset (Site d)) := hab ▸ mem_insert_of_mem (mem_singleton_self b)
  obtain rfl := mem_singleton.1 ha
  obtain rfl := mem_singleton.1 hb
  exact hs.ne rfl

/-- A finite set of sites that is neither a nearest-neighbour pair nor a singleton has energy
`0`. -/
theorem isingPotential_eq_zero {B : Finset (Site d)}
    (h₁ : ¬∃ i j : Site d, B = {i, j} ∧ (latticeGraph d).Adj i j) (h₂ : ¬∃ i : Site d, B = {i}) :
    isingPotential d β h B = 0 :=
  funext fun ω ↦ by
    rw [isingPotential_apply, ite_eq_right h₁, ite_eq_right h₂, Pi.zero_apply]

variable (d β h) in
/-- A finite set of sites is a nearest-neighbour pair or a singleton, or has energy `0`. -/
theorem exists_eq_pair_or_exists_eq_singleton_or_isingPotential_eq_zero (B : Finset (Site d)) :
    (∃ i j : Site d, B = {i, j} ∧ (latticeGraph d).Adj i j) ∨ (∃ i : Site d, B = {i}) ∨
      isingPotential d β h B = 0 := by
  by_cases h₁ : ∃ i j : Site d, B = {i, j} ∧ (latticeGraph d).Adj i j
  · exact Or.inl h₁
  by_cases h₂ : ∃ i : Site d, B = {i}
  · exact Or.inr (Or.inl h₂)
  · exact Or.inr (Or.inr (isingPotential_eq_zero h₁ h₂))

/-- Two sites of a set of nonzero energy differ by at most `1` in every coordinate. -/
theorem abs_sub_le_one_of_isingPotential_ne_zero {B : Finset (Site d)}
    (hB : isingPotential d β h B ≠ 0) {x y : Site d} (hx : x ∈ B) (hy : y ∈ B) (k : Fin d) :
    |x k - y k| ≤ 1 := by
  rcases exists_eq_pair_or_exists_eq_singleton_or_isingPotential_eq_zero d β h B with
    ⟨a, b, rfl, hab⟩ | ⟨a, rfl⟩ | h₀
  · have hk : |a k - b k| ≤ 1 := latticeGraph_adj.mp hab ▸
      single_le_sum (f := fun k ↦ |a k - b k|) (fun _ _ ↦ abs_nonneg _) (mem_univ k)
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact hk | (rw [abs_sub_comm]; exact hk) | simp
  · obtain rfl := mem_singleton.1 hx
    obtain rfl := mem_singleton.1 hy
    simp
  · exact absurd h₀ hB

/-- A set of sites containing two distinct sites `i` and `j` has nonzero Ising energy only if
it is the nearest-neighbour pair `{i, j}`. -/
theorem adj_and_eq_pair_of_isingPotential_ne_zero {B : Finset (Site d)}
    (hB : isingPotential d β h B ≠ 0) {i j : Site d} (hij : i ≠ j) (hi : i ∈ B) (hj : j ∈ B) :
    (latticeGraph d).Adj i j ∧ B = {i, j} := by
  rcases exists_eq_pair_or_exists_eq_singleton_or_isingPotential_eq_zero d β h B with
    ⟨a, b, rfl, hab⟩ | ⟨a, rfl⟩ | h₀
  · simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · exact ⟨hab, rfl⟩
    · exact ⟨hab.symm, pair_comm _ _⟩
    · exact absurd rfl hij
  · exact absurd ((mem_singleton.1 hi).trans (mem_singleton.1 hj).symm) hij
  · exact absurd h₀ hB

variable (d β h) in
/-- The Ising potential is absolutely summable: only finitely many sets containing a given site
have nonzero energy. -/
theorem isAbsSummable_isingPotential : (isingPotential d β h).IsAbsSummable := by
  rw [Potential.isAbsSummable_iff]
  intro i
  refine summable_of_hasFiniteSupport
    (((Fintype.piFinset fun k ↦ Icc (i k - 1) (i k + 1)).powerset.finite_toSet.preimage
      Subtype.val_injective.injOn).subset fun B hB ↦ ?_)
  have hne : isingPotential d β h B.val ≠ 0 := fun h₀ ↦ hB (by simp [Potential.supNorm_def, h₀])
  simp only [Set.mem_preimage, mem_coe, mem_powerset]
  intro x hx
  have hk (k : Fin d) := abs_le.1 (abs_sub_le_one_of_isingPotential_ne_zero hne hx B.property k)
  exact Fintype.mem_piFinset.2 fun k ↦ mem_Icc.2 ⟨by linarith [(hk k).1], by linarith [(hk k).2]⟩

/-- **The boundary effect for the Ising energy.** If two configurations agree on the finite volume
`Λ`, their Ising energies in `Λ` differ by at most `2 |β|` times the number of nearest-neighbour
pairs with one site in `Λ` and the other outside `Λ`. -/
theorem abs_hamiltonian_isingPotential_sub_le {Λ : Finset (Site d)} {ω η : Site d → Bool}
    (hωη : ∀ i ∈ Λ, ω i = η i) :
    |(isingPotential d β h).hamiltonian Λ ω - (isingPotential d β h).hamiltonian Λ η| ≤
      (∑ i ∈ Λ, #((latticeGraph d).neighborFinset i \ Λ) : ℕ) * (2 * |β|) := by
  set T : Set (Finset (Site d)) := {B | ¬Disjoint B Λ}
  -- The sets whose energy can change: the pairs that cross the boundary of `Λ`.
  let S : Finset (Finset (Site d)) :=
    Λ.biUnion fun i ↦ ((latticeGraph d).neighborFinset i \ Λ).image fun j ↦ {i, j}
  have hcard : #S ≤ ∑ i ∈ Λ, #((latticeGraph d).neighborFinset i \ Λ) :=
    card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)
  have hs (ζ : Site d → Bool) := (isAbsSummable_isingPotential d β h).hasSum_hamiltonian Λ
    (fun B _ ↦ (isingPotential d β h).bddAbove_range_abs_apply B) ζ
  have hsum := (hasSum_subtype_iff_indicator (s := T)
    (f := fun B ↦ isingPotential d β h B ω - isingPotential d β h B η)).1 ((hs ω).sub (hs η))
  have hzero (B : Finset (Site d)) (hB : B ∉ S) : T.indicator
      (fun B ↦ isingPotential d β h B ω - isingPotential d β h B η) B = 0 := by
    refine Set.indicator_apply_eq_zero.2 fun hBT ↦ sub_eq_zero.2 ?_
    obtain ⟨i, hiB, hi⟩ := not_disjoint_iff.1 hBT
    by_cases hsub : B ⊆ Λ
    · exact (isingPotential d β h).dependsOn B fun j hj ↦ hωη j (hsub hj)
    obtain ⟨j, hjB, hj⟩ := not_subset.1 hsub
    by_contra hne
    have h₀ : isingPotential d β h B ≠ 0 := fun h₀ ↦ hne (by simp [h₀])
    obtain ⟨hadj, rfl⟩ :=
      adj_and_eq_pair_of_isingPotential_ne_zero h₀ (ne_of_mem_of_not_mem hi hj) hiB hjB
    exact hB (mem_biUnion.2 ⟨i, hi, mem_image_of_mem _ (by simpa [hj] using hadj)⟩)
  have hle (B : Finset (Site d)) (hB : B ∈ S) : |T.indicator
      (fun B ↦ isingPotential d β h B ω - isingPotential d β h B η) B| ≤ 2 * |β| := by
    obtain ⟨i, -, hB⟩ := mem_biUnion.1 hB
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hB
    rw [mem_sdiff, SimpleGraph.mem_neighborFinset] at hj
    rw [← Real.norm_eq_abs]
    refine (norm_indicator_le_norm_self _ _).trans ((abs_sub _ _).trans_eq ?_)
    simp [isingPotential_pair hj.1, abs_mul, abs_spin, two_mul]
  rw [← hsum.tsum_eq, tsum_eq_sum hzero]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hle).trans ?_)
  rw [nsmul_eq_mul]
  gcongr

variable (d) in
/-- For `β ≥ 0` the energies of the Ising potential are submodular: the model is
ferromagnetic. -/
theorem isSubmodular_isingPotential (hβ : 0 ≤ β) (h : ℝ) (B : Finset (Site d)) :
    IsSubmodular (isingPotential d β h B) := by
  rw [isSubmodular_def]
  intro x y
  rcases exists_eq_pair_or_exists_eq_singleton_or_isingPotential_eq_zero d β h B with
    ⟨i, j, rfl, hij⟩ | ⟨i, rfl⟩ | h₀
  · simp only [isingPotential_pair hij]
    linarith [mul_le_mul_of_nonneg_left (spin_mul_spin_add_le x y i j) hβ]
  · simp only [isingPotential_singleton]
    rw [← mul_add, ← mul_add, spin_sup_add_spin_inf]
  · simp [h₀]

/-! ### The kernels and the Gibbs measures -/

variable (d β h) in
/-- The finite-volume Ising kernels with boundary conditions: the Gibbs kernels of the Ising
potential on the full shift. -/
noncomputable def isingKernel (Λ : Finset (Site d)) :
    Kernel[(⊤ : Subshift (Multiplicative (Site d)) (Site d) Bool).exterior Λ]
      (IsingConfig d) (IsingConfig d) :=
  Potential.gibbsKernel _ (isAbsSummable_isingPotential d β h) Λ

theorem isingKernel_def (Λ : Finset (Site d)) :
    isingKernel d β h Λ = Potential.gibbsKernel _ (isAbsSummable_isingPotential d β h) Λ :=
  (rfl)

instance isMarkovKernel_isingKernel (Λ : Finset (Site d)) :
    IsMarkovKernel (isingKernel d β h Λ) :=
  Potential.isMarkovKernel_gibbsKernel _ _ Λ

/-- Integrating against an Ising kernel is integrating against the Gibbs distribution of the
Ising potential. -/
theorem integral_isingKernel (Λ : Finset (Site d)) (ω : IsingConfig d) (f : IsingConfig d → ℝ) :
    ∫ x, f x ∂isingKernel d β h Λ ω =
      ∫ x, f ⟨x, Subshift.mem_top x⟩ ∂(isingPotential d β h).gibbsDistribution Λ ω.val := by
  simpa only [Subtype.coe_eta, isingKernel_def] using
    Potential.integral_gibbsKernel _ (isAbsSummable_isingPotential d β h) Λ ω
      (fun x ↦ f ⟨x, Subshift.mem_top x⟩)

variable (d β h) in
/-- The Gibbs probability measures of the Ising model: the probability measures that are Gibbs
for the specification of the Ising potential. -/
def IsIsingGibbs (μ : Measure (IsingConfig d)) : Prop :=
  IsProbabilityMeasure μ ∧ (Potential.gibbsSpecification (Multiplicative (Site d))
    (isAbsSummable_isingPotential d β h)).IsGibbs μ

theorem isIsingGibbs_def {μ : Measure (IsingConfig d)} :
    IsIsingGibbs d β h μ ↔ IsProbabilityMeasure μ ∧
      (Potential.gibbsSpecification (Multiplicative (Site d))
        (isAbsSummable_isingPotential d β h)).IsGibbs μ :=
  (Iff.rfl)

/-- The Gibbs measures of the Ising model are the Gibbs measures of the specification of the
Ising potential. -/
theorem isIsingGibbs_iff_mem_gibbsMeasures {μ : Measure (IsingConfig d)} :
    IsIsingGibbs d β h μ ↔ μ ∈ (Potential.gibbsSpecification (Multiplicative (Site d))
      (isAbsSummable_isingPotential d β h)).gibbsMeasures :=
  Specification.mem_gibbsMeasures_iff.symm

/-- The Gibbs measures of the Ising model are the probability measures satisfying the integrated
DLR equations for the Ising kernels. -/
theorem isIsingGibbs_iff {μ : Measure (IsingConfig d)} :
    IsIsingGibbs d β h μ ↔ IsProbabilityMeasure μ ∧ ∀ (Λ : Finset (Site d))
      (A : Set (IsingConfig d)), MeasurableSet A → ∫⁻ ω, isingKernel d β h Λ ω A ∂μ = μ A := by
  simp only [isIsingGibbs_def, Potential.isGibbs_gibbsSpecification_iff, isingKernel_def,
    Potential.gibbsKernel_apply]

/-! ### Monotonicity in finite volume -/

/-- **The FKG inequality for the Ising model.** For `β ≥ 0`, any field and any boundary
condition, functions nondecreasing in the spins are positively correlated under the
finite-volume kernel. -/
theorem isingKernel_fkg (hβ : 0 ≤ β) (h : ℝ) (Λ : Finset (Site d)) (ω : IsingConfig d)
    {f g : IsingConfig d → ℝ} (hf : Antitone f) (hg : Antitone g) :
    (∫ x, f x ∂isingKernel d β h Λ ω) * (∫ x, g x ∂isingKernel d β h Λ ω) ≤
      ∫ x, f x * g x ∂isingKernel d β h Λ ω := by
  rw [integral_isingKernel, integral_isingKernel, integral_isingKernel]
  exact Potential.integral_mul_integral_le_integral_mul_gibbsDistribution_of_antitone
    (isAbsSummable_isingPotential d β h) (isSubmodular_isingPotential d hβ h) Λ ω.val
    (hf.comp_monotone fun _ _ hab ↦ Subtype.mk_le_mk.mpr hab)
    (hg.comp_monotone fun _ _ hab ↦ Subtype.mk_le_mk.mpr hab)

/-- **Monotonicity in the boundary condition.** For `β ≥ 0`, a boundary condition with more
plus spins (`η ≤ ω` in the order of `Bool`, where `false` is `+1`) gives larger expectations of
functions nondecreasing in the spins. -/
theorem isingKernel_mono_boundary (hβ : 0 ≤ β) (h : ℝ) (Λ : Finset (Site d))
    {η ω : IsingConfig d} (hηω : η ≤ ω) {f : IsingConfig d → ℝ} (hf : Antitone f) :
    ∫ x, f x ∂isingKernel d β h Λ ω ≤ ∫ x, f x ∂isingKernel d β h Λ η := by
  rw [integral_isingKernel, integral_isingKernel]
  exact Potential.integral_gibbsDistribution_anti
    (isAbsSummable_isingPotential d β h) (isSubmodular_isingPotential d hβ h) Λ
    (Subtype.coe_le_coe.mpr hηω)
    (hf.comp_monotone fun _ _ hab ↦ Subtype.mk_le_mk.mpr hab)

/-- **The energy of a configuration is affine in the field**: the field contributes
`-h ∑_{i ∈ Λ} σ_i` to the Hamiltonian of the finite volume `Λ`. -/
theorem hamiltonian_isingPotential_eq_sub (Λ : Finset (Site d)) (ω : Site d → Bool) :
    (isingPotential d β h).hamiltonian Λ ω =
      (isingPotential d β 0).hamiltonian Λ ω - h * ∑ i ∈ Λ, spin ω i := by
  have hs (h : ℝ) := (isAbsSummable_isingPotential d β h).hasSum_hamiltonian Λ
    (fun B _ ↦ (isingPotential d β h).bddAbove_range_abs_apply B) ω
  -- The two potentials differ on the singletons only.
  let g : Λ → {B : Finset (Site d) | ¬Disjoint B Λ} := fun i ↦ ⟨{i.val}, by simp⟩
  have hg : Function.Injective g := fun i j hij ↦
    Subtype.ext (Finset.singleton_injective (congrArg Subtype.val hij))
  have hfield : HasSum (fun B : {B : Finset (Site d) | ¬Disjoint B Λ} ↦
      isingPotential d β h B ω - isingPotential d β 0 B ω) (∑ i : Λ, -h * spin ω i) := by
    have h1 : (fun i : Λ ↦ -h * spin ω i) = (fun B : {B : Finset (Site d) | ¬Disjoint B Λ} ↦
        isingPotential d β h B ω - isingPotential d β 0 B ω) ∘ g := by
      ext i
      simp [g, isingPotential_singleton]
    refine (hg.hasSum_iff fun B hB ↦ ?_).1 (h1 ▸ hasSum_fintype _)
    have h₂ : ¬∃ i : Site d, B.val = {i} := fun ⟨i, hi⟩ ↦
      hB ⟨⟨i, by simpa [hi] using B.property⟩, Subtype.ext hi.symm⟩
    by_cases h₁ : ∃ i j : Site d, B.val = {i, j} ∧ (latticeGraph d).Adj i j
    · obtain ⟨i, j, hij, hadj⟩ := h₁
      rw [hij, isingPotential_pair hadj, isingPotential_pair hadj, sub_self]
    · rw [isingPotential_eq_zero h₁ h₂, isingPotential_eq_zero h₁ h₂, sub_self]
  have key := ((hs h).sub (hs 0)).unique hfield
  rw [Finset.sum_coe_sort Λ fun i ↦ -h * spin ω i, ← Finset.mul_sum] at key
  linarith

/-- The expectation of a function under the finite-volume kernel is continuous in the field. -/
theorem continuous_integral_isingKernel_field (Λ : Finset (Site d)) (ω : IsingConfig d)
    (f : IsingConfig d → ℝ) : Continuous fun h ↦ ∫ x, f x ∂isingKernel d β h Λ ω := by
  classical
  simp only [integral_isingKernel, Potential.integral_gibbsDistribution_eq_sum_updateFinset,
    Potential.partitionFunction_eq_sum_updateFinset]
  have hcont (x : Site d → Bool) :
      Continuous fun h ↦ Real.exp (-(isingPotential d β h).hamiltonian Λ x) :=
    (by fun_prop : Continuous fun h : ℝ ↦
      Real.exp (-((isingPotential d β 0).hamiltonian Λ x - h * ∑ i ∈ Λ, spin x i))).congr
        fun h ↦ by rw [← hamiltonian_isingPotential_eq_sub]
  exact continuous_finsetSum _ fun ζ _ ↦ ((hcont _).div
    (continuous_finsetSum _ fun ζ _ ↦ hcont _) fun h ↦
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne').fun_smul
        continuous_const

/-- For `h ≤ h'` the interaction energies at field `h'` less those at field `h` are nonincreasing in
the spins. -/
theorem monotone_isingPotential_sub {h h' : ℝ} (hh : h ≤ h') (B : Finset (Site d)) :
    Monotone (isingPotential d β h' B - isingPotential d β h B) := by
  by_cases h₁ : ∃ i j : Site d, B = {i, j} ∧ (latticeGraph d).Adj i j
  · obtain ⟨i, j, rfl, hij⟩ := h₁
    intro x y _
    simp [isingPotential_pair hij]
  by_cases h₂ : ∃ i : Site d, B = {i}
  · obtain ⟨i, rfl⟩ := h₂
    intro x y hxy
    simp only [Pi.sub_apply, isingPotential_singleton]
    nlinarith [antitone_spin i hxy]
  rw [isingPotential_eq_zero h₁ h₂, isingPotential_eq_zero h₁ h₂, sub_self]
  exact monotone_const

/-- **Monotonicity in the field.** For `β ≥ 0`, the expectation of a function nondecreasing in the
spins under the finite-volume kernel is nondecreasing in the field. -/
theorem isingKernel_mono_field (hβ : 0 ≤ β) (Λ : Finset (Site d)) (ω : IsingConfig d)
    {f : IsingConfig d → ℝ} (hf : Antitone f) :
    Monotone fun h ↦ ∫ x, f x ∂isingKernel d β h Λ ω := by
  intro h h' hh
  have key := Potential.integral_gibbsDistribution_le_of_monotone_sub
    (isAbsSummable_isingPotential d β h') (isAbsSummable_isingPotential d β h)
    (isSubmodular_isingPotential d hβ h') (monotone_isingPotential_sub hh) Λ (le_refl ω.val)
    (f := fun x ↦ -f ⟨x, Subshift.mem_top x⟩) fun _ _ hab ↦
      neg_le_neg (hf (Subtype.mk_le_mk.mpr hab))
  rw [integral_neg, integral_neg, neg_le_neg_iff] at key
  simpa only [integral_isingKernel] using key

/-- **The plus boundary condition is antitone in the volume.** For `β ≥ 0` and `Λ₁ ⊆ Λ₂`, the
expectation of a function nondecreasing in the spins under the plus kernel of `Λ₂` is at most
that under the plus kernel of `Λ₁`. -/
theorem isingKernel_plus_antitone (hβ : 0 ≤ β) (h : ℝ) {Λ₁ Λ₂ : Finset (Site d)}
    (hΛ : Λ₁ ⊆ Λ₂) {f : IsingConfig d → ℝ} (hf : Antitone f) :
    ∫ x, f x ∂isingKernel d β h Λ₂ (plusConfig d) ≤
      ∫ x, f x ∂isingKernel d β h Λ₁ (plusConfig d) := by
  rw [integral_isingKernel, integral_isingKernel, plusConfig_val]
  exact Potential.integral_gibbsDistribution_bot_anti_volume
    (isAbsSummable_isingPotential d β h) (isSubmodular_isingPotential d hβ h) hΛ
    (hf.comp_monotone fun _ _ hab ↦ Subtype.mk_le_mk.mpr hab)

open scoped Pointwise

/-! ### Symmetries of the Ising kernels -/

/-- The Ising kernels are the kernels of the Gibbsian specification of the Ising potential. -/
theorem isingKernel_eq_gibbsSpecification_kernel (Λ : Finset (Site d)) :
    isingKernel d β h Λ = (Potential.gibbsSpecification (Multiplicative (Site d))
      (isAbsSummable_isingPotential d β h)).kernel Λ := by
  rw [isingKernel_def, Potential.gibbsSpecification_kernel]

/-- The Ising potential is translation invariant. -/
theorem isingPotential_smul (g : Multiplicative (Site d)) (B : Finset (Site d))
    (x : Site d → Bool) :
    isingPotential d β h (g • B) (fun i ↦ x (g⁻¹ • i)) = isingPotential d β h B x := by
  have hadj (g : Multiplicative (Site d)) {i j : Site d} :
      (latticeGraph d).Adj (g • i) (g • j) ↔ (latticeGraph d).Adj i j := by
    simp only [latticeGraph_adj, ← toAdd_vadd, vadd_eq_add, Pi.add_apply, add_sub_add_left_eq_sub]
  have hpair (g : Multiplicative (Site d)) (i j : Site d) : g • ({i, j} : Finset (Site d)) =
      {g • i, g • j} := by
    rw [Finset.smul_finset_insert, Finset.smul_finset_singleton]
  have hspin (i : Site d) : spin (fun j ↦ x (g⁻¹ • j)) (g • i) = spin x i := by
    simp only [spin_def, inv_smul_smul]
  by_cases h₁ : ∃ i j : Site d, B = {i, j} ∧ (latticeGraph d).Adj i j
  · obtain ⟨i, j, rfl, hij⟩ := h₁
    rw [hpair, isingPotential_pair ((hadj g).2 hij), isingPotential_pair hij, hspin, hspin]
  by_cases h₂ : ∃ i : Site d, B = {i}
  · obtain ⟨i, rfl⟩ := h₂
    rw [Finset.smul_finset_singleton, isingPotential_singleton, isingPotential_singleton, hspin]
  -- Otherwise `g • B` is neither a nearest-neighbour pair nor a singleton either.
  rw [isingPotential_eq_zero h₁ h₂, isingPotential_eq_zero, Pi.zero_apply, Pi.zero_apply]
  · rintro ⟨i, j, hB, hij⟩
    exact h₁ ⟨g⁻¹ • i, g⁻¹ • j, by rw [← hpair, ← hB, inv_smul_smul],
      (hadj g).1 (by rwa [smul_inv_smul, smul_inv_smul])⟩
  · rintro ⟨i, hi⟩
    exact h₂ ⟨g⁻¹ • i, by rw [← Finset.smul_finset_singleton, ← hi, inv_smul_smul]⟩

/-- The Ising potential at field `-h` of the flipped spins is the Ising potential at field `h`. -/
theorem isingPotential_neg_not (B : Finset (Site d)) (x : Site d → Bool) :
    isingPotential d β (-h) B (fun i ↦ !x i) = isingPotential d β h B x := by
  by_cases h₁ : ∃ i j : Site d, B = {i, j} ∧ (latticeGraph d).Adj i j
  · obtain ⟨i, j, rfl, hij⟩ := h₁
    rw [isingPotential_pair hij, isingPotential_pair hij, spin_not, spin_not, neg_mul_neg]
  by_cases h₂ : ∃ i : Site d, B = {i}
  · obtain ⟨i, rfl⟩ := h₂
    rw [isingPotential_singleton, isingPotential_singleton, spin_not]
    ring
  rw [isingPotential_eq_zero h₁ h₂, isingPotential_eq_zero h₁ h₂, Pi.zero_apply, Pi.zero_apply]

/-- **The Ising specification is translation equivariant.** -/
theorem isEquivariant_gibbsSpecification_isingPotential :
    (Potential.gibbsSpecification (Multiplicative (Site d))
      (isAbsSummable_isingPotential d β h)).IsEquivariant :=
  Potential.isEquivariant_gibbsSpecification _ isingPotential_smul

/-- Translating the Ising kernel with boundary condition `ω` in the volume `Λ` by `g` gives the
kernel with boundary condition `g • ω` in the volume `g • Λ`. -/
theorem isingKernel_map_smul (g : Multiplicative (Site d)) (Λ : Finset (Site d))
    (ω : IsingConfig d) :
    (isingKernel d β h Λ ω).map (g • ·) = isingKernel d β h (g • Λ) (g • ω) := by
  simp only [isingKernel_eq_gibbsSpecification_kernel]
  exact Specification.isEquivariant_iff.1 isEquivariant_gibbsSpecification_isingPotential g Λ ω

/-- The translates of the all-plus configuration are the all-plus configuration. -/
@[simp]
theorem smul_plusConfig (g : Multiplicative (Site d)) : g • plusConfig d = plusConfig d :=
  Subtype.ext (funext fun i ↦ by simp [Subshift.smul_apply])

/-- The translates of the all-minus configuration are the all-minus configuration. -/
@[simp]
theorem smul_minusConfig (g : Multiplicative (Site d)) : g • minusConfig d = minusConfig d :=
  Subtype.ext (funext fun i ↦ by simp [Subshift.smul_apply])

/-- **The spin flip of the Ising kernels.** Flipping the spins maps the Ising kernel at field `h`
with boundary condition `ω` to the kernel at field `-h` with the flipped boundary condition. -/
theorem isingKernel_map_spinFlip (Λ : Finset (Site d)) (ω : IsingConfig d) :
    (isingKernel d β h Λ ω).map spinFlip = isingKernel d β (-h) Λ (spinFlip ω) := by
  -- The spin flip of the configurations `Site d → Bool`.
  let e : (Site d → Bool) ≃ (Site d → Bool) := Equiv.piCongrRight fun _ ↦ Equiv.boolNot
  have he (x : Site d → Bool) (i : Site d) : e x i = !x i := by simp [e]
  have he' : ⇑e = fun x i ↦ !x i := funext fun x ↦ funext (he x)
  rw [isingKernel_def, isingKernel_def]
  refine Potential.map_gibbsKernel_eq (e := e) _ _
    (fun ω _ ↦ funext fun i ↦ by rw [he, spinFlip_apply])
    (e.bijOn fun x ↦ by simp [he]) fun x _ ↦ ?_
  simp only [Potential.hamiltonian_def, he']
  exact tsum_congr fun B ↦ isingPotential_neg_not B.val x

end TauCeti
