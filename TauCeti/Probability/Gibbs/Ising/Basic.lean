/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
public import TauCeti.Probability.Gibbs.Potential.FKG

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

## Main definitions

* `TauCeti.Site`, `TauCeti.IsingConfig`, `TauCeti.plusConfig`.
* `TauCeti.isingPotential`: the nearest-neighbour Ising potential.
* `TauCeti.isingKernel`: its finite-volume Gibbs kernels on the full shift.
* `TauCeti.IsIsingGibbs`: the Gibbs probability measures of the Ising model.

## Main results

* `TauCeti.isAbsSummable_isingPotential`, `TauCeti.isSubmodular_isingPotential`.
* `TauCeti.isIsingGibbs_iff`: the Gibbs measures are the probability measures satisfying the
  integrated DLR equations for the Ising kernels.
* `TauCeti.isingKernel_fkg`: the FKG inequality `E[f] E[g] ≤ E[f g]` for functions nondecreasing
  in the spins, under any boundary condition, for `β ≥ 0`.
* `TauCeti.isingKernel_mono_boundary`: a boundary condition with more plus spins gives larger
  expectations of functions nondecreasing in the spins.
* `TauCeti.isingKernel_plus_antitone`: with the plus boundary condition, these expectations
  decrease as the volume grows.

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

/-- The spin at a site is a decreasing function of the configuration, for the order of `Bool`. -/
theorem antitone_spin {ι : Type*} (i : ι) : Antitone fun x : ι → Bool ↦ spin x i := by
  have key (a b : Bool) (hab : a ≤ b) : (if b then -1 else 1 : ℝ) ≤ if a then -1 else 1 := by
    revert hab
    cases a <;> cases b <;> simp
  exact fun x y hxy ↦ by simpa only [spin_def] using key (x i) (y i) (hxy i)

/-- The spin at a site is a modular function of the configuration. -/
theorem spin_sup_add_spin_inf {ι : Type*} (x y : ι → Bool) (i : ι) :
    spin (x ⊔ y) i + spin (x ⊓ y) i = spin x i + spin y i := by
  have key (a b : Bool) : ((if a ⊔ b then -1 else 1 : ℝ) + if a ⊓ b then -1 else 1) =
      (if a then -1 else 1) + if b then -1 else 1 := by
    cases a <;> cases b <;> norm_num
  simpa only [spin_def, Pi.sup_apply, Pi.inf_apply] using key (x i) (y i)

/-- The product of the spins at two sites is a supermodular function of the configuration. -/
theorem spin_mul_spin_add_le {ι : Type*} (x y : ι → Bool) (i j : ι) :
    spin x i * spin x j + spin y i * spin y j ≤
      spin (x ⊔ y) i * spin (x ⊔ y) j + spin (x ⊓ y) i * spin (x ⊓ y) j := by
  have key (a b c d : Bool) :
      ((if a then -1 else 1 : ℝ) * if b then -1 else 1) + (if c then -1 else 1) *
        (if d then -1 else 1) ≤ (if a ⊔ c then -1 else 1) * (if b ⊔ d then -1 else 1) +
          (if a ⊓ c then -1 else 1) * if b ⊓ d then -1 else 1 := by
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num
  simpa only [spin_def, Pi.sup_apply, Pi.inf_apply] using key (x i) (x j) (y i) (y j)

/-- The all-plus configuration. -/
def plusConfig (d : ℕ) : IsingConfig d := ⟨fun _ ↦ false, Subshift.mem_top _⟩

theorem plusConfig_def (d : ℕ) : plusConfig d = ⟨fun _ ↦ false, Subshift.mem_top _⟩ :=
  (rfl)

@[simp]
theorem plusConfig_apply (d : ℕ) (i : Site d) : (plusConfig d).val i = false :=
  (rfl)

/-- The all-plus configuration is the least configuration. -/
theorem plusConfig_le {d : ℕ} (ω : IsingConfig d) : plusConfig d ≤ ω :=
  fun _ ↦ Bool.false_le _

/-! ### The potential -/

open Classical in
/-- The nearest-neighbour Ising potential at inverse temperature `β` and field `h`:
`-β σ_i σ_j` on nearest-neighbour pairs, `-h σ_i` on singletons. -/
noncomputable def isingPotential (d : ℕ) (β h : ℝ) : Potential (Site d) Bool where
  toFun B ω :=
    if ∃ i j : Site d, B = {i, j} ∧ ∑ k, |i k - j k| = 1 then -β * ∏ i ∈ B, spin ω i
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
      if ∃ i j : Site d, B = {i, j} ∧ ∑ k, |i k - j k| = 1 then -β * ∏ i ∈ B, spin ω i
      else if ∃ i : Site d, B = {i} then -h * ∏ i ∈ B, spin ω i else 0 :=
  (rfl)

/-- The energy of a nearest-neighbour pair is `-β σ_i σ_j`. -/
theorem isingPotential_pair {i j : Site d} (hij : ∑ k, |i k - j k| = 1) (ω : Site d → Bool) :
    isingPotential d β h {i, j} ω = -β * (spin ω i * spin ω j) := by
  have hne : i ≠ j := by
    rintro rfl
    simp at hij
  rw [isingPotential_apply, ite_eq_left ⟨i, j, rfl, hij⟩, prod_pair hne]

/-- The energy of a singleton is `-h σ_i`. -/
theorem isingPotential_singleton (i : Site d) (ω : Site d → Bool) :
    isingPotential d β h {i} ω = -h * spin ω i := by
  rw [isingPotential_apply, ite_eq_right, ite_eq_left ⟨i, rfl⟩, prod_singleton]
  rintro ⟨a, b, hab, hs⟩
  have ha : a ∈ ({i} : Finset (Site d)) := hab ▸ mem_insert_self a _
  have hb : b ∈ ({i} : Finset (Site d)) := hab ▸ mem_insert_of_mem (mem_singleton_self b)
  obtain rfl := mem_singleton.1 ha
  obtain rfl := mem_singleton.1 hb
  simp at hs

variable (d β h) in
/-- A finite set of sites is a nearest-neighbour pair or a singleton, or has energy `0`. -/
theorem exists_eq_pair_or_exists_eq_singleton_or_isingPotential_eq_zero (B : Finset (Site d)) :
    (∃ i j : Site d, B = {i, j} ∧ ∑ k, |i k - j k| = 1) ∨ (∃ i : Site d, B = {i}) ∨
      isingPotential d β h B = 0 := by
  by_cases h₁ : ∃ i j : Site d, B = {i, j} ∧ ∑ k, |i k - j k| = 1
  · exact Or.inl h₁
  by_cases h₂ : ∃ i : Site d, B = {i}
  · exact Or.inr (Or.inl h₂)
  · refine Or.inr (Or.inr (funext fun ω ↦ ?_))
    rw [isingPotential_apply, ite_eq_right h₁, ite_eq_right h₂, Pi.zero_apply]

/-- Two sites of a set of nonzero energy differ by at most `1` in every coordinate. -/
theorem abs_sub_le_one_of_isingPotential_ne_zero {B : Finset (Site d)}
    (hB : isingPotential d β h B ≠ 0) {x y : Site d} (hx : x ∈ B) (hy : y ∈ B) (k : Fin d) :
    |x k - y k| ≤ 1 := by
  rcases exists_eq_pair_or_exists_eq_singleton_or_isingPotential_eq_zero d β h B with
    ⟨a, b, rfl, hab⟩ | ⟨a, rfl⟩ | h₀
  · have hk : |a k - b k| ≤ 1 := hab ▸
      single_le_sum (f := fun k ↦ |a k - b k|) (fun _ _ ↦ abs_nonneg _) (mem_univ k)
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact hk | (rw [abs_sub_comm]; exact hk) | simp
  · obtain rfl := mem_singleton.1 hx
    obtain rfl := mem_singleton.1 hy
    simp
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
      ∫ x, f ⟨x, Subshift.mem_top x⟩ ∂(isingPotential d β h).gibbsDistribution Λ ω.val :=
  Potential.integral_gibbsKernel _ (isAbsSummable_isingPotential d β h) Λ ω
    fun x ↦ f ⟨x, Subshift.mem_top x⟩

variable (d β h) in
/-- The Gibbs probability measures of the Ising model: the probability measures that are Gibbs
for the specification of the Ising potential. -/
def IsIsingGibbs (μ : Measure (IsingConfig d)) : Prop :=
  IsProbabilityMeasure μ ∧ (Potential.gibbsSpecification (Multiplicative (Site d))
    (isAbsSummable_isingPotential d β h)).IsGibbs μ

/-- The Gibbs measures of the Ising model are the probability measures satisfying the integrated
DLR equations for the Ising kernels. -/
theorem isIsingGibbs_iff {μ : Measure (IsingConfig d)} :
    IsIsingGibbs d β h μ ↔ IsProbabilityMeasure μ ∧ ∀ (Λ : Finset (Site d))
      (A : Set (IsingConfig d)), MeasurableSet A → ∫⁻ ω, isingKernel d β h Λ ω A ∂μ = μ A := by
  simp only [IsIsingGibbs, Potential.isGibbs_gibbsSpecification_iff, isingKernel_def,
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
    (fun _ _ hab ↦ hf hab) fun _ _ hab ↦ hg hab

/-- **Monotonicity in the boundary condition.** For `β ≥ 0`, a boundary condition with more
plus spins (`η ≤ ω` in the order of `Bool`, where `false` is `+1`) gives larger expectations of
functions nondecreasing in the spins. -/
theorem isingKernel_mono_boundary (hβ : 0 ≤ β) (h : ℝ) (Λ : Finset (Site d))
    {η ω : IsingConfig d} (hηω : η ≤ ω) {f : IsingConfig d → ℝ} (hf : Antitone f) :
    ∫ x, f x ∂isingKernel d β h Λ ω ≤ ∫ x, f x ∂isingKernel d β h Λ η := by
  rw [integral_isingKernel, integral_isingKernel]
  exact Potential.integral_gibbsDistribution_mono_of_antitone
    (isAbsSummable_isingPotential d β h) (isSubmodular_isingPotential d hβ h) Λ hηω
    fun _ _ hab ↦ hf hab

/-- **The plus boundary condition is antitone in the volume.** For `β ≥ 0` and `Λ₁ ⊆ Λ₂`, the
expectation of a function nondecreasing in the spins under the plus kernel of `Λ₂` is at most
that under the plus kernel of `Λ₁`. -/
theorem isingKernel_plus_antitone (hβ : 0 ≤ β) (h : ℝ) {Λ₁ Λ₂ : Finset (Site d)}
    (hΛ : Λ₁ ⊆ Λ₂) {f : IsingConfig d → ℝ} (hf : Antitone f) :
    ∫ x, f x ∂isingKernel d β h Λ₂ (plusConfig d) ≤
      ∫ x, f x ∂isingKernel d β h Λ₁ (plusConfig d) := by
  have hΦ := isAbsSummable_isingPotential d β h
  have hf' : Antitone fun x : Site d → Bool ↦ f ⟨x, Subshift.mem_top x⟩ := fun _ _ hab ↦ hf hab
  rw [integral_isingKernel, integral_isingKernel,
    ← Potential.integral_gibbsDistribution_gibbsDistribution hΦ hΛ]
  refine (integral_mono (Potential.integrable_gibbsDistribution _ _ _ _) (integrable_const _)
    fun y ↦ Potential.integral_gibbsDistribution_mono_of_antitone hΦ
      (isSubmodular_isingPotential d hβ h) Λ₁ (fun _ ↦ Bool.false_le _) hf').trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]
  rfl

end TauCeti
