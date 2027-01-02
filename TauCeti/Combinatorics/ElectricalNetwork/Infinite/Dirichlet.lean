/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
public import TauCeti.Combinatorics.ElectricalNetwork.Energy
public import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Indicator

/-!
# Dirichlet's principle on infinite networks

Wiring the complement of a finite set `S` to a single vertex turns a support constraint
into a zero boundary condition. Enlarging `S` relaxes the constraint.

## Main definitions

* `TauCeti.ElectricalNetwork.potentialEnergy` is the `ℝ≥0∞`-valued Dirichlet energy of a
  potential on a possibly infinite network. On finite vertex types it agrees with
  `dirichletEnergy` after applying `ENNReal.ofReal`, by
  `TauCeti.ElectricalNetwork.potentialEnergy_eq_ofReal_dirichletEnergy`.

## Main results

* `TauCeti.ElectricalNetwork.potentialEnergy_eq_zero_iff`: energy vanishes exactly
  when the potential agrees at both ends of every edge.
* `TauCeti.ElectricalNetwork.potentialEnergy_le_of_cond_le`: increasing conductances
  increases energy weakly.
* `TauCeti.ElectricalNetwork.lowerSemicontinuous_potentialEnergy`: energy is a lower
  semicontinuous function of the potential, for the topology of pointwise convergence.
* `TauCeti.ElectricalNetwork.potentialEnergy_le_of_tendsto`: if potentials converge pointwise
  along a filter and frequently have energy at most `E`, the limit has energy at most `E`.
* `TauCeti.ElectricalNetwork.potentialEnergy_eq_wired`: wiring preserves the energy of a potential
  with a constant value `c` outside `S` when the wired vertex is held at `c`, if the conductances
  are summable at each vertex where the potential is not `c`. No connectivity is required.
* `TauCeti.ElectricalNetwork.isLeast_potentialEnergy`: if the conductances at each vertex of `S` are
  summable, the wired graph is preconnected and the source lies in `S`, the reciprocal wired
  resistance is the least energy of a potential supported in `S` and equal to one at
  the source.
* `TauCeti.ElectricalNetwork.inv_resistanceToInfty`: on a preconnected network with infinitely many
  vertices and finite weights (the conductances at every vertex are summable), for instance a
  locally finite one, the reciprocal of the resistance to infinity is the infimum of the energies of
  the finitely supported potentials equal to one at the source.

See R. Lyons and Y. Peres, *Probability on Trees and Networks* (2016), §2.2 and
Exercise 2.93. For prior formulations compare google-deepmind/formal-papers
at `6fbdced1`, `PaperLib/Probability/RandomWalk/Infinite.lean` (the infimum as the
definition of conductance) and `NashWilliams.lean` (finite support constraint).
These are statement references only. Here we start from wired resistances.
-/

public section

open scoped ENNReal Topology
open Filter Function

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-- Dirichlet energy of a potential on an arbitrary network, possibly infinite.
The factor of two accounts for both orientations of each edge. -/
noncomputable def potentialEnergy (f : V → ℝ) : ℝ≥0∞ :=
  (∑' x, ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)) / 2

/-- The ordered-pair formula for potential energy. -/
theorem potentialEnergy_def (f : V → ℝ) :
    N.potentialEnergy f = (∑' x, ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)) / 2 :=
  (rfl)

/-- A constant potential has zero energy. -/
@[simp]
theorem potentialEnergy_const (c : ℝ) : N.potentialEnergy (fun _ => c) = 0 := by
  simp [potentialEnergy_def]

/-- The zero potential has zero energy. -/
@[simp]
theorem potentialEnergy_zero : N.potentialEnergy 0 = 0 :=
  N.potentialEnergy_const 0

/-- Scaling a potential scales its energy by the square of the scalar. -/
@[simp]
theorem potentialEnergy_smul (c : ℝ) (f : V → ℝ) :
    N.potentialEnergy (c • f) = ENNReal.ofReal (c ^ 2) * N.potentialEnergy f := by
  simp only [potentialEnergy_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow,
    mul_left_comm (N.cond _ _) (c ^ 2), ENNReal.ofReal_mul (sq_nonneg c),
    ENNReal.tsum_mul_left, mul_div_assoc]

/-- Adding a constant to a potential preserves its energy. -/
@[simp]
theorem potentialEnergy_add_const (f : V → ℝ) (c : ℝ) :
    N.potentialEnergy (fun x => f x + c) = N.potentialEnergy f := by
  simp [potentialEnergy_def]

/-- Increasing conductances cannot decrease the energy of a fixed potential. -/
theorem potentialEnergy_le_of_cond_le {N N' : ElectricalNetwork V}
    (h : ∀ x y, N.cond x y ≤ N'.cond x y) (f : V → ℝ) :
    N.potentialEnergy f ≤ N'.potentialEnergy f := by
  simp only [potentialEnergy_def]
  gcongr with x y
  exact h x y

/-- Energy vanishes exactly when the potential agrees at both ends of every edge. -/
theorem potentialEnergy_eq_zero_iff {f : V → ℝ} :
    N.potentialEnergy f = 0 ↔ ∀ x y, N.graph.Adj x y → f x = f y := by
  simp only [potentialEnergy_def, ENNReal.div_eq_zero_iff, ENNReal.ofNat_ne_top, or_false,
    tsum_eq_zero_iff, ENNReal.ofReal_eq_zero]
  constructor
  · intro h x y hxy
    by_contra hne
    exact (h x y).not_gt
      (mul_pos (N.cond_pos_of_adj hxy) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
  · intro h x y
    by_cases he : f x = f y
    · simp [he]
    rw [N.cond_eq_zero_of_not_adj (fun e => he (congrArg f e)) (mt (h x y) he), zero_mul]

/-- The energy is a lower semicontinuous function of the potential, for the topology of pointwise
convergence. -/
theorem lowerSemicontinuous_potentialEnergy : LowerSemicontinuous N.potentialEnergy := by
  have hsum : LowerSemicontinuous fun f : V → ℝ =>
      ∑' x, ∑' y, ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2) :=
    lowerSemicontinuous_tsum fun x => lowerSemicontinuous_tsum fun y =>
      (ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous
  rw [funext N.potentialEnergy_def]
  exact (ENNReal.continuous_div_const 2 two_ne_zero).comp_lowerSemicontinuous hsum
    fun _ _ h => ENNReal.div_le_div_right h 2

/-- If potentials `f i` converge pointwise to `g` along a filter, and frequently have energy at
most `E`, then `g` has energy at most `E`. -/
theorem potentialEnergy_le_of_tendsto {ι : Type*} {l : Filter ι} {f : ι → V → ℝ}
    {g : V → ℝ}
    (hfg : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) {E : ℝ≥0∞}
    (hE : ∃ᶠ i in l, N.potentialEnergy (f i) ≤ E) : N.potentialEnergy g ≤ E :=
  (N.lowerSemicontinuous_potentialEnergy.isClosed_preimage E).mem_of_frequently_of_tendsto
    (f := f) (x := g) hE (tendsto_pi_nhds.2 hfg)

/-- On a finite network the two notions of Dirichlet energy agree. -/
theorem potentialEnergy_eq_ofReal_dirichletEnergy [Fintype V] (f : V → ℝ) :
    N.potentialEnergy f = ENNReal.ofReal (N.dirichletEnergy f) := by
  have hn (x y : V) := mul_nonneg (N.nonneg x y) (sq_nonneg (f x - f y))
  rw [potentialEnergy_def, dirichletEnergy_def, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => hn x y]
  simp only [tsum_fintype, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => hn _ _]

variable {N} {S : Finset V}

/-- Let the potential `f` on the vertices of `N` take the value `g none` at every vertex outside
`S`, and agree with the potential `g` on `S`. If the conductances in `N` are summable at every
vertex of `S` where `f` is not `g none`, then the energy of `f` in `N` is that of `g` in
`N.wired S`. No connectivity assumption is needed. -/
theorem potentialEnergy_eq_wired {f : V → ℝ} {g : Option S → ℝ} (hg : ∀ x : S, g (some x) = f x)
    (hf : ∀ x ∉ S, f x = g none) (hsum : ∀ x : S, f x ≠ g none → Summable (N.cond x)) :
    N.potentialEnergy f = ENNReal.ofReal ((N.wired S).dirichletEnergy g) := by
  let E (x y : V) := ENNReal.ofReal (N.cond x y * (f x - f y) ^ 2)
  let W (u v : Option S) := ENNReal.ofReal ((N.wired S).cond u v * (g u - g v) ^ 2)
  have hz (y : ↥((↑S : Set V)ᶜ)) : f y = g none := hf y y.property
  have hin (x y : S) : E x y = W (some x) (some y) := by
    simp only [E, W, hg, wired_cond_some_some]
  have hcross (x : S) : ∑' y : ↥((↑S : Set V)ᶜ), E x y = W (some x) none := by
    by_cases hx : f x = g none
    · simp [E, W, hg, hz, hx]
    simp only [E, W, hg, hz, ENNReal.ofReal_mul (N.nonneg _ _),
      ENNReal.ofReal_mul ((N.wired S).nonneg _ _), ENNReal.tsum_mul_right,
      ofReal_wired_cond_some_none x (hsum x hx)]
  have hout (x y : ↥((↑S : Set V)ᶜ)) : E x y = 0 := by simp [E, hz]
  have hnone : W none none = 0 := by simp [W]
  have hflip (x : S) : W none (some x) = W (some x) none := by
    unfold W
    rw [(N.wired S).symm none (some x), sub_sq_comm]
  -- In both energies the edges between `S` and the other vertices count twice.
  have hE : ∑' x, ∑' y, E x y = ∑' x : S, (∑' y : S, E x y + 2 • ∑' y : ↥((↑S : Set V)ᶜ), E x y) +
      ∑' x : ↥((↑S : Set V)ᶜ), ∑' y : ↥((↑S : Set V)ᶜ), E x y :=
    tsum_tsum_eq_add_of_symm fun x _ y _ => by
      unfold E
      rw [N.symm x y, sub_sq_comm]
  have hW : ∑' u, ∑' v, W u v = ∑ x : S, (∑ y : S, W (some x) (some y) + 2 • W (some x) none) := by
    simp only [tsum_fintype, Fintype.sum_option, hnone, hflip, zero_add, Finset.sum_add_distrib,
      two_nsmul]
    ring
  rw [← potentialEnergy_eq_ofReal_dirichletEnergy, potentialEnergy_def, potentialEnergy_def]
  refine congrArg (· / 2) (hE.trans (Eq.trans ?_ hW.symm))
  simp only [hin, hcross, hout, tsum_zero, add_zero, tsum_fintype]

/-- If the conductances at every vertex of `S` are summable and the graph of `N.wired S` is
preconnected, the reciprocal wired resistance is the minimum energy of a potential supported in `S`
and equal to one at the source `a ∈ S`. -/
theorem isLeast_potentialEnergy (hsum : ∀ x : S, Summable (N.cond x))
    (hc : (N.wired S).graph.Preconnected) {a : V} (ha : a ∈ S) :
    IsLeast (N.potentialEnergy '' {f | f a = 1 ∧ support f ⊆ ↑S})
      (ENNReal.ofReal (N.wiredResistance S a))⁻¹ := by
  classical
  have hne : some (⟨a, ha⟩ : S) ≠ none := Option.some_ne_none _
  have hmin := (N.wired S).isLeast_dirichletEnergy hc hne
  rw [wiredResistance_of_mem _ ha, ← ENNReal.ofReal_inv_of_pos
    ((N.wired S).effResistance_pos hc hne)]
  constructor
  · obtain ⟨g, ⟨hga, h0⟩, he⟩ := hmin.1
    let f (x : V) := if hx : x ∈ S then g (some ⟨x, hx⟩) else 0
    have hs : support f ⊆ ↑S := by
      intro x hx
      by_contra h
      exact hx (dite_eq_right h)
    refine ⟨f, ⟨by simpa only [f, dite_eq_left ha] using hga, hs⟩, ?_⟩
    rw [potentialEnergy_eq_wired (f := f) (g := g) (fun x => by simp [f])
      (fun x hx => by simp [f, hx, h0]) fun x _ => hsum x, he]
  · rintro _ ⟨f, ⟨ha', hs⟩, rfl⟩
    let g : Option S → ℝ := fun y => Option.elim y 0 (fun x => f x)
    rw [potentialEnergy_eq_wired (f := f) (g := g) (fun _ => rfl)
      (fun x hx => notMem_support.1 (mt (@hs x) hx)) fun x _ => hsum x]
    exact ENNReal.ofReal_le_ofReal (hmin.2 ⟨g, ⟨ha', rfl⟩, rfl⟩)

/-- Dirichlet's principle at infinity (Lyons–Peres, Exercise 2.93). On a preconnected network with
finite weights and infinitely many vertices, the reciprocal resistance is the infimum of energies of
finitely supported potentials taking value one at the source. In particular this infimum vanishes
for infinite resistance. -/
theorem inv_resistanceToInfty [Infinite V] (hsum : ∀ x, Summable (N.cond x))
    (hc : N.graph.Preconnected) (a : V) :
    (N.resistanceToInfty a)⁻¹ =
      ⨅ (f : V → ℝ) (_ : f a = 1) (_ : (support f).Finite), N.potentialEnergy f := by
  have hleast (S : Finset V) (ha : a ∈ S) := isLeast_potentialEnergy (fun x => hsum x)
    (connected_wired hc (fun x => hsum x) S.exists_notMem).preconnected ha
  rw [resistanceToInfty_def, ENNReal.inv_iSup]
  apply le_antisymm
  · refine le_iInf fun f => le_iInf fun ha => le_iInf fun hs => ?_
    have hm : a ∈ support f := by simp [ha]
    exact (iInf_le _ hs.toFinset).trans ((hleast _ (hs.mem_toFinset.mpr hm)).2
      ⟨f, ⟨ha, hs.coe_toFinset.ge⟩, rfl⟩)
  · refine le_iInf fun S => ?_
    by_cases ha : a ∈ S
    · obtain ⟨f, ⟨hfa, hs⟩, he⟩ := (hleast S ha).1
      exact iInf_le_of_le f (iInf_le_of_le hfa
        (iInf_le_of_le (S.finite_toSet.subset hs) he.le))
    · simp [ha]

end TauCeti.ElectricalNetwork
