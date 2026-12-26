/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.Lattice.Dual
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import TauCeti.Analysis.Normed.Module.Dual.Goldstine

/-!
# Domination in Lotz's criterion

Two domination conditions on a family of positive operators exclude a weak-star null sequence
of disjoint positive functionals with simultaneous norming vectors on each finite set. The
disjoint-vector selection principle is the other input to this part of Lotz's argument.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Theorem 2.34.
* P. van den Bosch, *GrothendieckMarcinkiewicz*, `GM.lotz_core` (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Lattice/Lotz.lean>
-/

public section

open Filter Topology Finset

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [Lattice E] [NormedSpace ℝ E]

/-- Two positive continuous functionals have zero Riesz–Kantorovich infimum if their values
on complementary positive parts of each positive vector have arbitrarily small sum. -/
def PositiveFunctionalDisjoint (f g : E →P[ℝ] ℝ) : Prop :=
  ∀ u : E, 0 ≤ u → ∀ ε > 0, ∃ x ∈ Set.Icc (0 : E) u, f x + g (u - x) < ε

/-- The Riesz–Kantorovich infimum formula at a positive vector. -/
noncomputable def positiveFunctionalInfValue (f g : E →P[ℝ] ℝ) (u : E) : ℝ :=
  sInf ((fun x ↦ f x + g (u - x)) '' Set.Icc (0 : E) u)

/-- Disjointness is equivalent to the vanishing of the Riesz–Kantorovich infimum formula. -/
theorem PositiveFunctionalDisjoint.iff_infValue_eq_zero [IsOrderedAddMonoid E] {f g : E →P[ℝ] ℝ} :
    PositiveFunctionalDisjoint f g ↔ ∀ u, 0 ≤ u → positiveFunctionalInfValue f g u = 0 := by
  have hn {u : E} (hu : 0 ≤ u) :
      ((fun x ↦ f x + g (u - x)) '' Set.Icc (0 : E) u).Nonempty :=
    ⟨_, 0, ⟨le_rfl, hu⟩, rfl⟩
  have hnonneg {u : E} : ∀ a ∈ (fun x ↦ f x + g (u - x)) '' Set.Icc (0 : E) u, 0 ≤ a := by
    rintro _ ⟨x, hx, rfl⟩
    exact add_nonneg (f.map_nonneg hx.1) (g.map_nonneg (sub_nonneg.2 hx.2))
  rw [PositiveFunctionalDisjoint]
  constructor
  · intro h u hu
    rw [positiveFunctionalInfValue]
    refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) (le_csInf (hn hu) hnonneg)
    obtain ⟨x, hx, hlt⟩ := h u hu _ hpos
    exact hlt.not_ge (csInf_le ⟨0, hnonneg⟩ ⟨x, hx, rfl⟩)
  · intro h u hu ε hε
    by_contra! hbad
    have hle : ε ≤ positiveFunctionalInfValue f g u := by
      rw [positiveFunctionalInfValue]
      refine le_csInf (hn hu) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hbad x hx
    rw [h u hu] at hle
    exact hε.not_ge hle

/-- When the adjoint of a positive operator preserves the Riesz–Kantorovich infimum formula,
precomposition by that operator preserves disjointness. -/
theorem PositiveFunctionalDisjoint.comp_of_preserves_infValue [IsOrderedAddMonoid E]
    {T : E →P[ℝ] E}
    (hT : ∀ (f g : E →P[ℝ] ℝ) (u : E), 0 ≤ u →
      positiveFunctionalInfValue (f.comp T) (g.comp T) u = positiveFunctionalInfValue f g (T u))
    {f g : E →P[ℝ] ℝ} (h : PositiveFunctionalDisjoint f g) :
    PositiveFunctionalDisjoint (f.comp T) (g.comp T) :=
  iff_infValue_eq_zero.2 fun u hu ↦
    (hT f g u hu).trans (iff_infValue_eq_zero.1 h (T u) (T.map_nonneg hu))

/-- A positive operator with a positive inverse preserves functional disjointness
under precomposition. -/
theorem PositiveFunctionalDisjoint.comp_of_inverse
    {T S : E →P[ℝ] E} (hST : Function.LeftInverse S T) (hTS : Function.LeftInverse T S)
    {f g : E →P[ℝ] ℝ} (h : PositiveFunctionalDisjoint f g) :
    PositiveFunctionalDisjoint (f.comp T) (g.comp T) := by
  intro u hu ε hε
  obtain ⟨y, hy, hlt⟩ := h (T u) (T.map_nonneg hu) ε hε
  refine ⟨S y, ⟨S.map_nonneg hy.1, ?_⟩, ?_⟩
  · rw [← hST u]
    exact S.monotone hy.2
  · simpa only [PositiveContinuousLinearMap.comp_apply, map_sub, hTS y] using
      (show f y + g (T u - y) < ε from hlt)

/-- At each finite size, the sequence contains that many mutually disjoint members. -/
def PositiveFunctionalDisjoint.FinitelyMany (f : ℕ → E →P[ℝ] ℝ) : Prop :=
  ∀ N : ℕ, ∃ s : Finset ℕ, s.card = N ∧ Set.Pairwise (s : Set ℕ)
    (fun i j ↦ PositiveFunctionalDisjoint (f i) (f j))

/-- The domination hypotheses in Lotz's argument rule out uniform finite norming vectors
for a weak-star null sequence of pairwise disjoint positive functionals. -/
private theorem false_of_lotz_domination [IsOrderedAddMonoid E]
    (select : ∀ (f : ℕ → E →P[ℝ] ℝ) (u₀ : E) (δ : ℝ), 0 < δ → 0 ≤ u₀ →
      PositiveFunctionalDisjoint.FinitelyMany f → (∀ n, δ ≤ f n u₀) →
      ∃ (ν : ℕ → ℕ) (v : ℕ → E) (ε : ℝ), 0 < ε ∧ StrictMono ν ∧
        (∀ m, v m ∈ Set.Icc (0 : E) u₀) ∧ Pairwise (fun i j ↦ v i ⊓ v j = 0) ∧
        ∀ m, ε ≤ f (ν m) (v m))
    (G : Set (E →P[ℝ] E))
    (hG : ∀ T ∈ G, ∀ (f g : E →P[ℝ] ℝ) (u : E), 0 ≤ u →
      positiveFunctionalInfValue (f.comp T) (g.comp T) u = positiveFunctionalInfValue f g (T u))
    (u₀ : E) (hu₀ : 0 ≤ u₀)
    (h₁ : ∀ u : E, ‖u‖ ≤ 1 → ∃ T ∈ G, |u| ≤ T u₀)
    (h₂ : ∀ (u : ℕ → E) (T : ℕ → E →P[ℝ] E),
      (∀ n, u n ∈ Set.Icc (0 : E) u₀) → Pairwise (fun i j ↦ u i ⊓ u j = 0) →
      (∀ n, T n ∈ G) → ∃ v, ∀ n, T n (u n) ≤ v)
    (g : ℕ → E →P[ℝ] ℝ) (hgdis : Pairwise fun i j ↦ PositiveFunctionalDisjoint (g i) (g j))
    (hgw : ∀ x, Tendsto (fun k ↦ g k x) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ A : Finset ℕ, ∃ x : E, ‖x‖ ≤ 1 ∧ ∀ n ∈ A, δ < g n x) : False := by
  let B (N : ℕ) := Ico (N ^ 2) ((N + 1) ^ 2)
  choose x hxnorm hx using fun N ↦ hnorm (B N)
  choose S hSG hS using fun N ↦ h₁ (x N) (hxnorm N)
  have hmem (n : ℕ) : n ∈ B (Nat.sqrt n) := by
    exact mem_Ico.2 ⟨Nat.sqrt_le' n, Nat.lt_succ_sqrt' n⟩
  have hsqrt {N n : ℕ} (hn : n ∈ B N) : Nat.sqrt n = N :=
    (Nat.eq_sqrt'.2 (mem_Ico.1 hn)).symm
  let T (n : ℕ) := S (Nat.sqrt n)
  let f (n : ℕ) := (g n).comp (T n)
  have hfu (n : ℕ) : δ ≤ f n u₀ :=
    (hx (Nat.sqrt n) n (hmem n)).le.trans <|
      (g n).monotone ((le_abs_self _).trans (hS _))
  have hfin : PositiveFunctionalDisjoint.FinitelyMany f := by
    intro N
    have hc : N ≤ (B N).card := by
      simp only [B, Nat.card_Ico]
      have h := Nat.pow_le_pow_left (Nat.le_succ N) 2
      zify [h]
      nlinarith
    obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq hc
    refine ⟨s, hcard, fun i hi j hj hij ↦ ?_⟩
    have hi' := hsqrt (hs hi)
    have hj' := hsqrt (hs hj)
    simpa only [f, T, hi', hj'] using
      (hgdis hij).comp_of_preserves_infValue (hG (S N) (hSG N))
  obtain ⟨ν, v, ε, hε, hν, hv, hvdis, hlarge⟩ := select f u₀ δ hδ hu₀ hfin hfu
  obtain ⟨w, hw⟩ := h₂ v (fun m ↦ T (ν m)) hv hvdis (fun m ↦ hSG _)
  have hwlower (m : ℕ) : ε ≤ g (ν m) w :=
    (hlarge m).trans ((g (ν m)).monotone (hw m))
  have hto := (hgw w).comp hν.tendsto_atTop
  obtain ⟨m, hm⟩ := (hto.eventually (gt_mem_nhds hε)).exists
  exact hm.not_ge (hwlower m)

omit [Lattice E] in
/-- A uniform positive bidual lower bound gives simultaneous norming vectors on each
finite collection of functionals. -/
theorem exists_unitBall_uniform_lt_of_le_bidual_apply
    (f : ℕ → StrongDual ℝ E) (Φ : StrongDual ℝ (StrongDual ℝ E)) {ε : ℝ} (hε : 0 < ε)
    (hΦ : ∀ n, ε ≤ Φ (f n)) :
    ∃ δ > 0, ∀ A : Finset ℕ, ∃ x : E, ‖x‖ ≤ 1 ∧ ∀ n ∈ A, δ < f n x := by
  let c : ℝ := (‖Φ‖ + 1)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let Ψ := c • Φ
  have hΨ : ‖Ψ‖ ≤ 1 := by
    calc ‖Ψ‖ ≤ ‖c‖ * ‖Φ‖ := ContinuousLinearMap.opNorm_smul_le c Φ
      _ = c * ‖Φ‖ := by rw [Real.norm_of_nonneg hc.le]
      _ ≤ c * (‖Φ‖ + 1) := by gcongr; exact le_add_of_nonneg_right zero_le_one
      _ = 1 := inv_mul_cancel₀ (by positivity : 0 < ‖Φ‖ + 1).ne'
  have hpos : 0 < c * ε / 2 := half_pos (mul_pos hc hε)
  refine ⟨c * ε / 2, hpos, fun A ↦ ?_⟩
  let S (i : A) := f i
  let z (i : A) := Ψ (S i)
  have hz (i : A) (L : StrongDual ℝ ℝ) : Ψ (L.comp (S i)) = L (z i) := by
    have hL (r : ℝ) : L r = r * L 1 := by
      calc L r = L (r • (1 : ℝ)) := by simp
        _ = r * L 1 := by rw [map_smul, smul_eq_mul]
    have hcomp : L.comp (S i) = L 1 • S i := by
      ext x
      rw [ContinuousLinearMap.comp_apply, smul_apply, hL (S i x), smul_eq_mul, mul_comm]
    rw [hcomp, map_smul, smul_eq_mul, hL (z i), mul_comm]
  obtain ⟨x, hx, hAx⟩ := Ψ.exists_norm_le_and_forall_norm_sub_lt S z hz hΨ hpos
  refine ⟨x, hx, fun n hn ↦ ?_⟩
  have hcl := hAx ⟨n, hn⟩
  have hlarge : c * ε ≤ z ⟨n, hn⟩ := mul_le_mul_of_nonneg_left (hΦ n) hc.le
  rw [Real.norm_eq_abs, abs_lt] at hcl
  have hneg := hcl.1
  change -(c * ε / 2) < f n x - z ⟨n, hn⟩ at hneg
  linarith

/-- The domination hypotheses force a weak-star null sequence of pairwise disjoint positive
functionals to converge weakly to zero whenever disjoint test vectors can be selected. -/
theorem tendsto_bidual_apply_of_lotz_domination {F : Type*}
    [NormedAddCommGroup F] [Lattice F] [NormedSpace ℝ F] [IsOrderedAddMonoid F]
    [HasSolidNorm F]
    (select : ∀ (f : ℕ → F →P[ℝ] ℝ) (u₀ : F) (δ : ℝ), 0 < δ → 0 ≤ u₀ →
      PositiveFunctionalDisjoint.FinitelyMany f → (∀ n, δ ≤ f n u₀) →
      ∃ (ν : ℕ → ℕ) (v : ℕ → F) (ε : ℝ), 0 < ε ∧ StrictMono ν ∧
        (∀ m, v m ∈ Set.Icc (0 : F) u₀) ∧ Pairwise (fun i j ↦ v i ⊓ v j = 0) ∧
        ∀ m, ε ≤ f (ν m) (v m))
    (G : Set (F →P[ℝ] F))
    (hG : ∀ T ∈ G, ∀ (f g : F →P[ℝ] ℝ) (u : F), 0 ≤ u →
      positiveFunctionalInfValue (f.comp T) (g.comp T) u = positiveFunctionalInfValue f g (T u))
    (u₀ : F) (hu₀ : 0 ≤ u₀)
    (h₁ : ∀ u : F, ‖u‖ ≤ 1 → ∃ T ∈ G, |u| ≤ T u₀)
    (h₂ : ∀ (u : ℕ → F) (T : ℕ → F →P[ℝ] F),
      (∀ n, u n ∈ Set.Icc (0 : F) u₀) → Pairwise (fun i j ↦ u i ⊓ u j = 0) →
      (∀ n, T n ∈ G) → ∃ v, ∀ n, T n (u n) ≤ v)
    (g : ℕ → F →P[ℝ] ℝ)
    (hgdis : Pairwise fun i j ↦
      LatticeDual.toStrongDual.symm (g i).toContinuousLinearMap ⊓
        LatticeDual.toStrongDual.symm (g j).toContinuousLinearMap = 0)
    (hgw : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 0))
    (Φ : StrongDual ℝ (StrongDual ℝ F)) :
    Tendsto (fun n ↦ Φ (g n).toContinuousLinearMap) atTop (𝓝 0) := by
  have hdis : Pairwise fun i j ↦ PositiveFunctionalDisjoint (g i) (g j) := by
    intro i j hij
    refine PositiveFunctionalDisjoint.iff_infValue_eq_zero.2 fun u hu ↦ ?_
    have h := LatticeDual.inf_apply_of_nonneg
      (LatticeDual.toStrongDual.symm (g i).toContinuousLinearMap)
      (LatticeDual.toStrongDual.symm (g j).toContinuousLinearMap) hu
    rw [hgdis hij, LatticeDual.zero_apply] at h
    simpa only [positiveFunctionalInfValue, LatticeDual.toStrongDual_symm_apply,
      PositiveContinuousLinearMap.coe_toContinuousLinearMap] using h.symm
  by_contra hn
  rw [Metric.tendsto_atTop] at hn
  push Not at hn
  obtain ⟨ε, hε, hfreq⟩ := hn
  have hfr : ∃ᶠ n in atTop, ε ≤ Φ (g n).toContinuousLinearMap ∨
      Φ (g n).toContinuousLinearMap ≤ -ε := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hnN, hdist⟩ := hfreq N
    refine ⟨n, hnN, ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist
    rcases le_abs'.1 hdist with h | h
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨Ψ, φ, hφ, hΨ⟩ : ∃ Ψ : StrongDual ℝ (StrongDual ℝ F), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ ∀ k, ε ≤ Ψ (g (φ k)).toContinuousLinearMap := by
    rcases frequently_or_distrib.1 hfr with h | h
    · obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop h
      exact ⟨Φ, φ, hφ, hφ'⟩
    · obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop h
      exact ⟨-Φ, φ, hφ, fun k ↦ by
        simpa only [neg_apply, le_neg] using hφ' k⟩
  obtain ⟨δ, hδ, hnorm⟩ := exists_unitBall_uniform_lt_of_le_bidual_apply _ Ψ hε hΨ
  exact false_of_lotz_domination select G hG u₀ hu₀ h₁ h₂ (g ∘ φ)
    (fun _ _ hij ↦ hdis (hφ.injective.ne hij)) (fun x ↦ (hgw x).comp hφ.tendsto_atTop)
    hδ hnorm

end TauCeti
