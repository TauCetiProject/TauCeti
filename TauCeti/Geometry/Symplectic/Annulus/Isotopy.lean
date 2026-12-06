/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Geometry.Symplectic.Annulus.TwistFactorization
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Symplectic.Annulus.Block.AreaPreserving
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Data.ZMod.Two
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Two fixed points of the time-one map of an area-preserving isotopy of the annulus

Let `t ↦ φ_t`, `t ∈ [0, 1]`, be an isotopy of the closed annulus `(ℝ / ℤ) × [0, 1]` from the
identity, through `C³` diffeomorphisms preserving the area form `dx ∧ dy` and each boundary
circle, read on the strip `ℝ × [0, 1]` through lifts commuting with the deck translation
`(x, y) ↦ (x + 1, y)`. Suppose that its time-one map displaces the two boundary circles strictly in
opposite directions: `X(x, 0) < x` and `X(x, 1) > x` for the first component `X` of `φ_1`. Then
`φ_1` has two fixed points in the half-open fundamental domain `[0, 1) × (0, 1)` of the interior
of the annulus (`TauCeti.exists_ne_fixedPoints_of_isotopy`), which are therefore distinct points
of the annulus. This is the Poincaré–Birkhoff theorem for maps given together with an
area-preserving isotopy to the identity.

The proof is the generating-function argument of Conley and Zehnder, assembled from two pieces.

* *Factorization.* For the twist `c = 1` and a fine enough uniform partition `t_j = j / K` of
  `[0, 1]`, the time-one map is the composite of the `2 K` factors of the twist chain
  (`TauCeti.stripTwistChain`, `TauCeti.stripTwistChain_orbit_two_mul_self`): alternately the
  negative twist maps `N_j = R_1⁻¹ ∘ φ_(t_(j+1)) ∘ φ_(t_j)⁻¹` and the shear
  `R_1(x, y) = (x + y, y)`. The derivative signs of the factors `N_j` come from the joint
  continuity of the derivatives of the isotopy
  (`TauCeti.exists_pos_forall_lt_fderiv_stripShear_symm_comp_div_apply_fst_pos_and_neg`).
* *The chain theorem.* A chain of area-preserving twist maps of the strip displacing the boundary
  lines in opposite directions has two periodic chains with distinct interior annulus points
  (`TauCeti.exists_periodic_prodMap_coe_ne_and_snd_mem_Ioo_of_det_eq_one`). A periodic chain of
  the twist chain starts at a fixed point of `φ_1`.

The chain theorem asks for its hypotheses on an open collar `ℝ × J'` of the strip, while the
factorization gives the negative twist of `N_j` on the closed strip only. Being `C³` and twisting
negatively are open conditions invariant under the deck translation, so they hold on an open set
containing the strip and invariant under the integer translations, and such a set contains a band
`ℝ × J'` (`IsCompact.exists_univ_prod_thickening_subset_open`). Along each boundary line the
factors preserve the line, so the broken orbit with all momenta `0`, or all momenta `1`, is the
orbit of the time-one map, and its closing defect is the boundary displacement of `φ_1`.

The isotopy is the hypothesis here: the maps `φ_t` are homeomorphisms of the plane which are `C³`
with `C³` inverses on a collar `ℝ × J` of the strip and commute with the deck translation there,
whose derivatives are jointly continuous in `(t, p)` over the closed strip. No twist condition in
the interior and no nondegeneracy of the fixed points is assumed.

## Main results

* `TauCeti.exists_ne_fixedPoints_of_isotopy`: the time-one map of an area-preserving isotopy of the
  annulus from the identity, displacing the boundary circles strictly in opposite directions, has
  two fixed points in `[0, 1) × (0, 1)`.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
* P. Le Calvez and J. Wang, *Some remarks on the Poincaré–Birkhoff theorem*, Proc. Amer. Math.
  Soc. 138 (2010), 703–715.
-/

public section

open Set Filter Function
open scoped Topology

namespace TauCeti

variable {J : Set ℝ}

/-! ### The factors of the twist chain on a collar -/

variable {φ : ℝ → ℝ × ℝ ≃ₜ ℝ × ℝ} {K : ℕ}

/-- The set of points of an open set `A` where a map `C¹` on `A` twists negatively,
`∂_y X < 0`, is open. -/
private theorem isOpen_setOf_fderiv_lt_zero {f : ℝ × ℝ → ℝ × ℝ} {A : Set (ℝ × ℝ)} (hA : IsOpen A)
    (hf : ∀ q ∈ A, ContDiffAt ℝ 1 f q) :
    IsOpen {q | q ∈ A ∧ (fderiv ℝ f q (0, 1)).1 < 0} := by
  have hcont : ContinuousOn (fderiv ℝ f) A :=
    ContDiffOn.continuousOn_fderiv_of_isOpen (fun q hq ↦ (hf q hq).contDiffWithinAt) hA le_rfl
  exact hcont.isOpen_inter_preimage hA (isOpen_lt
    (continuous_fst.comp ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))).continuous))
    continuous_const)

section Collar

variable (hJ : IsOpen J)
  (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ 3 (φ t) q)
  (hφs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ 3 (φ t).symm q)
  (hdeck : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Prod.snd ⁻¹' J, φ t (q + (1, 0)) = φ t q + (1, 0))
include hJ hφ hφs hdeck

/-- On the open set of the points `q` of `ℝ × J` with `φ_(t_j)⁻¹ q` in `ℝ × J`, which is invariant
under the integer translations, the factor `N_j` of the twist chain is `C³` and commutes with the
integer translations. -/
private theorem factor_collar {j : ℕ} (hj : j < K) :
    IsOpen (Prod.snd ⁻¹' J ∩ (φ (j / K)).symm ⁻¹' (Prod.snd ⁻¹' J)) ∧
    (∀ q ∈ Prod.snd ⁻¹' J ∩ (φ (j / K)).symm ⁻¹' (Prod.snd ⁻¹' J), ∀ k : ℤ,
      q + ((k : ℝ), 0) ∈ Prod.snd ⁻¹' J ∩ (φ (j / K)).symm ⁻¹' (Prod.snd ⁻¹' J) ∧
      ContDiffAt ℝ 3 (stripTwistChain φ 1 K (2 * j)) q ∧
      stripTwistChain φ 1 K (2 * j) (q + ((k : ℝ), 0)) =
        stripTwistChain φ 1 K (2 * j) q + ((k : ℝ), 0)) := by
  obtain ⟨hs, ht⟩ := div_mem_Icc_of_lt hj
  have hJo : IsOpen (Prod.snd ⁻¹' J : Set (ℝ × ℝ)) := hJ.preimage continuous_snd
  refine ⟨hJo.inter (hJo.preimage (φ _).symm.continuous), fun q hq k ↦ ⟨?_, ?_, ?_⟩⟩
  · have h := symm_apply_add_intCast_of_apply_add_on_band (hdeck _ hs) k hq.2
    refine ⟨by simpa using hq.1, ?_⟩
    rw [mem_preimage, h]
    simpa using hq.2
  · rw [stripTwistChain_two_mul]
    exact (stripShear 1).symm.contDiff.contDiffAt.comp q
      ((hφ _ ht _ hq.2).comp q (hφs _ hs q hq.1))
  · rw [stripTwistChain_two_mul]
    simp only [comp_apply]
    rw [symm_apply_add_intCast_of_apply_add_on_band (hdeck _ hs) k hq.2,
      apply_add_intCast_of_apply_add_on_band (hdeck _ ht) k hq.2, stripShear_symm,
      stripShear_add_fst]

variable (hS : ∀ t ∈ Icc (0 : ℝ) 1, φ t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1)
  (h01 : Icc (0 : ℝ) 1 ⊆ J)
include hS h01

/-- **The negative twists on a collar.** If the factors `N_j` of the twist chain twist negatively
on the closed strip, then on a band `ℝ × J'` over an open interval `J' ⊇ [0, 1]` they are `C³`,
commute with the deck translation and twist negatively. -/
private theorem exists_band_stripTwistChain
    (hneg : ∀ j < K, ∀ q ∈ univ ×ˢ Icc (0 : ℝ) 1,
      (fderiv ℝ (stripTwistChain φ 1 K (2 * j)) q (0, 1)).1 < 0) :
    ∃ J' : Set ℝ, IsOpen J' ∧ J'.OrdConnected ∧ Icc 0 1 ⊆ J' ∧ ∀ j < K,
      ∀ q ∈ Prod.snd ⁻¹' J', ContDiffAt ℝ 3 (stripTwistChain φ 1 K (2 * j)) q ∧
        stripTwistChain φ 1 K (2 * j) (q + (1, 0)) = stripTwistChain φ 1 K (2 * j) q + (1, 0) ∧
        (fderiv ℝ (stripTwistChain φ 1 K (2 * j)) q (0, 1)).1 < 0 := by
  set A : ℕ → Set (ℝ × ℝ) := fun j ↦ Prod.snd ⁻¹' J ∩ (φ (j / K)).symm ⁻¹' (Prod.snd ⁻¹' J)
  set B : ℕ → Set (ℝ × ℝ) := fun j ↦
    {q | q ∈ A j ∧ (fderiv ℝ (stripTwistChain φ 1 K (2 * j)) q (0, 1)).1 < 0}
  set W : Set (ℝ × ℝ) := ⋂ j ∈ Finset.range K, B j
  -- Each `B j` is open, invariant under the integer translations and contains the strip.
  have hB (j : ℕ) (hj : j < K) : IsOpen (B j) ∧ (∀ q ∈ B j, ∀ k : ℤ, q + ((k : ℝ), 0) ∈ B j) ∧
      univ ×ˢ Icc 0 1 ⊆ B j := by
    obtain ⟨hA, hAq⟩ := factor_collar hJ hφ hφs hdeck hj
    refine ⟨isOpen_setOf_fderiv_lt_zero hA fun q hq ↦ (hAq q hq 0).2.1.of_le (by norm_num),
      fun q hq k ↦ ⟨(hAq q hq.1 k).1, ?_⟩, fun q hq ↦ ⟨⟨h01 hq.2, ?_⟩, hneg j hj q hq⟩⟩
    · have hev : ∀ᶠ r in 𝓝 q, stripTwistChain φ 1 K (2 * j) (r + ((k : ℝ), 0)) =
          stripTwistChain φ 1 K (2 * j) r + ((k : ℝ), 0) :=
        eventually_of_mem (hA.mem_nhds hq.1) fun r hr ↦ (hAq r hr k).2.2
      rw [fderiv_add_eq_of_eventually_apply_add_eq_add hev]
      exact hq.2
    · exact h01 (symm_mem_strip hS (div_mem_Icc_of_lt hj).1 hq).2
  have hW : IsOpen W := isOpen_biInter_finset fun j hj ↦ (hB j (Finset.mem_range.1 hj)).1
  have hWper (x y : ℝ) (k : ℤ) (h : (x, y) ∈ W) : (x + k, y) ∈ W := by
    simp only [W, mem_iInter₂] at h ⊢
    intro j hj
    simpa using (hB j (Finset.mem_range.1 hj)).2.1 _ (h j hj) k
  have hSW : univ ×ˢ Icc (0 : ℝ) 1 ⊆ W := by
    simp only [W, subset_iInter_iff]
    exact fun j hj ↦ (hB j (Finset.mem_range.1 hj)).2.2
  obtain ⟨δ, hδ, hband⟩ := isCompact_Icc.exists_univ_prod_thickening_subset_open hW hWper hSW
  refine ⟨Metric.thickening δ (Icc 0 1), Metric.isOpen_thickening,
    convex_iff_ordConnected.1 ((convex_Icc 0 1).thickening δ), Metric.self_subset_thickening hδ _,
    fun j hj q hq ↦ ?_⟩
  have hqB : q ∈ B j := by
    have hqW := hband ⟨mem_univ q.1, hq⟩
    simp only [W, mem_iInter₂] at hqW
    exact hqW j (Finset.mem_range.2 hj)
  obtain ⟨-, hAq⟩ := factor_collar hJ hφ hφs hdeck hj
  obtain ⟨-, hC, hdk⟩ := hAq q hqB.1 1
  exact ⟨hC, by simpa using hdk, hqB.2⟩

end Collar

/-! ### Boundary displacement and periodic chains -/

section Chain

variable (h0 : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, φ 0 p = p)
include h0

/-- The inverse of the initial map fixes the points of the strip. -/
private theorem symm_apply_zero_eq {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
    (φ 0).symm p = p := by
  rw [Homeomorph.symm_apply_eq, h0 p hp]

/-- **The closing defect along a boundary line.** When every `φ_t`, `t ∈ [0, 1]`, maps each
boundary line of the strip onto itself and `φ_0` is the identity on the strip, the broken orbit of
the twist chain with all momenta `y ∈ {0, 1}` is the orbit of `(x, y)`, and its closing defect is
the displacement `X(x, y) - x` of the time-one map. -/
private theorem stripClosingDefect_stripTwistChain {c : ℝ} (hK : 0 < K)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0, 1} : Set ℝ), φ t '' {p | p.2 = y} = {p | p.2 = y})
    {y : ℝ} (hy : y ∈ ({0, 1} : Set ℝ)) (x : ℝ) :
    stripClosingDefect (stripTwistChain φ c K) (2 * K) x (fun _ ↦ y) = (φ 1 (x, y)).1 - x := by
  set z : ℕ → ℝ × ℝ := fun k ↦ Nat.rec (x, y) (fun k zk ↦ stripTwistChain φ c K k zk) k
  have hz : ∀ k < 2 * K, z (k + 1) = stripTwistChain φ c K k (z k) := fun _ _ ↦ rfl
  have hy01 : (x, y) ∈ univ ×ˢ Icc (0 : ℝ) 1 := by
    rcases hy with rfl | rfl <;> simp
  rw [stripClosingDefect_def, stripBrokenOrbitEnd_const_eq_of_orbit
    (fun k hk x ↦ stripTwistChain_apply_snd hline hk hy x) hz rfl,
    stripTwistChain_orbit_two_mul_self hK hz, show z 0 = (x, y) from rfl,
    symm_apply_zero_eq h0 hy01]

/-- **A periodic chain of the twist chain starts at a fixed point.** If `z_(k+1) = F_k(z_k)` for
the `2 K` factors of the twist chain, indices taken modulo `2 K`, and `z_0` lies in the strip, then
`z_0` is a fixed point of the time-one map. -/
private theorem apply_one_eq_of_periodic {c : ℝ} (hK : 0 < K) {z : ZMod (2 * K) → ℝ × ℝ}
    (hz : ∀ k : ZMod (2 * K), stripTwistChain φ c K k.val (z k) = z (k + 1))
    (hz0 : z 0 ∈ univ ×ˢ Icc (0 : ℝ) 1) : φ 1 (z 0) = z 0 := by
  set w : ℕ → ℝ × ℝ := fun k ↦ z k
  have hw : ∀ k < 2 * K, w (k + 1) = stripTwistChain φ c K k (w k) := fun k hk ↦ by
    simp only [w, Nat.cast_succ]
    rw [← hz, ZMod.val_cast_of_lt hk]
  have h := stripTwistChain_orbit_two_mul_self hK hw
  simp only [w, ZMod.natCast_self, Nat.cast_zero] at h
  rw [symm_apply_zero_eq h0 hz0] at h
  exact h.symm

end Chain

/-- A fixed point of `φ_1` in the open strip translates by an integer to a fixed point in
`[0, 1) × (0, 1)` with the same image in the annulus. -/
private theorem exists_mem_Ico_prod_Ioo_apply_eq (h01 : Icc (0 : ℝ) 1 ⊆ J)
    (hdeck : ∀ q ∈ Prod.snd ⁻¹' J, φ 1 (q + (1, 0)) = φ 1 q + (1, 0)) {p : ℝ × ℝ}
    (hp : p.2 ∈ Ioo (0 : ℝ) 1) (hfix : φ 1 p = p) :
    ∃ p' ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, φ 1 p' = p' ∧
      Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) id p' = Prod.map (↑) id p := by
  refine ⟨p + (((-⌊p.1⌋ : ℤ) : ℝ), 0), ⟨?_, by simpa using hp⟩, ?_, ?_⟩
  · simp only [Prod.fst_add, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · rw [apply_add_intCast_of_apply_add_on_band hdeck _ (h01 (Ioo_subset_Icc_self hp)), hfix]
  · refine Prod.ext ?_ (by simp)
    exact QuotientAddGroup.mk_add_of_mem _ (AddSubgroup.mem_zmultiples_iff.2 ⟨-⌊p.1⌋, by simp⟩)

/-- **Two periodic chains of the twist chain.** Suppose the factors `N_j` of the twist chain of an
area-preserving isotopy from the identity are `C³`, commute with the deck translation and twist
negatively on a band `ℝ × J'`, and are increasing in the position on the strip. If the time-one map
displaces the boundary lines strictly in opposite directions, the twist chain has two periodic
chains whose initial points are distinct points of the open annulus. -/
private theorem exists_periodic_stripTwistChain
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, φ t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0, 1} : Set ℝ), φ t '' {p | p.2 = y} = {p | p.2 = y})
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (φ t) p).det = 1)
    (h0 : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, φ 0 p = p)
    (hlt₀ : ∀ x, (φ 1 (x, 0)).1 < x) (hlt₁ : ∀ x, x < (φ 1 (x, 1)).1) (hK : 0 < K)
    {J' : Set ℝ} (hJ' : IsOpen J') (hJ'c : J'.OrdConnected) (h01' : Icc 0 1 ⊆ J')
    (hband : ∀ j < K, ∀ q ∈ Prod.snd ⁻¹' J', ContDiffAt ℝ 3 (stripTwistChain φ 1 K (2 * j)) q ∧
      stripTwistChain φ 1 K (2 * j) (q + (1, 0)) = stripTwistChain φ 1 K (2 * j) q + (1, 0) ∧
      (fderiv ℝ (stripTwistChain φ 1 K (2 * j)) q (0, 1)).1 < 0)
    (hposx : ∀ j < K, ∀ q ∈ univ ×ˢ Icc (0 : ℝ) 1,
      0 < (fderiv ℝ (stripTwistChain φ 1 K (2 * j)) q (1, 0)).1) :
    ∃ z z' : ZMod (2 * K) → ℝ × ℝ,
      (∀ k, (z k).2 ∈ Icc (0 : ℝ) 1 ∧ stripTwistChain φ 1 K k.val (z k) = z (k + 1)) ∧
      (∀ k, (z' k).2 ∈ Icc (0 : ℝ) 1 ∧ stripTwistChain φ 1 K k.val (z' k) = z' (k + 1)) ∧
      (z 0).2 ∈ Ioo (0 : ℝ) 1 ∧ (z' 0).2 ∈ Ioo (0 : ℝ) 1 ∧
      Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) id (z 0) ≠ Prod.map (↑) id (z' 0) := by
  have : NeZero (2 * K) := ⟨by omega⟩
  have hF : ∀ k < 2 * K, ∀ q ∈ Prod.snd ⁻¹' J', ContDiffAt ℝ 3 (stripTwistChain φ 1 K k) q := by
    intro k hk q hq
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact (hband j (by omega) q hq).1
    · rw [stripTwistChain_two_mul_add_one]
      exact (stripShear 1).contDiff.contDiffAt
  have hdk : ∀ k < 2 * K, ∀ q ∈ Prod.snd ⁻¹' J',
      stripTwistChain φ 1 K k (q + (1, 0)) = stripTwistChain φ 1 K k q + (1, 0) := by
    intro k hk q hq
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact (hband j (by omega) q hq).2.1
    · rw [stripTwistChain_two_mul_add_one, stripShear_add_fst]
  have hpos : ∀ k < 2 * K, k ∈ {k | Odd k} → ∀ q ∈ Prod.snd ⁻¹' J',
      0 < (fderiv ℝ (stripTwistChain φ 1 K k) q (0, 1)).1 := by
    rintro k - ⟨j, rfl⟩ q -
    rw [stripTwistChain_two_mul_add_one, ContinuousLinearEquiv.fderiv]
    simp
  have hneg : ∀ k < 2 * K, k ∉ {k | Odd k} → ∀ q ∈ Prod.snd ⁻¹' J',
      (fderiv ℝ (stripTwistChain φ 1 K k) q (0, 1)).1 < 0 := by
    intro k hk hkP q hq
    obtain ⟨j, rfl⟩ := (Nat.not_odd_iff_even.1 hkP).two_dvd
    exact (hband j (by omega) q hq).2.2
  have hPP (k : ZMod (2 * K)) (hk : k.val ∈ {k | Odd k}) : (k + 1).val ∉ {k | Odd k} :=
    Nat.not_odd_iff_even.2 (ZMod.even_val_add_one_of_odd_val (even_two_mul K) hk)
  refine exists_periodic_prodMap_coe_ne_and_snd_mem_Ioo_of_det_eq_one hJ' hJ'c h01' hF hdk
    (fun k hk q hq ↦ det_fderiv_stripTwistChain hS hdet hk ⟨mem_univ _, hq⟩) hpos hneg hPP
    (fun _ hk _ ht ↦ strictMono_stripTwistChain hposx hk ht)
    (fun k hk p hp ↦ (stripTwistChain_mem_strip hS hk ⟨mem_univ _, hp⟩).2)
    (fun k _ ↦ (injective_stripTwistChain k).injOn)
    (fun k hk x ↦ stripTwistChain_apply_snd hline hk (by simp) x)
    (fun k hk x ↦ stripTwistChain_apply_snd hline hk (by simp) x) (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [Pi.zero_def, stripClosingDefect_stripTwistChain h0 hK hline (by simp) x, sub_neg]
    exact hlt₀ x
  · rw [Pi.one_def, stripClosingDefect_stripTwistChain h0 hK hline (by simp) x, sub_pos]
    exact hlt₁ x

/-! ### The theorem -/

/-- **Two fixed points of the time-one map of an area-preserving isotopy of the annulus.** Let
`t ↦ φ_t`, `t ∈ [0, 1]`, be homeomorphisms of the plane, `C³` with `C³` inverses on a band `ℝ × J`
over an open set `J ⊇ [0, 1]` and commuting with the deck translation `(x, y) ↦ (x + 1, y)` there,
with derivatives jointly continuous in `(t, p)` over the closed strip, mapping the strip
`ℝ × [0, 1]` and each of its boundary lines onto itself, preserving the area form `dx ∧ dy` on
the strip, and with `φ_0` the identity on the strip. These are the lifts of an area-preserving
isotopy of the closed annulus from the identity. If `φ_1` moves the lower boundary line strictly
to the left and the upper one strictly to the right, then `φ_1` has two fixed points in
`[0, 1) × (0, 1)`, distinct points of the annulus. -/
theorem exists_ne_fixedPoints_of_isotopy (hJ : IsOpen J) (h01 : Icc (0 : ℝ) 1 ⊆ J)
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ 3 (φ t) q)
    (hφs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ 3 (φ t).symm q)
    (hdeck : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Prod.snd ⁻¹' J, φ t (q + (1, 0)) = φ t q + (1, 0))
    (hD : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (φ q.1) q.2)
      (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, φ t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0, 1} : Set ℝ), φ t '' {p | p.2 = y} = {p | p.2 = y})
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (φ t) p).det = 1)
    (h0 : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, φ 0 p = p)
    (hlt₀ : ∀ x, (φ 1 (x, 0)).1 < x) (hlt₁ : ∀ x, x < (φ 1 (x, 1)).1) :
    ∃ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∃ q ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      p ≠ q ∧ φ 1 p = p ∧ φ 1 q = q := by
  -- The derivative signs of the factors `N_j` on the strip.
  have hper (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ) (hp : p.2 ∈ Icc (0 : ℝ) 1) :
      fderiv ℝ (φ t) (p + (1, 0)) = fderiv ℝ (φ t) p :=
    fderiv_add_eq_of_eventually_apply_add_eq_add (eventually_of_mem
      ((hJ.preimage continuous_snd).mem_nhds (h01 hp)) fun r hr ↦ hdeck t ht r hr)
  obtain ⟨K, hK, hsignN⟩ := exists_pos_forall_fderiv_stripTwistChain_two_mul_apply_fst_pos_and_neg
    hS (fun t ht p hp ↦ by simp [hdet t ht p hp]) hD hper one_pos
  obtain ⟨J', hJ', hJ'c, h01', hband⟩ := exists_band_stripTwistChain hJ hφ hφs hdeck hS h01
    fun j hj q hq ↦ (hsignN j hj q hq).2
  obtain ⟨z, z', hz, hz', hz0, hz0', hne⟩ := exists_periodic_stripTwistChain hS hline hdet h0
    hlt₀ hlt₁ hK hJ' hJ'c h01' hband fun j hj q hq ↦ (hsignN j hj q hq).1
  -- The two periodic chains start at fixed points; translate them into `[0, 1) × (0, 1)`.
  have hfix := apply_one_eq_of_periodic h0 hK (fun k ↦ (hz k).2)
    ⟨mem_univ _, (hz 0).1⟩
  have hfix' := apply_one_eq_of_periodic h0 hK (fun k ↦ (hz' k).2)
    ⟨mem_univ _, (hz' 0).1⟩
  obtain ⟨p, hp, hpfix, hpc⟩ := exists_mem_Ico_prod_Ioo_apply_eq h01 (hdeck 1 ⟨zero_le_one, le_rfl⟩)
    hz0 hfix
  obtain ⟨q, hq, hqfix, hqc⟩ :=
    exists_mem_Ico_prod_Ioo_apply_eq h01 (hdeck 1 ⟨zero_le_one, le_rfl⟩) hz0' hfix'
  refine ⟨p, hp, q, hq, fun hpq ↦ hne ?_, hpfix, hqfix⟩
  rw [← hpc, ← hqc, hpq]

end TauCeti
