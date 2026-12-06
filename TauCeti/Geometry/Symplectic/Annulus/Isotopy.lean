/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.Block.AreaPreserving
public import TauCeti.Geometry.Symplectic.Annulus.TwistFactorization
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Two fixed points of the endpoint of an area-preserving isotopy of the annulus

Let `t ↦ φ_t`, `t ∈ [0, 1]`, be a path of `C³` diffeomorphisms of the plane, lifting an isotopy of
the closed annulus `(ℝ / ℤ) × [0, 1]` through area-preserving maps: every `φ_t` commutes with the
deck translation `(x, y) ↦ (x + 1, y)`, maps the strip `ℝ × [0, 1]` and each of its boundary lines
onto itself, and has Jacobian determinant `1` on the strip, and its derivative `Dφ_t(p)` depends
continuously on `(t, p)`. Suppose the increment `F = φ_1 ∘ φ_0⁻¹` displaces the lower boundary line
strictly to the left and the upper one strictly to the right:

`F(x, 0) = (X₀, 0)` with `X₀ < x`, and `F(x, 1) = (X₁, 1)` with `x < X₁`.

Then `F` has two fixed points in the fundamental domain `[0, 1) × (0, 1)` of the interior of the
annulus (`TauCeti.exists_ne_fixedPoints_apply_symm_of_det_eq_one`). They are distinct points of the
open annulus, since no two points of the fundamental domain are deck translates of each other.
This is the Poincaré–Birkhoff theorem for the endpoint of an area-preserving isotopy; no
nondegeneracy of the fixed points and no monotone twist of `F` in the interior is assumed.

The proof is the generating-function route of Conley and Zehnder. For a twist `c = 1` and a fine
uniform partition `t_j = j / K` of `[0, 1]`, the twist chain of the path
(`TauCeti.stripTwistChain`) writes `F` as the composite of `2 K` factors alternating between the
negative twist maps `N_j = R_1⁻¹ ∘ φ_(t_(j+1)) ∘ φ_(t_j)⁻¹` and the shear `R_1(x, y) = (x + y, y)`
(`TauCeti.stripTwistChain_orbit_two_mul_self`). Every factor commutes with the deck translation,
preserves the strip, its boundary lines and the area form on the strip. The theorem for chains of
area-preserving twist maps (`TauCeti.exists_periodic_prodMap_coe_ne_and_snd_mem_Ioo_of_det_eq_one`)
then gives two periodic chains starting at distinct interior points of the annulus, and these
starting points are fixed points of `F`.

That theorem asks for the twist signs `∂_y X < 0` of the factors `N_j` not only on the closed strip
but on an open collar `ℝ × (-δ, 1 + δ)` around it. The derivative of an increment
`φ_t ∘ φ_s⁻¹` at `φ_s(p)` is `Dφ_t(p) Dφ_s(p)⁻¹`, uniformly close to the identity for `|t - s|`
small and `p` in the wider strip `ℝ × [-1, 2]`
(`TauCeti.exists_pos_forall_fderiv_stripShear_symm_comp_apply_fst_pos_and_neg`, applied to the
three translates of the path covering `y ∈ [-1, 0]`, `[0, 1]` and `[1, 2]`). The finitely many maps
`φ_(t_j)` send `ℝ × (-1, 2)` onto open neighbourhoods of the strip, and by compactness of the unit
square and deck invariance these contain a common collar `ℝ × (-δ, 1 + δ)`, on which every `N_j`
therefore twists negatively.

## Main results

* `TauCeti.exists_ne_fixedPoints_apply_symm_of_det_eq_one`: the endpoint of an area-preserving
  isotopy of the closed annulus which displaces the two boundary circles strictly in opposite
  directions has two fixed points in the interior of the annulus which are not deck translates of
  each other.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
* P. Le Calvez and J. Wang, *Some remarks on the Poincaré–Birkhoff theorem*, Proc. Amer. Math.
  Soc. 138 (2010), 703–715, Theorem 1.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace TauCeti

variable {φ : ℝ → ℝ × ℝ ≃ₜ ℝ × ℝ} {c : ℝ} {K : ℕ}

/-! ### The twist chain of a path of diffeomorphisms of the plane -/

/-- The factors of the twist chain of a path of `Cⁿ` diffeomorphisms of the plane are `Cⁿ`. -/
private theorem contDiff_stripTwistChain {n : WithTop ℕ∞}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ n (φ t))
    (hφs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ n (φ t).symm) {k : ℕ} (hk : k < 2 * K) :
    ContDiff ℝ n (stripTwistChain φ c K k) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨hs, ht⟩ := div_mem_Icc_of_two_mul_lt hk
    rw [stripTwistChain_two_mul]
    exact (stripShear c).symm.contDiff.comp ((hφ _ ht).comp (hφs _ hs))
  · rw [stripTwistChain_two_mul_add_one]
    exact (stripShear c).contDiff

/-- The factors of the twist chain of a path of homeomorphisms of the plane are injective. -/
private theorem injective_stripTwistChain (k : ℕ) : Injective (stripTwistChain φ c K k) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [stripTwistChain_two_mul]
    exact (stripShear c).symm.injective.comp ((φ _).injective.comp (φ _).symm.injective)
  · rw [stripTwistChain_two_mul_add_one]
    exact (stripShear c).injective

/-- The factors of the twist chain commute with the deck translation on the whole plane when every
`φ_t`, `t ∈ [0, 1]`, does. -/
private theorem stripTwistChain_add_fst_of_forall
    (hadd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, φ t (p + (1, 0)) = φ t p + (1, 0)) {k : ℕ}
    (hk : k < 2 * K) (p : ℝ × ℝ) :
    stripTwistChain φ c K k (p + (1, 0)) = stripTwistChain φ c K k p + (1, 0) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨hs, ht⟩ := div_mem_Icc_of_two_mul_lt hk
    have hsymm : (φ (j / K)).symm (p + (1, 0)) = (φ (j / K)).symm p + (1, 0) := by
      rw [Homeomorph.symm_apply_eq, hadd _ hs, Homeomorph.apply_symm_apply]
    simp only [stripTwistChain_two_mul, Function.comp_apply, hsymm, hadd _ ht, stripShear_symm,
      stripShear_add_fst]
  · simp only [stripTwistChain_two_mul_add_one, stripShear_add_fst]

/-- The broken orbit of the twist chain with all momenta equal to `0`, or all equal to `1`, is the
orbit of the boundary point `(x, y)` under `φ_1 ∘ φ_0⁻¹`. -/
private theorem stripClosingDefect_stripTwistChain_const (hK : 0 < K)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0, 1} : Set ℝ), φ t '' {p | p.2 = y} = {p | p.2 = y})
    {y : ℝ} (hy : y ∈ ({0, 1} : Set ℝ)) (x : ℝ) :
    stripClosingDefect (stripTwistChain φ c K) (2 * K) x (fun _ ↦ y) =
      (φ 1 ((φ 0).symm (x, y))).1 - x := by
  let z : ℕ → ℝ × ℝ := fun k ↦ Nat.rec (x, y) (fun k zk ↦ stripTwistChain φ c K k zk) k
  have hz (k : ℕ) (_ : k < 2 * K) : z (k + 1) = stripTwistChain φ c K k (z k) := (rfl)
  rw [stripClosingDefect_def,
    stripBrokenOrbitEnd_const_eq_of_orbit (fun k hk x ↦ stripTwistChain_apply_snd hline hk hy x)
      hz (rfl), stripTwistChain_orbit_two_mul_self hK hz]
  -- `z 0` is `(x, y)` by the defining recursion.
  rfl

/-- The starting point of a periodic chain of the `2 K` factors of the twist chain is a fixed
point of `φ_1 ∘ φ_0⁻¹`. -/
private theorem apply_symm_apply_eq_of_periodic (hK : 0 < K) {z : ZMod (2 * K) → ℝ × ℝ}
    (hz : ∀ k : ZMod (2 * K), stripTwistChain φ c K k.val (z k) = z (k + 1)) :
    φ 1 ((φ 0).symm (z 0)) = z 0 := by
  have : NeZero (2 * K) := ⟨by omega⟩
  have hw : ∀ k < 2 * K, (fun k : ℕ ↦ z k) (k + 1) =
      stripTwistChain φ c K k ((fun k : ℕ ↦ z k) k) := by
    intro k hk
    simp only [Nat.cast_succ]
    rw [← hz, ZMod.val_cast_of_lt hk]
  have := stripTwistChain_orbit_two_mul_self (z := fun k : ℕ ↦ z k) hK hw
  rwa [ZMod.natCast_self, Nat.cast_zero, eq_comm] at this

/-! ### Twist signs on a collar of the strip -/

section Collar

variable (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ 3 (φ t))
  (hφs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ 3 (φ t).symm)
  (hD : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (φ q.1) q.2) (Icc 0 1 ×ˢ univ))
  (hadd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, φ t (p + (1, 0)) = φ t p + (1, 0))
include hφ hφs hD hadd

/-- For `p` in the strip `ℝ × [a, a + 1]`, the increments `φ_t ∘ φ_s⁻¹` with `|t - s|` small are
`R_1 ∘ N` with `∂ₓ X > 0` and `∂_y X < 0` for the first component `X` of `N`, at `φ_s(p)`. -/
private theorem exists_pos_twist_of_mem_Icc (a : ℝ) :
    ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < η →
      ∀ p : ℝ × ℝ, p.2 ∈ Icc a (a + 1) →
        0 < (fderiv ℝ ((stripShear 1).symm ∘ φ t ∘ (φ s).symm) (φ s p) (1, 0)).1 ∧
          (fderiv ℝ ((stripShear 1).symm ∘ φ t ∘ (φ s).symm) (φ s p) (0, 1)).1 < 0 := by
  -- Apply the twist bounds on the unit square to the translated path `x ↦ φ_t (x + (0, a))`.
  set v : ℝ × ℝ := (0, a)
  have hcont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun x ↦ φ q.1 (x + v)) q.2)
      (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) := by
    simp only [fderiv_comp_add_right]
    exact hD.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
      fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hunit (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ) (_ : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1) :
      IsUnit (fderiv ℝ (fun x ↦ φ t (x + v)) p) := by
    rw [fderiv_comp_add_right]
    obtain ⟨A, hA⟩ := (φ t).toOpenPartialHomeomorph.isInvertible_fderiv (mem_univ (p + v))
      ((hφ t ht).differentiable (by norm_num) _) ((hφs t ht).differentiable (by norm_num) _)
    exact ⟨A.toUnit, hA⟩
  have hper (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ) (_ : p.2 ∈ Icc (0 : ℝ) 1) :
      fderiv ℝ (fun x ↦ φ t (x + v)) (p + (1, 0)) = fderiv ℝ (fun x ↦ φ t (x + v)) p := by
    rw [fderiv_comp_add_right, fderiv_comp_add_right, add_right_comm, ← fderiv_comp_add_right,
      funext (hadd t ht), fderiv_add_const]
  obtain ⟨η, hη, h⟩ := exists_pos_forall_fderiv_stripShear_symm_comp_apply_fst_pos_and_neg
    (h := fun t x ↦ φ t (x + v)) hcont hunit hper one_pos
  refine ⟨η, hη, fun s hs t ht hst p hp ↦ ?_⟩
  have hpv : (p - v).2 ∈ Icc (0 : ℝ) 1 := by
    simp only [Prod.snd_sub, v]
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have := h s hs t ht hst (p - v) hpv (φ t ∘ (φ s).symm)
    (((hφ t ht).comp (hφs s hs)).differentiable (by norm_num) _)
    (Eventually.of_forall fun x ↦ by simp)
  simpa only [sub_add_cancel] using this

/-- For `p` in the wider strip `ℝ × [-1, 2]`, the increments `φ_t ∘ φ_s⁻¹` with `|t - s|` small
are `R_1 ∘ N` with `∂ₓ X > 0` and `∂_y X < 0` for the first component `X` of `N`, at `φ_s(p)`. -/
private theorem exists_pos_twist :
    ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < η →
      ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 2 →
        0 < (fderiv ℝ ((stripShear 1).symm ∘ φ t ∘ (φ s).symm) (φ s p) (1, 0)).1 ∧
          (fderiv ℝ ((stripShear 1).symm ∘ φ t ∘ (φ s).symm) (φ s p) (0, 1)).1 < 0 := by
  obtain ⟨η₁, h₁, H₁⟩ := exists_pos_twist_of_mem_Icc hφ hφs hD hadd (-1)
  obtain ⟨η₂, h₂, H₂⟩ := exists_pos_twist_of_mem_Icc hφ hφs hD hadd 0
  obtain ⟨η₃, h₃, H₃⟩ := exists_pos_twist_of_mem_Icc hφ hφs hD hadd 1
  refine ⟨min η₁ (min η₂ η₃), lt_min h₁ (lt_min h₂ h₃), fun s hs t ht hst p hp ↦ ?_⟩
  have hst₁ := hst.trans_le (min_le_left _ _)
  have hst₂ := (hst.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hst₃ := (hst.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  rcases le_total p.2 0 with hp₀ | hp₀
  · exact H₁ s hs t ht hst₁ p ⟨hp.1, by linarith⟩
  rcases le_total p.2 1 with hp₁ | hp₁
  · exact H₂ s hs t ht hst₂ p ⟨hp₀, by linarith⟩
  · exact H₃ s hs t ht hst₃ p ⟨hp₁, by linarith [hp.2]⟩

omit hφ hφs hD hadd in
/-- **A common collar.** If every `φ_t`, `t ∈ [0, 1]`, maps the strip onto itself, then for
finitely many times `j / K`, `j < K`, there is a collar `(-δ, 1 + δ)` such that every point over the
unit interval with height in the collar is the image under `φ (j / K)` of a point of height in
`[-1, 2]`. -/
private theorem exists_pos_collar
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, φ t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1) (K : ℕ) :
    ∃ δ > 0, ∀ j < K, ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Ioo (-δ) (1 + δ) →
      ∃ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 2 ∧ φ (j / K) p = q := by
  set T := ⋂ j ∈ Finset.range K, φ (j / K) '' (univ ×ˢ Ioo (-1 : ℝ) 2)
  have hT : IsOpen T := isOpen_biInter_finset fun j _ ↦
    (φ _).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hsT : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ T := by
    intro x hx
    simp only [T, mem_iInter, Finset.mem_range]
    intro j hj
    have hK : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have ht : (j : ℝ) / K ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hK).2 (by exact_mod_cast hj.le)⟩
    have hx' : x ∈ φ (j / K) '' (univ ×ˢ Icc 0 1) := by rw [hS _ ht]; exact ⟨mem_univ _, hx.2⟩
    exact image_mono (prod_mono subset_rfl (Icc_subset_Ioo (by norm_num) (by norm_num))) hx'
  obtain ⟨δ, hδ, hδT⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_thickening_subset_open hT hsT
  refine ⟨δ, hδ, fun j hj q hq₁ hq₂ ↦ ?_⟩
  -- `q` is within `δ` of the point of the unit square obtained by clamping its height.
  have hq : q ∈ T := by
    refine hδT (Metric.mem_thickening_iff.2 ⟨(q.1, max 0 (min 1 q.2)),
      ⟨hq₁, le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩)
    have hc : |q.2 - max 0 (min 1 q.2)| < δ := by
      obtain ⟨h₁, h₂⟩ := hq₂
      rcases le_total q.2 0 with h | h
      · rw [min_eq_right (h.trans zero_le_one), max_eq_left h, sub_zero, abs_lt]
        constructor <;> linarith
      rcases le_total q.2 1 with h' | h'
      · rwa [min_eq_right h', max_eq_right h, sub_self, abs_zero]
      · rw [min_eq_left h', max_eq_right zero_le_one, abs_lt]
        constructor <;> linarith
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_lt hδ hc
  simp only [T, mem_iInter, Finset.mem_range] at hq
  obtain ⟨p, hp, hpq⟩ := hq j hj
  exact ⟨p, Ioo_subset_Icc_self hp.2, hpq⟩

/-- **The negative factors of a fine twist chain twist on a collar of the strip.** Let `t ↦ φ_t`
be a path of `C³` diffeomorphisms of the plane commuting with the deck translation, each mapping
the strip onto itself, with derivatives `Dφ_t(p)` jointly continuous. Then for the twist `c = 1`
there are `K > 0` and a collar `(-δ, 1 + δ)` such that on `ℝ × (-δ, 1 + δ)` every factor `N_j`,
`j < K`, of the twist chain has `∂ₓ X > 0` and `∂_y X < 0`. -/
private theorem exists_pos_forall_stripTwistChain_two_mul
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, φ t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1) :
    ∃ K : ℕ, 0 < K ∧ ∃ δ > 0, ∀ j < K, ∀ q : ℝ × ℝ, q.2 ∈ Ioo (-δ) (1 + δ) →
      0 < (fderiv ℝ (stripTwistChain φ 1 K (2 * j)) q (1, 0)).1 ∧
        (fderiv ℝ (stripTwistChain φ 1 K (2 * j)) q (0, 1)).1 < 0 := by
  obtain ⟨η, hη, htwist⟩ := exists_pos_twist hφ hφs hD hadd
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  obtain ⟨δ, hδ, hcollar⟩ := exists_pos_collar hS (N + 1)
  refine ⟨N + 1, N.succ_pos, δ, hδ, fun j hj q hq ↦ ?_⟩
  -- The derivative of `N_j` is periodic in `x`, so it suffices to treat `q.1 ∈ [0, 1)`.
  have hP : Periodic (fun x ↦ fderiv ℝ (stripTwistChain φ 1 (N + 1) (2 * j)) (x, q.2)) 1 :=
    fun x ↦ by
      have h := stripTwistChain_add_fst_of_forall (c := 1) hadd (show 2 * j < 2 * (N + 1) by omega)
      dsimp only
      rw [show ((x + 1, q.2) : ℝ × ℝ) = (x, q.2) + (1, 0) by simp, ← fderiv_comp_add_right,
        funext h, fderiv_add_const]
  have hfract := hP.sub_int_mul_eq ⌊q.1⌋ (x := q.1)
  rw [mul_one, Int.self_sub_floor] at hfract
  rw [← hfract]
  obtain ⟨p, hp, hpq⟩ := hcollar j hj (Int.fract q.1, q.2)
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ hq
  obtain ⟨hs, ht⟩ := div_mem_Icc_of_two_mul_lt (show 2 * j < 2 * (N + 1) by omega)
  have hst : |((j : ℝ) + 1) / ((N + 1 : ℕ) : ℝ) - j / ((N + 1 : ℕ) : ℝ)| < η := by
    rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
    simpa using hN
  have := htwist _ hs _ ht hst p hp
  rwa [hpq, ← stripTwistChain_two_mul] at this

end Collar

/-! ### The theorem -/

/-- Translating a fixed point of `φ_1 ∘ φ_0⁻¹` by an integer in `x` gives a fixed point, when every
`φ_t` commutes with the deck translation: its translate over `[0, 1)` is fixed. -/
private theorem apply_symm_apply_fract
    (hadd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, φ t (p + (1, 0)) = φ t p + (1, 0)) {p : ℝ × ℝ}
    (hp : φ 1 ((φ 0).symm p) = p) :
    φ 1 ((φ 0).symm (Int.fract p.1, p.2)) = (Int.fract p.1, p.2) := by
  have hG (x : ℝ × ℝ) : φ 1 ((φ 0).symm (x + (1, 0))) = φ 1 ((φ 0).symm x) + (1, 0) := by
    have hsymm : (φ 0).symm (x + (1, 0)) = (φ 0).symm x + (1, 0) := by
      rw [Homeomorph.symm_apply_eq, hadd 0 (left_mem_Icc.2 zero_le_one),
        Homeomorph.apply_symm_apply]
    rw [hsymm, hadd 1 (right_mem_Icc.2 zero_le_one)]
  -- The displacement `x ↦ φ_1 (φ_0⁻¹ (x, y)) - (x, y)` is periodic in `x`.
  have hP : Periodic (fun x ↦ φ 1 ((φ 0).symm (x, p.2)) - (x, p.2)) 1 := fun x ↦ by
    simp only
    rw [show ((x + 1, p.2) : ℝ × ℝ) = (x, p.2) + (1, 0) by simp, hG]
    abel
  have hfract := hP.sub_int_mul_eq ⌊p.1⌋ (x := p.1)
  rw [mul_one, Int.self_sub_floor, Prod.mk.eta, hp, sub_self] at hfract
  exact sub_eq_zero.1 hfract

/-- **Two periodic chains of a fine twist chain.** Under the hypotheses of
`TauCeti.exists_ne_fixedPoints_apply_symm_of_det_eq_one`, for the twist `c = 1` and a fine enough
partition the `2 K` factors of the twist chain satisfy the hypotheses of the theorem for chains of
area-preserving twist maps on a collar `ℝ × (-δ, 1 + δ)`, the odd factors `R_1` being the positive
twists, so the chain has two periodic chains starting at distinct interior points of the
annulus. -/
private theorem exists_periodic_stripTwistChain
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ 3 (φ t))
    (hφs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ 3 (φ t).symm)
    (hD : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (φ q.1) q.2) (Icc 0 1 ×ˢ univ))
    (hadd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, φ t (p + (1, 0)) = φ t p + (1, 0))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, φ t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0, 1} : Set ℝ), φ t '' {p | p.2 = y} = {p | p.2 = y})
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (φ t) p).det = 1)
    (h₀ : ∀ x, (φ 1 ((φ 0).symm (x, 0))).1 < x) (h₁ : ∀ x, x < (φ 1 ((φ 0).symm (x, 1))).1) :
    ∃ K : ℕ, 0 < K ∧ ∃ z z' : ZMod (2 * K) → ℝ × ℝ,
      (∀ k, stripTwistChain φ 1 K k.val (z k) = z (k + 1)) ∧
      (∀ k, stripTwistChain φ 1 K k.val (z' k) = z' (k + 1)) ∧
      (z 0).2 ∈ Ioo (0 : ℝ) 1 ∧ (z' 0).2 ∈ Ioo (0 : ℝ) 1 ∧
      Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) id (z 0) ≠ Prod.map (↑) id (z' 0) := by
  obtain ⟨K, hK, δ, hδ, htwist⟩ := exists_pos_forall_stripTwistChain_two_mul hφ hφs hD hadd hS
  have : NeZero (2 * K) := ⟨by omega⟩
  have h2K : 1 < 2 * K := by omega
  obtain ⟨z, z', hz, hz', hz0, hz'0, hne⟩ :=
    exists_periodic_prodMap_coe_ne_and_snd_mem_Ioo_of_det_eq_one (F := stripTwistChain φ 1 K)
      (P := {k | Odd k}) (J := Ioo (-δ) (1 + δ)) isOpen_Ioo ordConnected_Ioo
      (Icc_subset_Ioo (by linarith) (by linarith))
      (fun k hk q _ ↦ (contDiff_stripTwistChain hφ hφs hk).contDiffAt)
      (fun k hk q _ ↦ stripTwistChain_add_fst_of_forall hadd hk q)
      (fun k hk q hq ↦ det_fderiv_stripTwistChain hS hdet hk ⟨mem_univ _, hq⟩)
      (fun k _ hkP q _ ↦ by
        obtain ⟨j, rfl⟩ := hkP
        rw [stripTwistChain_two_mul_add_one, ContinuousLinearEquiv.fderiv]
        simp [stripShear_apply])
      (fun k hk hkP q hq ↦ by
        obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
        · exact (htwist j (by omega) q hq).2
        · exact absurd (odd_two_mul_add_one j) hkP)
      (fun k hk hk1 ↦ by
        simp only [mem_ofPred_eq, Nat.odd_iff] at hk hk1
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h2K,
          Nat.mod_mod_of_dvd _ (dvd_mul_right 2 K)] at hk1
        omega)
      (fun k hk t ht ↦ by
        obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
        · refine strictMono_of_deriv_pos fun x ↦ ?_
          have hd := (contDiff_stripTwistChain hφ hφs (c := 1) hk).differentiable
            (by norm_num) (x, t)
          rw [(hasDerivAt_fst_slice_left hd).deriv]
          exact (htwist j (by omega) (x, t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
        · simp only [stripTwistChain_two_mul_add_one, stripShear_apply]
          exact fun x y hxy ↦ by simpa using hxy)
      (fun k hk p hp ↦ (stripTwistChain_mem_strip hS hk ⟨mem_univ _, hp⟩).2)
      (fun k _ ↦ (injective_stripTwistChain k).injOn)
      (fun k hk x ↦ stripTwistChain_apply_snd hline hk (by simp) x)
      (fun k hk x ↦ stripTwistChain_apply_snd hline hk (by simp) x)
      (fun x ↦ by
        rw [Pi.zero_def, stripClosingDefect_stripTwistChain_const hK hline (by simp)]
        linarith [h₀ x])
      (fun x ↦ by
        rw [Pi.one_def, stripClosingDefect_stripTwistChain_const hK hline (by simp)]
        linarith [h₁ x])
  exact ⟨K, hK, z, z', fun k ↦ (hz k).2, fun k ↦ (hz' k).2, hz0, hz'0, hne⟩

/-- **Two fixed points of the endpoint of an area-preserving isotopy of the annulus.** Let
`t ↦ φ_t`, `t ∈ [0, 1]`, be a path of `C³` diffeomorphisms of the plane whose derivatives `Dφ_t(p)`
depend continuously on `(t, p)`, such that every `φ_t` commutes with the deck translation
`(x, y) ↦ (x + 1, y)`, maps the strip `ℝ × [0, 1]` and each of its boundary lines onto itself, and
has Jacobian determinant `1` on the strip. If `F = φ_1 ∘ φ_0⁻¹` moves the lower boundary line
strictly to the left and the upper one strictly to the right, then `F` has two distinct fixed points
in `[0, 1) × (0, 1)`, which are therefore distinct points of the open annulus
`(ℝ / ℤ) × (0, 1)`. -/
theorem exists_ne_fixedPoints_apply_symm_of_det_eq_one
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ 3 (φ t))
    (hφs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiff ℝ 3 (φ t).symm)
    (hD : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (φ q.1) q.2) (Icc 0 1 ×ˢ univ))
    (hadd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, φ t (p + (1, 0)) = φ t p + (1, 0))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, φ t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0, 1} : Set ℝ), φ t '' {p | p.2 = y} = {p | p.2 = y})
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (φ t) p).det = 1)
    (h₀ : ∀ x, (φ 1 ((φ 0).symm (x, 0))).1 < x) (h₁ : ∀ x, x < (φ 1 ((φ 0).symm (x, 1))).1) :
    ∃ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∃ q ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      p ≠ q ∧ φ 1 ((φ 0).symm p) = p ∧ φ 1 ((φ 0).symm q) = q := by
  obtain ⟨K, hK, z, z', hz, hz', hz0, hz'0, hne⟩ :=
    exists_periodic_stripTwistChain hφ hφs hD hadd hS hline hdet h₀ h₁
  -- The starting points of the two periodic chains are fixed points of `φ_1 ∘ φ_0⁻¹`; translate
  -- them into the fundamental domain.
  refine ⟨(Int.fract (z 0).1, (z 0).2), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hz0⟩,
    (Int.fract (z' 0).1, (z' 0).2), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hz'0⟩,
    fun h ↦ hne ?_, apply_symm_apply_fract hadd (apply_symm_apply_eq_of_periodic hK hz),
    apply_symm_apply_fract hadd (apply_symm_apply_eq_of_periodic hK hz')⟩
  rw [Prod.mk.injEq] at h
  simp only [Prod.map, id]
  rw [← AddCircle.coe_fract (z 0).1, ← AddCircle.coe_fract (z' 0).1, h.1, h.2]

end TauCeti
