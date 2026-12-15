/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Geometry.Symplectic.Annulus.Block.AreaPreserving
public import TauCeti.Geometry.Symplectic.Annulus.TwistFactorization
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Data.Nat.Cast.Order.Field
import TauCeti.Data.ZMod.Two
import TauCeti.Logic.Equiv.Set
import TauCeti.Topology.Instances.AddCircle.Annulus
import TauCeti.Topology.MetricSpace.Thickening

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

A second version, `TauCeti.exists_ne_fixedPoints_of_isotopy`, treats a family from the identity
(`φ_0` is the identity on the strip) whose maps are only homeomorphisms of the plane which are `C³`
with `C³` inverses and commute with the deck translation on a collar `ℝ × J` of the strip, with
derivatives jointly continuous over the closed strip. The lifts, starting at the identity on the
strip, of an area-preserving isotopy of the annulus from the identity with this regularity are such
a family; continuity of the maps themselves in the time variable is not assumed. If the time-one
map `φ_1` moves the lower boundary line `ℝ × {0}` strictly to the left and the upper boundary line
`ℝ × {1}` strictly to the right, it has two fixed points in `[0, 1) × (0, 1)`. Here the twist signs
of the factors `N_j` are first obtained on the closed strip
(`TauCeti.exists_pos_forall_fderiv_stripTwistChain_two_mul_apply_fst_pos_and_neg`). Being `C³` and
twisting negatively are open conditions invariant under the deck translation, so they hold on an
open set containing the strip and invariant under the integer translations, and such a set contains
a band `ℝ × J'` (`IsCompact.exists_univ_prod_thickening_subset_open`).

## Main results

* `TauCeti.exists_ne_fixedPoints_apply_symm_of_det_eq_one`: the endpoint of an area-preserving
  isotopy of the closed annulus which displaces the two boundary circles strictly in opposite
  directions has two fixed points in the interior of the annulus which are not deck translates of
  each other.
* `TauCeti.exists_ne_fixedPoints_of_isotopy`: the time-one map of an area-preserving family of the
  annulus from the identity, regular only near the strip, displacing the boundary circles strictly
  in opposite directions, has two fixed points in `[0, 1) × (0, 1)`. The hypotheses ask for joint
  continuity of the derivatives only, not of the maps, in the time variable; regular isotopies
  (their lifts, starting at the identity on the strip) are a special case.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
* P. Le Calvez and J. Wang, *Some remarks on the Poincaré–Birkhoff theorem*, Proc. Amer. Math.
  Soc. 138 (2010), 703–715, Theorem 1.
-/

public section

open Filter Function Set
open scoped AddConstMap ContDiff Topology

namespace TauCeti

variable {φ : ℝ → ℝ × ℝ ≃ₜ ℝ × ℝ} {c : ℝ} {K : ℕ}

/-! ### The twist chain of a path of diffeomorphisms of the plane -/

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

omit hφ hφs hD in
/-- **A common collar.** If every `φ_t`, `t ∈ [0, 1]`, commutes with the deck translation and maps
the strip onto itself, then for finitely many times `j / K`, `j < K`, there is a collar
`(-δ, 1 + δ)` such that every point with height in the collar is the image under `φ (j / K)` of a
point of height in `[-1, 2]`. -/
private theorem exists_pos_collar
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, φ t '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1) (K : ℕ) :
    ∃ δ > 0, ∀ j < K, ∀ q : ℝ × ℝ, q.2 ∈ Ioo (-δ) (1 + δ) →
      ∃ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 2 ∧ φ (j / K) p = q := by
  have ht (j : ℕ) (hj : j < K) : (j : ℝ) / K ∈ Icc (0 : ℝ) 1 :=
    unitInterval.div_mem (by positivity) (by positivity) (by exact_mod_cast hj.le)
  set T := ⋂ j ∈ Finset.range K, φ (j / K) '' (univ ×ˢ Ioo (-1 : ℝ) 2)
  have hT : IsOpen T := isOpen_biInter_finset fun j _ ↦
    (φ _).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  -- `T` is invariant under the integer translations, since every `φ (j / K)` commutes with them.
  have hper (x y : ℝ) (k : ℤ) (hxy : (x, y) ∈ T) : (x + k, y) ∈ T := by
    simp only [T, mem_iInter, Finset.mem_range] at hxy ⊢
    intro j hj
    obtain ⟨p, hp, hpq⟩ := hxy j hj
    let G : (ℝ × ℝ) →+c[((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))] (ℝ × ℝ) :=
      ⟨φ (j / K), hadd _ (ht j hj)⟩
    refine ⟨p + k • ((1 : ℝ), (0 : ℝ)), ⟨mem_univ _, by simpa using hp.2⟩, ?_⟩
    refine (AddConstMapClass.map_add_zsmul G p k).trans ?_
    rw [AddConstMap.coe_mk, hpq]
    ext <;> simp
  have hsT : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T := by
    intro x hx
    simp only [T, mem_iInter, Finset.mem_range]
    intro j hj
    have hx' : x ∈ φ (j / K) '' (univ ×ˢ Icc 0 1) := by rwa [hS _ (ht j hj)]
    exact image_mono (prod_mono subset_rfl (Icc_subset_Ioo (by norm_num) (by norm_num))) hx'
  obtain ⟨δ, hδ, hδT⟩ := isCompact_Icc.exists_univ_prod_thickening_subset_open hT hper hsT
  refine ⟨δ, hδ, fun j hj q hq₂ ↦ ?_⟩
  have hq : q ∈ T := hδT ⟨mem_univ _, by rwa [Real.thickening_Icc hδ zero_le_one, zero_sub]⟩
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
  obtain ⟨δ, hδ, hcollar⟩ := exists_pos_collar hadd hS (N + 1)
  refine ⟨N + 1, N.succ_pos, δ, hδ, fun j hj q hq ↦ ?_⟩
  obtain ⟨p, hp, hpq⟩ := hcollar j hj q hq
  have hs : (j : ℝ) / ((N + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    unitInterval.div_mem (by positivity) (by positivity) (by exact_mod_cast hj.le)
  have ht : ((j : ℝ) + 1) / ((N + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    unitInterval.div_mem (by positivity) (by positivity) (by exact_mod_cast hj)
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
  -- `φ_1 ∘ φ_0⁻¹` commutes with the deck translation, since `φ_0` and `φ_1` do.
  have h0 : Semiconj (φ 0) (· + ((1 : ℝ), (0 : ℝ))) (· + (1, 0)) :=
    hadd 0 (left_mem_Icc.2 zero_le_one)
  have h1 : Semiconj (φ 1) (· + ((1 : ℝ), (0 : ℝ))) (· + (1, 0)) :=
    hadd 1 (right_mem_Icc.2 zero_le_one)
  have hG (q : ℝ × ℝ) : (φ 1 ∘ (φ 0).symm) (q + (1, 0)) = (φ 1 ∘ (φ 0).symm) q + (1, 0) :=
    h1.comp_left (h0.inverse_left (φ 0).left_inv (φ 0).right_inv) q
  let G : (ℝ × ℝ) →+c[((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))] (ℝ × ℝ) := ⟨_, hG⟩
  have hfract : ((Int.fract p.1, p.2) : ℝ × ℝ) = p + (-⌊p.1⌋) • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp [Int.fract, sub_eq_add_neg]
  have := AddConstMapClass.map_add_zsmul G p (-⌊p.1⌋)
  rw [AddConstMap.coe_mk, comp_apply, comp_apply] at this
  rw [hfract, this, hp]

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
      (fun k _ ↦ (stripTwistChain_injective k).injOn)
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

variable {J : Set ℝ}

/-! ### The factors of the twist chain on a band, for maps regular near the strip -/

section BandCollar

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
  have hs : (j : ℝ) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_div_mem_Icc hj.le
  have ht : ((j : ℝ) + 1) / K ∈ Icc (0 : ℝ) 1 := Nat.cast_add_one_div_mem_Icc hj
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
    refine ⟨isOpen_inter_preimage_fderiv hA (by norm_num) (fun q hq ↦ (hAq q hq 0).2.1)
      (isOpen_lt (continuous_fst.comp
        (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))).continuous) continuous_const),
      fun q hq k ↦ ⟨(hAq q hq.1 k).1, ?_⟩, fun q hq ↦ ⟨⟨h01 hq.2, ?_⟩, hneg j hj q hq⟩⟩
    · have hev : ∀ᶠ r in 𝓝 q, stripTwistChain φ 1 K (2 * j) (r + ((k : ℝ), 0)) =
          stripTwistChain φ 1 K (2 * j) r + ((k : ℝ), 0) :=
        eventually_of_mem (hA.mem_nhds hq.1) fun r hr ↦ (hAq r hr k).2.2
      rw [fderiv_add_eq_of_eventually_apply_add_eq_add hev]
      exact hq.2
    · exact h01 (Equiv.symm_apply_mem_of_image_eq (hS _ (Nat.cast_div_mem_Icc hj.le)) hq).2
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

end BandCollar

/-! ### Boundary displacement and periodic chains of an isotopy from the identity -/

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
private theorem stripClosingDefect_stripTwistChain (hK : 0 < K)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0, 1} : Set ℝ), φ t '' {p | p.2 = y} = {p | p.2 = y})
    {y : ℝ} (hy : y ∈ ({0, 1} : Set ℝ)) (x : ℝ) :
    stripClosingDefect (stripTwistChain φ c K) (2 * K) x (fun _ ↦ y) = (φ 1 (x, y)).1 - x := by
  have hy01 : (x, y) ∈ univ ×ˢ Icc (0 : ℝ) 1 := by
    rcases hy with rfl | rfl <;> simp
  rw [stripClosingDefect_stripTwistChain_const hK hline hy, symm_apply_zero_eq h0 hy01]

/-- **A periodic chain of the twist chain starts at a fixed point.** If `z_(k+1) = F_k(z_k)` for
the `2 K` factors of the twist chain, indices taken modulo `2 K`, and `z_0` lies in the strip, then
`z_0` is a fixed point of the time-one map. -/
private theorem apply_one_eq_of_periodic (hK : 0 < K) {z : ZMod (2 * K) → ℝ × ℝ}
    (hz : ∀ k : ZMod (2 * K), stripTwistChain φ c K k.val (z k) = z (k + 1))
    (hz0 : z 0 ∈ univ ×ˢ Icc (0 : ℝ) 1) : φ 1 (z 0) = z 0 := by
  have h := apply_symm_apply_eq_of_periodic hK hz
  rwa [symm_apply_zero_eq h0 hz0] at h

end Chain

/-- **Two periodic chains of the twist chain.** Suppose the factors `N_j` of the twist chain of an
area-preserving isotopy from the identity are `C³`, commute with the deck translation and twist
negatively on a band `ℝ × J'`, and are increasing in the position on the strip. If the time-one map
displaces the boundary lines strictly in opposite directions, the twist chain has two periodic
chains whose initial points are distinct points of the open annulus. -/
private theorem exists_periodic_stripTwistChain_of_band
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
    (fun k _ ↦ (stripTwistChain_injective k).injOn)
    (fun k hk x ↦ stripTwistChain_apply_snd hline hk (by simp) x)
    (fun k hk x ↦ stripTwistChain_apply_snd hline hk (by simp) x) (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [Pi.zero_def, stripClosingDefect_stripTwistChain h0 hK hline (by simp) x, sub_neg]
    exact hlt₀ x
  · rw [Pi.one_def, stripClosingDefect_stripTwistChain h0 hK hline (by simp) x, sub_pos]
    exact hlt₁ x

/-! ### The theorem for a family from the identity, regular near the strip -/

/-- **Two fixed points of the time-one map of an area-preserving family of the annulus.** Let
`t ↦ φ_t`, `t ∈ [0, 1]`, be homeomorphisms of the plane, `C³` with `C³` inverses on a band `ℝ × J`
over an open set `J ⊇ [0, 1]` and commuting with the deck translation `(x, y) ↦ (x + 1, y)` there,
with derivatives jointly continuous in `(t, p)` over the closed strip, mapping the strip
`ℝ × [0, 1]` and each of its boundary lines onto itself, preserving the area form `dx ∧ dy` on
the strip, and with `φ_0` the identity on the strip. The lifts, starting at the identity on the
strip, of an area-preserving isotopy of the closed annulus from the identity with this regularity
satisfy these hypotheses. They are weaker than an isotopy: only the derivatives are assumed
continuous in `t`, not the maps themselves, so the family need not be continuous in time. If `φ_1`
moves the lower boundary line strictly to the left and the upper one strictly to the right, then
`φ_1` has two fixed points in `[0, 1) × (0, 1)`, distinct points of the annulus. -/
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
  obtain ⟨z, z', hz, hz', hz0, hz0', hne⟩ := exists_periodic_stripTwistChain_of_band hS hline hdet
    h0 hlt₀ hlt₁ hK hJ' hJ'c h01' hband fun j hj q hq ↦ (hsignN j hj q hq).1
  -- The two periodic chains start at fixed points; translate them into `[0, 1) × (0, 1)`.
  have hfix := apply_one_eq_of_periodic h0 hK (fun k ↦ (hz k).2)
    ⟨mem_univ _, (hz 0).1⟩
  have hfix' := apply_one_eq_of_periodic h0 hK (fun k ↦ (hz' k).2)
    ⟨mem_univ _, (hz' 0).1⟩
  have hdeck₁ := hdeck 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨p, hp, hp₂, hpfix, hpc⟩ := exists_fst_mem_Ico_apply_eq_self_of_apply_add_on_band hdeck₁
    (h01 (Ioo_subset_Icc_self hz0)) hfix
  obtain ⟨q, hq, hq₂, hqfix, hqc⟩ := exists_fst_mem_Ico_apply_eq_self_of_apply_add_on_band hdeck₁
    (h01 (Ioo_subset_Icc_self hz0')) hfix'
  refine ⟨p, ⟨hp, hp₂ ▸ hz0⟩, q, ⟨hq, hq₂ ▸ hz0'⟩, fun hpq ↦ hne ?_, hpfix, hqfix⟩
  rw [← hpc, ← hqc, hpq]

end TauCeti
