/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Homogenize.Roots
public import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
public import TauCeti.FieldTheory.RealClosure.Discs
import Mathlib.FieldTheory.Perfect

/-!
# The roots of the interval transform and the three circles

For a polynomial `f` of degree `n` over a real closed field `R` and `a, b ∈ R`, the transform
`T = (1 + y) ^ n f((a + b y)/(1 + y))` is `Polynomial.homogSubst f n !![b, a; 1, 1]`; its sign
variations bound the number of roots of `f` between `a` and `b` (Basu–Pollack–Roy,
Proposition 10.27). This file locates the roots of `T` in `R[i] = QuadraticAlgebra R (-1) 0` from
those of `f`, which is the geometric half of the theorem of three circles (Basu–Pollack–Roy,
Theorem 10.44):

* `TauCeti.re_neg_of_mem_roots_map_homogSubst`: if no root of `f` in `R[i]` lies in the closed
  disc with diameter the segment between `a` and `b`, every root of `T` in `R[i]` has negative
  real part;
* `TauCeti.exists_roots_map_homogSubst_eq_cons`: if `f` is squarefree, `f(a) f(b) ≠ 0` and
  exactly one root of `f` in `R[i]` lies in the two circumscribed discs, then the roots of `T` in
  `R[i]` are one positive element of `R` together with roots `w` with `Re w < 0` and
  `(Im w)² < 3 (Re w)²`, which lie in the interior of the sector of half-angle `π/3` about the
  negative real axis.

Both results apply the imported theorem `Polynomial.roots_map_homogSubst_natDegree_eq_map_div`
with `L = R[i]`: if `b` is not a root of `f`, the roots of `T` in `R[i]` are the images of the
roots of `f` in `R[i]` under the Möbius map `z ↦ (z - a)/(b - z)`, with multiplicity.
The descriptions of the two regions under this map are
`TauCeti.notMem_diameterDisc_iff_re_div_neg` and `TauCeti.notMem_circumscribedDiscs_iff`. No order
between `a` and `b` is assumed, and in the first statement `a = b` is allowed: then `T` is
`f(a) (1 + y) ^ n` and its roots are `-1`.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer,
  2006, Proposition 10.27, p. 361, and Theorem 10.44 with its proof, pp. 371–372.
-/

public section

namespace TauCeti

open Polynomial QuadraticAlgebra
open scoped RealClosure

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **The first circle.** If no root of `f` in `R[i]` lies in the closed disc with diameter the
segment between `a` and `b`, then every root in `R[i]` of the transform
`(1 + y) ^ n f((a + b y)/(1 + y))`, `n = natDegree f`, has negative real part. -/
theorem re_neg_of_mem_roots_map_homogSubst {f : R[X]} {a b : R}
    (h : ∀ z ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots, z ∉ diameterDisc a b)
    {w : QuadraticAlgebra R (-1) 0}
    (hw : w ∈ ((f.homogSubst f.natDegree !![b, a; 1, 1]).map
      (algebraMap R (QuadraticAlgebra R (-1) 0))).roots) :
    w.re < 0 := by
  rw [roots_map_homogSubst_natDegree_eq_map_div _
    (IsAlgClosed.card_roots_map_eq_natDegree_of_injective f (algebraMap R _).injective)
    fun hb ↦ h _ hb (by simp), Multiset.mem_map] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  exact notMem_diameterDisc_iff_re_div_neg.mp (h z hz)

/-- **The two circumscribed circles.** If `f` is squarefree, `f(a) ≠ 0`, `f(b) ≠ 0` and exactly
one root of `f` in `R[i]` lies in the circumscribed discs on the segment between `a` and `b`,
then the roots in `R[i]` of the transform `(1 + y) ^ n f((a + b y)/(1 + y))`,
`n = natDegree f`, counted with multiplicity, are one positive element `c` of `R` and roots `w`
with `Re w < 0` and `(Im w)² < 3 (Re w)²`. -/
theorem exists_roots_map_homogSubst_eq_cons {f : R[X]} (hf : Squarefree f) {a b : R}
    (ha : f.eval a ≠ 0) (hb : f.eval b ≠ 0)
    (h : ∃! z, z ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots ∧
      z ∈ circumscribedDiscs a b) :
    ∃ c : R, 0 < c ∧ ∃ s : Multiset (QuadraticAlgebra R (-1) 0),
      ((f.homogSubst f.natDegree !![b, a; 1, 1]).map
          (algebraMap R (QuadraticAlgebra R (-1) 0))).roots = algebraMap R _ c ::ₘ s ∧
        ∀ w ∈ s, w.re < 0 ∧ w.im ^ 2 < 3 * w.re ^ 2 := by
  obtain ⟨z₀, ⟨hz₀, hz₀D⟩, huniq⟩ := h
  have hf0 : f ≠ 0 := hf.ne_zero
  have hmap0 := map_ne_zero (f := algebraMap R (QuadraticAlgebra R (-1) 0)) hf0
  have hreal (x : R) : algebraMap R (QuadraticAlgebra R (-1) 0) x ∈
      (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots ↔ f.eval x = 0 := by
    rw [mem_roots_map hf0, eval₂_at_apply, map_eq_zero]
  -- The conjugate of `z₀` is also a root in the discs, so `z₀` is a real point `x`.
  have hstar : star z₀ ∈ (f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots := by
    rw [mem_roots hmap0, IsRoot.def, eval_map_algebraMap] at hz₀ ⊢
    rw [← starAlgEquiv_apply, aeval_algHom_apply, hz₀, map_zero]
  have him : z₀.im = 0 := by
    have := congrArg QuadraticAlgebra.im
      (huniq _ ⟨hstar, star_mem_circumscribedDiscs_iff.mpr hz₀D⟩)
    rw [im_star] at this
    linarith
  have hz₀x : z₀ = algebraMap R _ z₀.re := QuadraticAlgebra.ext (by simp) (by simp [him])
  have hfx : f.eval z₀.re = 0 := (hreal _).mp (hz₀x ▸ hz₀)
  -- The real root lies strictly between `a` and `b`, so its image is positive.
  have hc : 0 < (z₀.re - a) / (b - z₀.re) := by
    have hxa : z₀.re ≠ a := fun e ↦ ha (e ▸ hfx)
    have hxb : z₀.re ≠ b := fun e ↦ hb (e ▸ hfx)
    rcases Set.mem_uIcc.mp (algebraMap_mem_circumscribedDiscs_iff.mp (hz₀x ▸ hz₀D)) with
      ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact div_pos (sub_pos.mpr (h₁.lt_of_ne hxa.symm)) (sub_pos.mpr (h₂.lt_of_ne hxb))
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (h₂.lt_of_ne hxa)) (sub_neg.mpr
        (h₁.lt_of_ne hxb.symm))
  refine ⟨_, hc, ((f.map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots.erase z₀).map
    fun z ↦ (z - algebraMap R _ a) / (algebraMap R _ b - z), ?_, ?_⟩
  · rw [roots_map_homogSubst_natDegree_eq_map_div _
      (IsAlgClosed.card_roots_map_eq_natDegree_of_injective f (algebraMap R _).injective)
      fun h ↦ hb ((hreal b).mp h)]
    conv_lhs => rw [← Multiset.cons_erase hz₀, Multiset.map_cons]
    rw [map_div₀, map_sub, map_sub, ← hz₀x]
  · -- The other roots are simple roots different from `z₀`, hence outside the discs.
    have hnodup := nodup_roots ((PerfectField.separable_iff_squarefree.mpr hf).map
      (f := algebraMap R (QuadraticAlgebra R (-1) 0)))
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
    obtain ⟨hzz₀, hz⟩ := hnodup.mem_erase_iff.mp hz
    exact notMem_circumscribedDiscs_iff.mp fun hzD ↦ hzz₀ (huniq z ⟨hz, hzD⟩)

end TauCeti
