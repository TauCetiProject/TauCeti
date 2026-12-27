/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.PoincareBirkhoffLift
public import TauCeti.Geometry.Symplectic.Annulus.Strip.Diffeomorph
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Geometry.Diffeomorphism.Rectangle.IsometricAtPoint
import TauCeti.Geometry.Symplectic.Annulus.Exp.Reduction
import TauCeti.Geometry.Symplectic.Annulus.PlaneIsotopy

/-!
# The strict annulus fixed-point theorem

Let `f` be a smooth diffeomorphism of the closed annulus `(ℝ / ℤ) × [0, 1]` which preserves a smooth
positive area form and each boundary circle, and let `F` be a lift of `f` to the strip
`ℝ × [0, 1]` which moves the two boundary lines strictly in opposite directions. The strict annulus
fixed-point theorem of Poincaré and Birkhoff says that `F` has two fixed points in the fundamental
domain `[0, 1) × (0, 1)` of the open annulus. No two points of this domain are deck translates of
each other, so these are lifts of two different fixed points of `f`. This file proves the theorem
(`TauCeti.IsPoincareBirkhoffLift.exists_ne_fixedPoints`). No monotone twist of `F` in the interior
and no nondegeneracy of the fixed points is assumed.

The theorem for the time-one map of an isotopy of the annulus
(`TauCeti.IsPoincareBirkhoffLift.exists_ne_fixedPoints_of_isotopy_strip`) is proved with the
generating functions of Conley and Zehnder. What is added here is that the isotopy always exists:
every smooth diffeomorphism of the closed annulus preserving orientation and each boundary circle is
isotopic to the identity through such diffeomorphisms, and the isotopy can be lifted so as to end at
any prescribed lift (`TauCeti.exists_isotopy_strip_eqOn`). Placing the annulus in the plane, with
the boundary circle `y = 1` bounding a disc about the origin, turns this into a statement about a
compactly supported diffeomorphism of the plane which is the identity near the origin
(`TauCeti.exists_diffeomorph_plane_forall_isotopy`). By Smale's theorem it is isotopic to the
identity, by an isotopy which rotates a small disc about the origin
(`TauCeti.exists_isotopy_eq_linearIsometryEquiv_of_finrank_eq_two`).

## Main results

* `TauCeti.exists_isotopy_strip_eqOn`: every lift to the strip of a smooth diffeomorphism of the
  closed annulus preserving orientation and each boundary circle is smoothly isotopic to the
  identity through such lifts.
* `TauCeti.IsPoincareBirkhoffLift.exists_ne_fixedPoints`: the strict annulus fixed-point theorem.
* `TauCeti.IsPoincareBirkhoffLift.exists_ne_fixedPoints_of_symm`: the same for a map which moves the
  lower boundary line to the right and the upper one to the left.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
* P. Le Calvez and J. Wang, *Some remarks on the Poincaré–Birkhoff theorem*, Proc. Amer. Math.
  Soc. 138 (2010), 703–715, Theorem 1.
* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626.
* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107,
  Theorem 6.4 (diffeomorphisms of the annulus).
-/

public section

open Set Topology
open scoped ContDiff

namespace TauCeti

/-- **Diffeomorphisms of the closed annulus are isotopic to the identity**, in lifted form. Let `f`
be a smooth map of the strip `S = ℝ × [0, 1]` into itself, injective with invertible differential,
commuting with the deck translation `(x, y) ↦ (x + 1, y)` and preserving each boundary line: a lift
of a smooth diffeomorphism of the closed annulus `(ℝ / ℤ) × [0, 1]` preserving orientation and each
boundary circle. Then there are maps `H t` of the plane, jointly smooth in `(t, p)`, with `H 0 = id`
and `H 1 = f` on `S`, each of which restricts to a lift of a diffeomorphism of the closed annulus
preserving each boundary circle. The isotopy ends at the given lift `f`, not only at a deck
translate of it. -/
theorem exists_isotopy_strip_eqOn {f : ℝ × ℝ → ℝ × ℝ}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Icc 0 1))
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, f (p + (1, 0)) = f p + (1, 0))
    (hmaps : MapsTo f (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn f (univ ×ˢ Icc 0 1))
    (hinv : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderivWithin ℝ f (univ ×ˢ Icc 0 1) p).IsInvertible)
    (h₀ : ∀ x : ℝ, (f (x, 0)).2 = 0) (h₁ : ∀ x : ℝ, (f (x, 1)).2 = 1) :
    ∃ H : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2) ∧ H 0 = id ∧
      EqOn (H 1) f (univ ×ˢ Icc 0 1) ∧ ∀ t, IsStripDiffeomorph (H t) := by
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := exists_diffeomorph_plane_forall_isotopy (n := ⊤) le_top
    (by simpa using hf) hdeck hmaps hinj hinv h₀ h₁
  have hsupp : HasCompactSupport fun w ↦ φ w - w :=
    .intro (isCompact_closedBall 0 1) fun w hw ↦
      sub_eq_zero.2 (hφ1 w (by simpa using (not_le.1 fun h ↦ hw (by simpa using h)).le))
  have hnear : ∀ᶠ w in 𝓝 0, φ w = w := by
    filter_upwards [Metric.closedBall_mem_nhds 0 (Real.exp_pos (-(2 * Real.pi)))] with w hw
    exact hφ0 w (by simpa using hw)
  obtain ⟨k, R, hk, -, -, ⟨ε, hε, hkε⟩, ⟨r, hr⟩, hk0, hk1⟩ :=
    exists_isotopy_eq_linearIsometryEquiv_of_finrank_eq_two Complex.finrank_real_complex φ hsupp
      hnear
  exact hφ ⊤ k r ε le_top le_rfl hk (congrFun (hk0 0 le_rfl)) (congrFun (hk1 1 le_rfl))
    (fun t _ w hw ↦ hr t w (by simpa using hw)) hε
    fun t _ w hw ↦ by simpa using congrArg norm (hkε t w hw)

namespace IsPoincareBirkhoffLift

variable {ρ : ℝ × ℝ → ℝ} {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

/-- **The strict annulus fixed-point theorem** (Poincaré, Birkhoff). Let `F` be the lift to the
strip `ℝ × [0, 1]` of a smooth diffeomorphism of the closed annulus `(ℝ / ℤ) × [0, 1]` which
preserves a smooth positive area form `ρ dx ∧ dy` and each boundary circle, and suppose that `F`
moves the lower boundary line strictly to the left and the upper one strictly to the right. Then `F`
has two fixed points in the fundamental domain `[0, 1) × (0, 1)`, which are distinct points of the
open annulus. -/
theorem exists_ne_fixedPoints (hF : IsPoincareBirkhoffLift ρ F) :
    ∃ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∃ q ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      p ≠ q ∧ F p = p ∧ F q = q := by
  have hS := hF.subset_source
  have hinv : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1,
      (fderivWithin ℝ F (univ ×ˢ Icc 0 1) p).IsInvertible := fun p hp ↦ by
    have hd := (F.differentiableAt_and_differentiableAt_symm_of_contDiffOn hF.contDiffOn
      hF.contDiffOn_symm (by simp) (hS hp)).1
    rw [hd.fderivWithin ((uniqueDiffOn_univ (E := ℝ)).prod uniqueDiffOn_Icc_zero_one p hp)]
    exact F.isInvertible_fderiv_of_contDiffOn hF.contDiffOn hF.contDiffOn_symm (by simp) (hS hp)
  obtain ⟨H, hHc, hH0, hH1, hH⟩ := exists_isotopy_strip_eqOn (hF.contDiffOn.mono hS) hF.add_fst
    hF.mapsTo (F.injOn.mono hS) hinv hF.snd_apply_mk_zero hF.snd_apply_mk_one
  exact hF.exists_ne_fixedPoints_of_isotopy_strip (H := H)
    (hHc.of_le (WithTop.coe_le_coe.2 (le_top (a := 5))))
    (fun t _ p _ ↦ by simpa using (hH t).add_int p 1) (fun t _ ↦ (hH t).bijOn)
    (fun t _ x ↦ ⟨(hH t).snd_mk_zero x, (hH t).snd_mk_one x⟩) (fun t _ ↦ (hH t).isInvertible)
    (fun p _ ↦ congrFun hH0 p) hH1

/-- **The strict annulus fixed-point theorem for the opposite boundary displacements.** If the
inverse of `F` is a Poincaré–Birkhoff lift, so that `F` moves the lower boundary line strictly to
the right and the upper one strictly to the left, then `F` has two fixed points in the fundamental
domain `[0, 1) × (0, 1)`. -/
theorem exists_ne_fixedPoints_of_symm (hF : IsPoincareBirkhoffLift ρ F.symm) :
    ∃ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∃ q ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      p ≠ q ∧ F p = p ∧ F q = q := by
  have hfix {p : ℝ × ℝ} (hp : p ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (h : F.symm p = p) :
      F p = p := by
    have hpT : p ∈ F.target := hF.subset_source ⟨mem_univ _, Ioo_subset_Icc_self hp.2⟩
    simpa only [h] using F.right_inv hpT
  obtain ⟨p, hp, q, hq, hpq, hFp, hFq⟩ := hF.exists_ne_fixedPoints
  exact ⟨p, hp, q, hq, hpq, hfix hp hFp, hfix hq hFq⟩

end IsPoincareBirkhoffLift

end TauCeti
