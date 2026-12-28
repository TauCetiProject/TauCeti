/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
import TauCeti.AlgebraicTopology.Sphere.Puncture
import TauCeti.Geometry.Diffeomorphism.OrientationPreserving
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Sphere.Connected

/-!
# Orientation signs of fixed-point-free sphere diffeomorphisms

On a positive-dimensional unit sphere, a fixed-point-free `C¹` diffeomorphism has
orientation sign `(-1)^(n+1)` (`orientationSign_sphere_eq_neg_one_pow_of_forall_ne_self`).
A nonidentity element of a free `C¹` action has this sign
(`orientationSign_smul_sphere_of_ne_one`), so a free `C¹` action in odd dimension
preserves every orientation (`isOrientationPreservingAt_smul_sphere`). This gives
orientation descent in `Sphere/Quotient.lean`.

The argument uses `ContinuousMap.homotopic_of_forall_ne_neg`, the homological degree,
and `Manifold.Orientation.orientationSign_neg_sphere`, whose smooth mapping degree
counterpart is `Manifold.Orientation.degree_neg_sphere`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 1.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Metric Module
open scoped ContDiff Manifold

namespace TauCeti.Manifold.Orientation

variable {n : ℕ}

section HomologicalDegree

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

private theorem orientationSign_sphere_succ_of_forall_ne_self
    [Fact (finrank ℝ E = n + 1 + 1)]
    (o : Orientation (𝓡 (n + 1)) S (Fin (n + 1)))
    (f : S ≃ₘ^1⟮𝓡 (n + 1), 𝓡 (n + 1)⟯ S)
    (hf : ∀ x, f x ≠ x) (x : S) :
    orientationSign o o f x = (-1) ^ (n + 1 + 1) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ (n + 1)
  have := connectedSpace_sphere (E := E) (n + 1)
  let a : S ≃ₘ^1⟮𝓡 (n + 1), 𝓡 (n + 1)⟯ S :=
    LinearIsometryEquiv.unitSphereDiffeomorph (LinearIsometryEquiv.neg ℝ) 1
  have ha : (a : S → S) = fun y ↦ -y := by
    funext y
    exact Subtype.ext (LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply
      (m := 1) (LinearIsometryEquiv.neg ℝ) y)
  obtain ⟨H⟩ : ContinuousMap.Homotopic f.toHomeomorph.toContinuousMap
      a.toHomeomorph.toContinuousMap := by
    apply ContinuousMap.homotopic_of_forall_ne_neg
    intro y hy
    apply hf y (Subtype.ext ?_)
    simpa only [Homeomorph.coe_toContinuousMap, Diffeomorph.coe_toHomeomorph, ha,
      coe_neg_sphere, neg_neg] using hy
  have h : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  let oH := o.toHomologicalOrientation h
  calc
    orientationSign o o f x = oH.degree oH h f.toHomeomorph.toContinuousMap :=
      (f.homologicalDegree_eq_orientationSign h o x).symm
    _ = oH.degree oH h a.toHomeomorph.toContinuousMap :=
      oH.degree_eq_of_homotopy oH h h H H.continuous.isProperMap
    _ = orientationSign o o a x := a.homologicalDegree_eq_orientationSign h o x
    _ = (-1) ^ (n + 1 + 1) := by rw [ha, orientationSign_neg_sphere]

end HomologicalDegree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (finrank ℝ E = n + 1)]

local notation "S" => sphere (0 : E) 1

/-- At every point of a positive-dimensional unit sphere, a fixed-point-free `C¹`
diffeomorphism has orientation sign `(-1)^(n+1)`. -/
theorem orientationSign_sphere_eq_neg_one_pow_of_forall_ne_self [NeZero n]
    (o : Orientation (𝓡 n) S (Fin n)) (f : S ≃ₘ^1⟮𝓡 n, 𝓡 n⟯ S)
    (hf : ∀ x, f x ≠ x) (x : S) :
    orientationSign o o f x = (-1) ^ (n + 1) := by
  obtain _ | n := n
  · exact (NeZero.ne 0 rfl).elim
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ (n + 1)
  have := connectedSpace_sphere (E := E) (n + 1)
  let F := EuclideanSpace ℝ (Fin (n + 1 + 1))
  have hF : finrank ℝ F = n + 1 + 1 := finrank_euclideanSpace_fin
  have : Fact (finrank ℝ F = n + 1 + 1) := ⟨hF⟩
  let L : E ≃ₗᵢ[ℝ] F := ((stdOrthonormalBasis ℝ E).reindex
    (finCongr (Fact.out : finrank ℝ E = n + 1 + 1))).repr
  let e := LinearIsometryEquiv.unitSphereDiffeomorph (n := n + 1) (k := n + 1) L 1
  let g := (e.symm.trans f).trans e
  have hcomp : (g ∘ e : S → sphere (0 : F) 1) = e ∘ f := by
    funext y
    simp only [g, Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.symm_apply_apply]
  have hg (y : sphere (0 : F) 1) : g y ≠ y := by
    obtain ⟨z, rfl⟩ := e.surjective y
    exact fun hy ↦ hf z (e.injective ((congrFun hcomp z).symm.trans hy))
  let p := (finBasisOfFinrankEq ℝ F hF).orientation.sphereOrientation
  let q := p.pullback e.contMDiff (fun _ ↦ e.isInvertible_mfderiv one_ne_zero) p.card_eq
  have hpres := p.isOrientationPreservingAt_pullback e.contMDiff
    (fun _ ↦ e.isInvertible_mfderiv one_ne_zero) p.card_eq
  have hleft := e.orientationSign_comp_diffeomorph one_ne_zero q p p g x
  have hright := orientationSign_comp (o := q) (o' := q) (o'' := p)
    (f := f) (g := e) (x := x)
    (e.contMDiff.mdifferentiableAt one_ne_zero) (f.contMDiff.mdifferentiableAt one_ne_zero)
  rw [hcomp, orientationSign_of_isOrientationPreservingAt (hpres x), mul_one] at hleft
  rw [orientationSign_of_isOrientationPreservingAt (hpres (f x)), one_mul] at hright
  exact (orientationSign_self_eq o q).trans <| hright.symm.trans <|
    hleft.trans (orientationSign_sphere_succ_of_forall_ne_self p g hg (e x))

variable {G : Type*} [Group G] [MulAction G (sphere (0 : E) 1)]
  [IsCancelSMul G (sphere (0 : E) 1)] [ContMDiffConstSMul (𝓡 n) 1 G (sphere (0 : E) 1)]

/-- A nonidentity element of a free `C¹` sphere action has sign `(-1)^(n+1)`. -/
theorem orientationSign_smul_sphere_of_ne_one [NeZero n]
    (o : Orientation (𝓡 n) S (Fin n)) {g : G} (hg : g ≠ 1) (x : S) :
    orientationSign o o (g • ·) x = (-1) ^ (n + 1) := by
  rw [← Diffeomorph.coe_constSmul (I := 𝓡 n) (n := 1) g]
  apply orientationSign_sphere_eq_neg_one_pow_of_forall_ne_self o _ _ x
  intro y hy
  rw [Diffeomorph.constSmul_apply] at hy
  exact hg (IsCancelSMul.eq_one_of_smul hy)

/-- A free `C¹` action on an odd-dimensional unit sphere preserves every orientation. -/
theorem isOrientationPreservingAt_smul_sphere (hn : Odd n)
    (o : Orientation (𝓡 n) S (Fin n)) (g : G) (x : S) :
    IsOrientationPreservingAt o o (g • ·) x := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  by_cases hg : g = 1
  · subst g
    have h : (fun y : S ↦ (1 : G) • y) = id := funext fun y ↦ one_smul G y
    rw [h]
    exact isOrientationPreservingAt_id o x
  exact orientationSign_eq_one_iff.mp
    ((orientationSign_smul_sphere_of_ne_one o hg x).trans hn.add_one.neg_one_pow)

end TauCeti.Manifold.Orientation
