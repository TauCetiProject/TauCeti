/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.PLGroupoid.HalfSpacePushout

/-!
# Three- and four-dimensional PL half-space gluings

The native pushout atlas works with an identity attachment and with a nonaffine
tangential boundary reparametrization.
-/

noncomputable section

open Set
open scoped Manifold

namespace TauCeti

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def bend {n : ℕ} (i : Fin n) (a : ℝ) (x : Coordinates n) : Coordinates n :=
  x + (a * max 0 (EuclideanSpace.proj i x)) • EuclideanSpace.single i 1

private theorem bend_coord {n : ℕ} (i : Fin n) (a : ℝ) (x : Coordinates n) :
    EuclideanSpace.proj i (bend i a x) =
      EuclideanSpace.proj i x + a * max 0 (EuclideanSpace.proj i x) := by
  simp [bend, EuclideanSpace.proj]

private theorem continuous_bend {n : ℕ} (i : Fin n) (a : ℝ) : Continuous (bend i a) :=
  continuous_id.add ((continuous_const.mul (continuous_const.max
    (EuclideanSpace.proj i).continuous)).smul continuous_const)

private theorem bend_cancel {n : ℕ} (i : Fin n) (a b : ℝ) (ha : 0 ≤ 1 + a)
    (hab : a + b * (1 + a) = 0) (x : Coordinates n) : bend i b (bend i a x) = x := by
  have hmax : max 0 (EuclideanSpace.proj i (bend i a x)) =
      (1 + a) * max 0 (EuclideanSpace.proj i x) := by
    rw [bend_coord]
    by_cases hx : 0 ≤ EuclideanSpace.proj i x
    · rw [max_eq_right hx]
      have hsign : 0 ≤ EuclideanSpace.proj i x + a * EuclideanSpace.proj i x := by
        simpa only [add_mul, one_mul] using mul_nonneg ha hx
      rw [max_eq_right hsign, add_mul, one_mul]
    · have hx' := le_of_not_ge hx
      rw [max_eq_left hx', mul_zero, add_zero, max_eq_left hx', mul_zero]
  change bend i a x + (b * max 0 (EuclideanSpace.proj i (bend i a x))) •
    EuclideanSpace.single i 1 = x
  rw [hmax]
  unfold bend
  rw [add_assoc, ← add_smul]
  have hcoef : a * max 0 (EuclideanSpace.proj i x) +
      b * ((1 + a) * max 0 (EuclideanSpace.proj i x)) = 0 := by
    rw [← mul_assoc, ← add_mul, hab, zero_mul]
  rw [hcoef, zero_smul, add_zero]

/-- A homeomorphism which doubles the positive part of one coordinate
and fixes the negative part. -/
private def tangentialBend {n : ℕ} (i : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun := bend i 1
  invFun := bend i (-(1 / 2))
  left_inv := bend_cancel i 1 (-(1 / 2)) (by norm_num) (by norm_num)
  right_inv := bend_cancel i (-(1 / 2)) 1 (by norm_num) (by norm_num)
  continuous_toFun := continuous_bend i 1
  continuous_invFun := continuous_bend i (-(1 / 2))

private theorem isPLOn_bend {n : ℕ} (i : Fin n) (a : ℝ) :
    IsPLOn (bend i a) univ := by
  let L : Coordinates n →L[ℝ] ℝ := EuclideanSpace.proj i
  let u : Coordinates n := EuclideanSpace.single i 1
  let P : Set (Coordinates n) := {x | L x ≤ 0}
  let Q : Set (Coordinates n) := {x | (-L) x ≤ 0}
  have hP : IsConvexPolyhedron P := isConvexPolyhedron_setOf_le L.toContinuousAffineMap
  have hQ : IsConvexPolyhedron Q := isConvexPolyhedron_setOf_le (-L).toContinuousAffineMap
  refine isPLOn_of_inter_of_inter hP hQ (fun x _ => ?_) ?_ ?_
  · rcases le_total (L x) 0 with hx | hx
    · exact Or.inl hx
    · exact Or.inr (by simpa [Q] using hx)
  · refine (isPLOn_id (univ ∩ P)).congr ?_
    intro x hx
    have hx' : x.ofLp i ≤ 0 := hx.2
    simp [bend, max_eq_left hx']
  · let A : Coordinates n →L[ℝ] Coordinates n :=
      ContinuousLinearMap.id ℝ (Coordinates n) + a • L.smulRight u
    refine (isPLOn_continuousAffineMap A.toContinuousAffineMap (univ ∩ Q)).congr ?_
    intro x hx
    have hx' : 0 ≤ x.ofLp i := by simpa [Q, L] using hx.2
    change bend i a x = A x
    simp [bend, A, u, L, max_eq_right hx', mul_smul]

/-- The tangential bend is PL on both sides of its coordinate hyperplane. -/
private theorem isPLMap_tangentialBend {n : ℕ} (i : Fin n) :
    IsPLMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (tangentialBend i) :=
  isPLMap_iff_isPLOn_univ.mpr (isPLOn_bend i 1)

private theorem tangentialBend_nonaffine {n : ℕ} (i : Fin n) :
    ¬ ∃ A : Coordinates n →ᴬ[ℝ] Coordinates n, ∀ x, tangentialBend i x = A x := by
  let u : Coordinates n := EuclideanSpace.single i 1
  change ¬ ∃ A : Coordinates n →ᴬ[ℝ] Coordinates n, ∀ x, bend i 1 x = A x
  apply not_exists_continuousAffineMap_eq (x := u) (y := -u)
  intro h
  have hc := congrArg (EuclideanSpace.proj i) h
  simp only [map_add, map_smul, bend_coord, map_neg] at hc
  norm_num [u, EuclideanSpace.proj] at hc

open _root_.TauCeti.EuclideanHalfSpace

private abbrev HalfSpaceBoundary (n : ℕ) :=
  (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1))

private theorem standardDouble (n : ℕ) :
    let c := PLCollar.euclideanHalfSpace n
    let e := Homeomorph.refl (HalfSpaceBoundary n)
    let := c.chartedSpace c e
    HasGroupoid (BoundaryPushout e) (PLGroupoid (𝓡 (n + 1))) := by
  let c := PLCollar.euclideanHalfSpace n
  exact c.hasGroupoid_PLGroupoid_chartedSpace c (Homeomorph.refl (HalfSpaceBoundary n))
    isPLMap_id

/-- A nonaffine tangential attachment of the standard Euclidean half-space boundary. -/
public def bentHalfSpaceBoundary {n : ℕ} (i : Fin n) :
    (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1)) ≃ₜ
      (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1)) :=
  let b := (boundaryDiffeomorph (n := n) (k := ⊤)).toHomeomorph
  (b.trans (tangentialBend i)).trans b.symm

/-- The attachment used by the bent pushout is nonaffine in the boundary chart. -/
public theorem bentHalfSpaceBoundary_nonaffine {n : ℕ} (i : Fin n) :
    let b := (boundaryDiffeomorph (n := n) (k := ⊤)).toHomeomorph
    ¬ ∃ A : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x, b (bentHalfSpaceBoundary i (b.symm x)) = A x := by
  let b := (boundaryDiffeomorph (n := n) (k := ⊤)).toHomeomorph
  change ¬ ∃ A : Coordinates n →ᴬ[ℝ] Coordinates n,
    ∀ x, b (bentHalfSpaceBoundary i (b.symm x)) = A x
  rintro ⟨A, hA⟩
  apply tangentialBend_nonaffine i
  refine ⟨A, fun x => ?_⟩
  simpa [bentHalfSpaceBoundary, b] using hA x

private theorem isPLMap_bentHalfSpaceBoundary {n : ℕ} (i : Fin n) :
    IsPLMap (𝓡 n) (𝓡 n) (bentHalfSpaceBoundary i) := by
  let b := (boundaryDiffeomorph (n := n) (k := ⊤)).toHomeomorph
  have hb : IsPLMap (𝓡 n) (𝓡 n) b := isPLMap_boundaryDiffeomorph n
  have hb' := hb.symm (ModelWithCorners.isConvexPolyhedron_range (𝓡 n))
  exact hb'.comp ((isPLMap_tangentialBend i).comp hb)

private theorem standardBentPushout {n : ℕ} (i : Fin n) :
    let c := PLCollar.euclideanHalfSpace n
    let e := bentHalfSpaceBoundary i
    let := c.chartedSpace c e
    HasGroupoid (BoundaryPushout e) (PLGroupoid (𝓡 (n + 1))) := by
  let c := PLCollar.euclideanHalfSpace n
  exact c.hasGroupoid_PLGroupoid_chartedSpace c (bentHalfSpaceBoundary i)
    (isPLMap_bentHalfSpaceBoundary i)

/-- The PL double of the standard three-dimensional half-space. -/
public theorem hasGroupoid_doubleHalfSpace3 :
    let c := PLCollar.euclideanHalfSpace 2
    let e := Homeomorph.refl ((𝓡∂ 3).boundary (EuclideanHalfSpace 3))
    let := c.chartedSpace c e
    HasGroupoid (BoundaryPushout e) (PLGroupoid (𝓡 3)) :=
  standardDouble 2

/-- The PL double of the standard four-dimensional half-space. -/
public theorem hasGroupoid_doubleHalfSpace4 :
    let c := PLCollar.euclideanHalfSpace 3
    let e := Homeomorph.refl ((𝓡∂ 4).boundary (EuclideanHalfSpace 4))
    let := c.chartedSpace c e
    HasGroupoid (BoundaryPushout e) (PLGroupoid (𝓡 4)) :=
  standardDouble 3

/-- The three-dimensional half-space pushout along a nonaffine tangential attachment. -/
public theorem hasGroupoid_bentHalfSpacePushout3 :
    let c := PLCollar.euclideanHalfSpace 2
    let e := bentHalfSpaceBoundary (0 : Fin 2)
    let := c.chartedSpace c e
    HasGroupoid (BoundaryPushout e) (PLGroupoid (𝓡 3)) :=
  standardBentPushout (0 : Fin 2)

/-- The four-dimensional half-space pushout along a nonaffine tangential attachment. -/
public theorem hasGroupoid_bentHalfSpacePushout4 :
    let c := PLCollar.euclideanHalfSpace 3
    let e := bentHalfSpaceBoundary (0 : Fin 3)
    let := c.chartedSpace c e
    HasGroupoid (BoundaryPushout e) (PLGroupoid (𝓡 4)) :=
  standardBentPushout (0 : Fin 3)

end TauCeti
