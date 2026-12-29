/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.PLGroupoid.Gluing.Boundary.HalfSpace

/-!
# Three- and four-dimensional PL half-space gluings

The native pushout atlas works with an identity attachment and with a nonaffine
tangential boundary reparametrization: `TauCeti.doubleRight` applied to one boundary coordinate.
-/

noncomputable section

open Set
open scoped Manifold

namespace TauCeti

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Coordinates split into the `i`-th coordinate and the remaining ones. -/
private def splitAt {n : ℕ} (i : Fin n) : Coordinates n ≃L[ℝ] ℝ × ({j // j ≠ i} → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    ((EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.trans
      { Equiv.piSplitAt i (fun _ => ℝ) with
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

/-- The homeomorphism `TauCeti.doubleRight` applied to the `i`-th coordinate: it doubles the
positive part of that coordinate and fixes the others. -/
private def tangentialBend {n : ℕ} (i : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (splitAt i).toHomeomorph.trans
    ((doubleRight.prodCongr (Homeomorph.refl _)).trans (splitAt i).toHomeomorph.symm)

private theorem tangentialBend_apply {n : ℕ} (i : Fin n) (x : Coordinates n) :
    tangentialBend i x = (splitAt i).symm (Prod.map doubleRight id (splitAt i x)) :=
  (rfl)

/-- The tangential bend is PL: it is `doubleRight` in one coordinate, conjugated by a linear
coordinate change. -/
private theorem isPLMap_tangentialBend {n : ℕ} (i : Fin n) :
    IsPLMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (tangentialBend i) := by
  have hD : IsPLOn doubleRight univ := by
    simpa only [mfld_simps] using ((mem_PLGroupoid_iff 𝓘(ℝ, ℝ)).1 doubleRight_mem_PLGroupoid).1
  have hDi : IsPLOn (Prod.map doubleRight id) (univ : Set (ℝ × ({j // j ≠ i} → ℝ))) := by
    simpa only [univ_prod_univ] using hD.prodMap (isPLOn_id univ)
  refine isPLMap_iff_isPLOn_univ.2 <|
    ((isPLOn_continuousAffineMap
      (splitAt i).symm.toContinuousLinearMap.toContinuousAffineMap univ).comp
      (hDi.comp (isPLOn_continuousAffineMap
        (splitAt i).toContinuousLinearMap.toContinuousAffineMap univ) (subset_univ _))
      (subset_univ _)).congr fun x _ => ?_
  rw [tangentialBend_apply]
  rfl

/-- The tangential bend agrees with no affine map: restricted to the `i`-th coordinate axis it
would give an affine representative of `doubleRight`. -/
private theorem tangentialBend_nonaffine {n : ℕ} (i : Fin n) :
    ¬ ∃ A : Coordinates n →ᴬ[ℝ] Coordinates n, ∀ x, tangentialBend i x = A x := by
  rintro ⟨A, hA⟩
  let axis : ℝ →ᴬ[ℝ] Coordinates n :=
    ((splitAt i).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ ℝ ({j // j ≠ i} → ℝ))).toContinuousAffineMap
  let coord : Coordinates n →ᴬ[ℝ] ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ({j // j ≠ i} → ℝ)).comp
      (splitAt i).toContinuousLinearMap).toContinuousAffineMap
  refine not_exists_continuousAffineMap_eq_doubleRight ⟨coord.comp (A.comp axis), fun t => ?_⟩
  change doubleRight t = (splitAt i (A ((splitAt i).symm (t, 0)))).1
  rw [← hA, tangentialBend_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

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
