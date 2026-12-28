/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.HalfSpace
public import TauCeti.Geometry.Manifold.PLGroupoid.BoundaryPushout
public import TauCeti.Geometry.Manifold.PLGroupoid.Collar

/-!
# The standard PL collar of a Euclidean half-space
-/

open Function Set Topology
open scoped Manifold

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

noncomputable section

variable (n : ℕ)

/-- The linear coordinate identification of the model boundary is a PL map. -/
public theorem isPLMap_boundaryDiffeomorph :
    IsPLMap (𝓡 n) (𝓡 n) (boundaryDiffeomorph (n := n) (k := ⊤)) := by
  rw [isPLMap_iff_forall_isPLMapAt]
  intro p
  rw [isPLMapAt_iff]
  refine ⟨(boundaryDiffeomorph (n := n) (k := ⊤)).continuous.continuousAt, ?_⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    id_comp, comp_id, chartAt_self_eq, OpenPartialHomeomorph.refl_apply]
  have hread : (boundaryDiffeomorph (n := n) (k := ⊤)) ∘
      (chartAt (EuclideanSpace ℝ (Fin n)) p).symm = id := by
    funext z
    simp only [Function.comp_apply, chartAt_boundary_symm_apply, boundaryDiffeomorph_apply,
      boundaryProj_boundaryParam, id_eq]
  rw [hread]
  exact (ContinuousAffineMap.id ℝ (EuclideanSpace ℝ (Fin n))).isPLWithinAt univ _

private theorem isPLMap_collarDiffeomorph :
    IsPLMap ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1))
      (collarDiffeomorph (k := ⊤) n) := by
  rw [isPLMap_iff_forall_isPLMapAt]
  intro p
  rw [isPLMapAt_iff]
  refine ⟨(collarDiffeomorph (k := ⊤) n).continuous.continuousAt, ?_⟩
  have hp (q : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1) :
      chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) p q = q := by
    change (chartAt _ p.1 q.1, chartAt _ p.2 q.2) = q
    simp [chartAt_self_eq]
  have hpsymm : ((chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))
      p).symm : _ → _) = id := by
    funext q
    change ((chartAt _ p.1).symm q.1, (chartAt _ p.2).symm q.2) = q
    simp [chartAt_self_eq]
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, hp, hpsymm, id_comp]
  exact (isPLOn_collarDiffeomorph n).isPLWithinAt (mem_range_self p)

private theorem isPLMap_normalIioOpens_val :
    IsPLMap (𝓡∂ 1) (𝓡∂ 1) (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1) := by
  rw [isPLMap_iff_forall_isPLMapAt]
  intro t
  simpa only [Function.comp_id] using
    (isPLMapAt_opens_val_comp_iff (id : normalIioOpens 1 → normalIioOpens 1) t).2
      (isPLMap_id.isPLMapAt t)

/-- The standard open collar of the model half-space, viewed as a PL collar. -/
public def PLCollar.euclideanHalfSpace : PLCollar n (EuclideanHalfSpace (n + 1)) := by
  let c := SmoothCollar.euclideanHalfSpace n ⊤
  let cHomeo := c.diffeomorphOpensRange.toHomeomorph
  have hPL : IsPLMap ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c := by
    have hread : (collarDiffeomorph (k := ⊤) n) ∘
        Prod.map (boundaryDiffeomorph (k := ⊤)) Subtype.val = c := by
      funext p
      rcases p with ⟨x, t⟩
      exact (SmoothCollar.euclideanHalfSpace_apply (n := n) (k := ⊤) (x, t)).symm
    rw [← hread]
    exact (isPLMap_collarDiffeomorph n).comp
      ((isPLMap_boundaryDiffeomorph n).prodMap isPLMap_normalIioOpens_val)
  have hHomeo : IsPLMap ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) cHomeo := by
    rw [isPLMap_iff_forall_isPLMapAt] at hPL ⊢
    intro p
    apply (isPLMapAt_opens_val_comp_iff (V := c.opensRange) cHomeo p).1
    have hread : Subtype.val ∘ cHomeo = c := funext c.coe_diffeomorphOpensRange_apply
    rw [hread]
    exact hPL p
  exact
    { image := c.opensRange
      homeomorph := cHomeo
      isPL := hHomeo
      apply_zero := fun x => (c.coe_diffeomorphOpensRange_apply _).trans (c.apply_zero x) }

end

end TauCeti
