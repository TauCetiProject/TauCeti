/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel.PointMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Quotient.FieldPoints
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints.ProjModel

/-!
# The isogeny of a cyclic quotient on Weierstrass models

Transport the projection to pointed projective models and identify its kernel on affine points.
-/

public section

open CategoryTheory MonObj AlgebraicGeometry WeierstrassCurve WeierstrassCurve.Affine TauCeti

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

universe u

variable {K : Type u} [Field K] [DecidableEq K]
  {E : EllipticCurveGeom (Spec (.of K))} {I : E.carrier.IdealSheafData} {N : ℕ}

namespace SubgroupQuotient

variable [IsAlgClosed K] (Q : E.SubgroupQuotient I) (h : E.IsCyclicSubgroup I N)

include h in
/-- The projection of the geometric cyclic quotient over an algebraically closed field
with `N` invertible is an algebraic isogeny on Weierstrass models, with a cyclic kernel of order
`N`. -/
theorem exists_weierstrassIsogeny (hN : (N : K) ≠ 0) :
    ∃ (W V : WeierstrassCurve K) (_ : W.IsElliptic) (_ : V.IsElliptic)
        (e : W.projModel ≅ E.carrier) (d : V.projModel ≅ Q.carrier)
        (φ : Isogeny W.toAffine V.toAffine),
      e.hom ≫ Q.π = φ.toProjModelHom.hom ≫ d.hom ∧ IsAddCyclic φ.ker ∧ Nat.card φ.ker = N ∧
        (Scheme.ΓSpecIso (.of K)).hom E.j = W.j ∧
        (Scheme.ΓSpecIso (.of K)).hom
          (Q.toEllipticCurveGeom Q.nonempty_pointedWeierstrassAtlas_of_field).j = V.j ∧
        e.hom ≫ E.structureMap = W.projModelOver ∧ W.projModelZero ≫ e.hom = E.zero ∧
        d.hom ≫ Q.structureMap = V.projModelOver ∧ V.projModelZero ≫ d.hom = Q.zero := by
  obtain ⟨P, hP, hgen⟩ := Q.exists_generator_kernel h hN
  obtain ⟨W, _, e, b, he, he0, heJ, heb⟩ := exists_iso_projModel_with_points E
  obtain ⟨V, _, d, _, hd, hd0, hdJ, _⟩ := exists_iso_projModel_with_points
    (Q.toEllipticCurveGeom Q.nonempty_pointedWeierstrassAtlas_of_field)
  -- The exposed definition of toEllipticCurveGeom uses the carrier, structure map and
  -- zero section of Q. Retype d and its identities so they compose directly with Q.π.
  change V.projModel ≅ Q.carrier at d
  change d.hom ≫ Q.structureMap = V.projModelOver at hd
  change V.projModelZero ≫ d.hom = Q.zero at hd0
  let f := e.hom ≫ Q.π ≫ d.inv
  let _ : f.IsOver (Spec (.of K)) := ⟨by simp [f, over_projModel, ← hd, he]⟩
  let m : W.projModelCurve ⟶ V.projModelCurve := {hom := f}
  have h0 : W.projModelZero ≫ m.hom = V.projModelZero := by
    dsimp only [m, f]
    rw [reassoc_of% he0, reassoc_of% Q.zero_π,
      ← hd0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let φ := Isogeny.equivProjModelHom.symm ⟨m, h0⟩
  have hm : φ.toProjModelHom = m := by
    rw [← Isogeny.coe_equivProjModelHom_apply]
    exact congrArg Subtype.val (Isogeny.equivProjModelHom.apply_symm_apply ⟨m, h0⟩)
  have hcomm : e.hom ≫ Q.π = φ.toProjModelHom.hom ≫ d.hom := by
    simp [hm, m, f]
  let v := Point.equivBaseChangeSelf W.toAffine
  let p := (b P).toAdd
  have hkill (x : W.toAffine.Point) : v x ∈ φ.ker ↔
      (b.symm (.ofAdd x)).left ≫ Q.π = Q.zero := by
    rw [Isogeny.mem_ker_iff_comp_toProjModelHom_eq_projModelZero, heb, Category.assoc, hcomm,
      ← Category.assoc, ← hd0, cancel_mono]
  have hp : v p ∈ φ.ker := by
    apply (hkill p).mpr
    have hbp : b.symm (.ofAdd p) = P := by simp [p]
    rw [hbp, hgen]
    exact ⟨0, Nat.pos_of_ne_zero (fun e ↦ hN (by rw [e, Nat.cast_zero])), by simp⟩
  have hk : φ.ker = AddSubgroup.zmultiples (v p) := by
    apply le_antisymm _ (AddSubgroup.zmultiples_le.mpr hp)
    intro x hx
    obtain ⟨x, rfl⟩ := v.surjective x
    obtain ⟨n, _, hn⟩ := (hgen _).mp ((hkill x).mp hx)
    have ht := congrArg (fun a ↦ (b a).toAdd) hn
    have hx' : x = (n + 1) • p := by simpa [p] using ht
    rw [hx', map_nsmul]
    exact (AddSubgroup.zmultiples (v p)).nsmul_mem (AddSubgroup.mem_zmultiples _) _
  have hcard : Nat.card φ.ker = N := by
    rw [hk, Nat.card_zmultiples, v.addOrderOf_eq]
    exact (b.orderOf_eq P).trans hP
  have hcyc : IsAddCyclic φ.ker := by rw [hk]; infer_instance
  exact ⟨W, V, inferInstance, inferInstance, e, d, φ, hcomm, hcyc, hcard, heJ, hdJ,
    he, he0, hd, hd0⟩

end SubgroupQuotient

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
