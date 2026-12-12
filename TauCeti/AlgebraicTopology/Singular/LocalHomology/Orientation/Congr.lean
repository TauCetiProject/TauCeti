/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.DualLine

/-!
# Transport of orientation lines along linear equivalences

A continuous linear equivalence `e : E ≃L[ℝ] F` of real normed spaces is an isomorphism of pairs
`(E, E ∖ 0) ≅ (F, F ∖ 0)` (`ContinuousLinearEquiv.complZeroPairIso`), and `dim E = dim F`. So it
induces an isomorphism of the integral orientation lines
`o_E = H_(dim E)(E, E ∖ 0; ℤ) ≃ o_F = H_(dim F)(F, F ∖ 0; ℤ)`
(`ContinuousLinearEquiv.orientationModuleCongr`), and, after extending scalars to a commutative
ring `k` and dualizing, an isomorphism of the dual orientation lines `(k ⊗ o_E)^∨ ≅ (k ⊗ o_F)^∨`
(`TauCeti.dualOrientationModuleCongr`), the dual of the inverse of the scalar extension of
`e.orientationModuleCongr`. Both transports are compatible with identities, composition and
inverses.

The dual orientation lines of the obstruction spaces are the coefficients of the invariant chains
in Pardon's virtual cochain complexes. Obstruction spaces are often identified only up to a linear
equivalence, for instance `E_B ≃ E₁_(B₁) × E₂_(B₂)` for a product of implicit atlases, and these
transports carry coefficients along such identifications.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.1 (orientation lines).
-/

public section

noncomputable section

open CategoryTheory Module
open scoped TensorProduct

universe w

variable {E F G : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace ContinuousLinearEquiv

open TauCeti

/-- **Transport of orientation lines along a linear equivalence.** A continuous linear equivalence
`e : E ≃L[ℝ] F` induces `o_E ≃ o_F` on the integral orientation lines
`o_E = H_(dim E)(E, E ∖ 0; ℤ)`: the map of local homology at the origin induced by the isomorphism
of pairs `(E, E ∖ 0) ≅ (F, F ∖ 0)`, read in degree `dim F = dim E`. -/
def orientationModuleCongr (e : E ≃L[ℝ] F) : orientationModule E ≃ₗ[ℤ] orientationModule F :=
  (TopPair.singularHomologyMapIso (ModuleCat.of ℤ (ULift.{w} ℤ)) e.complZeroPairIso
      (finrank ℝ E) ≪≫
    (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularHomologyCongrDegreeIso
      (ModuleCat.of ℤ (ULift.{w} ℤ)) e.toLinearEquiv.finrank_eq).toLinearEquiv

/-- The transport of orientation lines along `e` is the map of local homology induced by `e`,
followed by the identification of the degrees `dim E = dim F`. -/
theorem orientationModuleCongr_apply (e : E ≃L[ℝ] F) (x : orientationModule E) :
    e.orientationModuleCongr x =
      ((TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularHomologyCongrDegreeIso
          (ModuleCat.of ℤ (ULift.{w} ℤ)) e.toLinearEquiv.finrank_eq).hom
        (TopPair.singularHomologyMap e.complZeroPairIso.hom (ModuleCat.of ℤ (ULift.{w} ℤ))
          (finrank ℝ E) x) :=
  (rfl)

/-- Transport along the identity is the identity. -/
@[simp]
theorem orientationModuleCongr_refl :
    (ContinuousLinearEquiv.refl ℝ E).orientationModuleCongr = LinearEquiv.refl ℤ _ := by
  ext x
  rw [orientationModuleCongr_apply, complZeroPairIso_refl, Iso.refl_hom,
    TopPair.singularHomologyMap_id, TopPair.singularHomologyCongrDegreeIso_hom, eqToHom_refl,
    ConcreteCategory.id_apply, ConcreteCategory.id_apply, LinearEquiv.refl_apply]

/-- Transport along a composite is the composite of the transports. -/
theorem orientationModuleCongr_trans (e : E ≃L[ℝ] F) (e' : F ≃L[ℝ] G) :
    (e.trans e').orientationModuleCongr =
      e.orientationModuleCongr.trans e'.orientationModuleCongr := by
  ext x
  simp only [LinearEquiv.trans_apply, orientationModuleCongr_apply,
    complZeroPairIso_trans, Iso.trans_hom, TopPair.singularHomologyMap_comp,
    TopPair.singularHomologyCongrDegreeIso_hom, ← ConcreteCategory.comp_apply, Category.assoc]
  -- The map induced by `e'` commutes with the identification of the degrees `dim E = dim F`.
  rw [← eqToHom_naturality_assoc
    (fun n ↦ TopPair.singularHomologyMap e'.complZeroPairIso.hom (ModuleCat.of ℤ (ULift.{w} ℤ)) n)
    e.toLinearEquiv.finrank_eq, eqToHom_trans]

/-- Transport along the inverse is the inverse of the transport. -/
theorem orientationModuleCongr_symm (e : E ≃L[ℝ] F) :
    e.symm.orientationModuleCongr = e.orientationModuleCongr.symm := by
  ext x
  rw [LinearEquiv.eq_symm_apply, ← LinearEquiv.trans_apply, ← orientationModuleCongr_trans,
    symm_trans_self, orientationModuleCongr_refl, LinearEquiv.refl_apply]

end ContinuousLinearEquiv

namespace TauCeti

variable (k : Type w) [CommRing k]

/-- **Transport of dual orientation lines along a linear equivalence.** A continuous linear
equivalence `e : E ≃L[ℝ] F` induces `(k ⊗ o_E)^∨ ≅ (k ⊗ o_F)^∨`: the dual of the inverse of the
scalar extension of the transport `o_E ≃ o_F` of `ContinuousLinearEquiv.orientationModuleCongr`.
It sends a functional `f` to the functional with value `f x` at the transport of `x`
(`TauCeti.dualOrientationModuleCongr_hom_apply`). -/
def dualOrientationModuleCongr (e : E ≃L[ℝ] F) :
    dualOrientationModule k E ≅ dualOrientationModule k F :=
  (LinearEquiv.baseChange ℤ k _ _ e.orientationModuleCongr).symm.dualMap.toModuleIso

/-- The transport of dual orientation lines along `e` sends a functional `f` to the functional
with value `f x` at the transport of `x`. -/
@[simp]
theorem dualOrientationModuleCongr_hom_apply (e : E ≃L[ℝ] F)
    (f : Dual k (k ⊗[ℤ] orientationModule E)) (x : k ⊗[ℤ] orientationModule E) :
    (dualOrientationModuleCongr k e).hom f
        (LinearEquiv.baseChange ℤ k _ _ e.orientationModuleCongr x) = f x := by
  simp [dualOrientationModuleCongr]

/-- The inverse of the transport of dual orientation lines along `e` sends a functional `f` to the
functional whose value at `x` is the value of `f` at the transport of `x`. -/
@[simp]
theorem dualOrientationModuleCongr_inv_apply (e : E ≃L[ℝ] F)
    (f : Dual k (k ⊗[ℤ] orientationModule F)) (x : k ⊗[ℤ] orientationModule E) :
    (dualOrientationModuleCongr k e).inv f x =
      f (LinearEquiv.baseChange ℤ k _ _ e.orientationModuleCongr x) := by
  simp [dualOrientationModuleCongr]

/-- Transport of dual orientation lines along the identity is the identity. -/
@[simp]
theorem dualOrientationModuleCongr_refl :
    dualOrientationModuleCongr k (ContinuousLinearEquiv.refl ℝ E) = Iso.refl _ :=
  Iso.ext <| ModuleCat.hom_ext <| LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ by
    -- The scalar extension of the identity `1 = LinearEquiv.refl` is the identity.
    have h : LinearEquiv.baseChange ℤ k _ _ (LinearEquiv.refl ℤ (orientationModule E)) =
        LinearEquiv.refl k _ :=
      LinearEquiv.baseChange_one ..
    rw [Iso.refl_hom, ModuleCat.hom_id, LinearMap.id_apply,
      ← dualOrientationModuleCongr_hom_apply k (ContinuousLinearEquiv.refl ℝ E) f x,
      ContinuousLinearEquiv.orientationModuleCongr_refl, h, LinearEquiv.refl_apply]

/-- Transport of dual orientation lines along a composite is the composite of the transports. -/
theorem dualOrientationModuleCongr_trans (e : E ≃L[ℝ] F) (e' : F ≃L[ℝ] G) :
    dualOrientationModuleCongr k (e.trans e') =
      dualOrientationModuleCongr k e ≪≫ dualOrientationModuleCongr k e' :=
  Iso.ext <| ModuleCat.hom_ext <| LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ by
    simp [dualOrientationModuleCongr, ContinuousLinearEquiv.orientationModuleCongr_trans,
      LinearEquiv.baseChange_trans]

/-- Transport of dual orientation lines along the inverse is the inverse of the transport. -/
@[simp]
theorem dualOrientationModuleCongr_symm (e : E ≃L[ℝ] F) :
    dualOrientationModuleCongr k e.symm = (dualOrientationModuleCongr k e).symm :=
  Iso.ext <| ModuleCat.hom_ext <| LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ by
    simp [dualOrientationModuleCongr, ContinuousLinearEquiv.orientationModuleCongr_symm,
      LinearEquiv.baseChange_symm]

end TauCeti
