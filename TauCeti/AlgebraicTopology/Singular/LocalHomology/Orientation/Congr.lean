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
(`TauCeti.orientationModuleCongr`), compatible with identities and composition, and, after
extending scalars to a commutative ring `k` and dualizing, an isomorphism of the dual orientation
lines `(k ⊗ o_E)^∨ ≅ (k ⊗ o_F)^∨` (`TauCeti.dualOrientationModuleCongr`), the dual of the inverse
of the scalar extension of `orientationModuleCongr e`.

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

namespace TauCeti

variable {E F G : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Relative singular homology maps commute with the identifications of equal degrees. -/
private theorem singularHomologyMap_comp_eqToHom {P P' : TopPair.{w}} (f : P ⟶ P') {m n p : ℕ}
    (h : m = n) (h' : m = p) (h'' : n = p) :
    P.singularHomologyMap f (ModuleCat.of ℤ (ULift.{w} ℤ)) m ≫
        eqToHom (congrArg (P'.singularHomology (ModuleCat.of ℤ (ULift.{w} ℤ))) h') =
      eqToHom (congrArg (P.singularHomology (ModuleCat.of ℤ (ULift.{w} ℤ))) h) ≫
        P.singularHomologyMap f (ModuleCat.of ℤ (ULift.{w} ℤ)) n ≫
          eqToHom (congrArg (P'.singularHomology (ModuleCat.of ℤ (ULift.{w} ℤ))) h'') := by
  subst h h'
  simp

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
    orientationModuleCongr e x =
      ((TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularHomologyCongrDegreeIso
          (ModuleCat.of ℤ (ULift.{w} ℤ)) e.toLinearEquiv.finrank_eq).hom
        (TopPair.singularHomologyMap e.complZeroPairIso.hom (ModuleCat.of ℤ (ULift.{w} ℤ))
          (finrank ℝ E) x) :=
  (rfl)

/-- Transport along the identity is the identity. -/
@[simp]
theorem orientationModuleCongr_refl :
    orientationModuleCongr (ContinuousLinearEquiv.refl ℝ E) = LinearEquiv.refl ℤ _ := by
  ext x
  rw [orientationModuleCongr_apply, ContinuousLinearEquiv.complZeroPairIso_refl, Iso.refl_hom,
    TopPair.singularHomologyMap_id, TopPair.singularHomologyCongrDegreeIso_hom, eqToHom_refl]
  rfl

/-- Transport along a composite is the composite of the transports. -/
theorem orientationModuleCongr_trans (e : E ≃L[ℝ] F) (e' : F ≃L[ℝ] G) :
    orientationModuleCongr (e.trans e') =
      (orientationModuleCongr e).trans (orientationModuleCongr e') := by
  ext x
  simp only [LinearEquiv.trans_apply, orientationModuleCongr_apply,
    ContinuousLinearEquiv.complZeroPairIso_trans, Iso.trans_hom, TopPair.singularHomologyMap_comp,
    TopPair.singularHomologyCongrDegreeIso_hom, ← ConcreteCategory.comp_apply, Category.assoc]
  rw [singularHomologyMap_comp_eqToHom e'.complZeroPairIso.hom e.toLinearEquiv.finrank_eq
    (e.trans e').toLinearEquiv.finrank_eq e'.toLinearEquiv.finrank_eq]

variable (k : Type w) [CommRing k]

/-- **Transport of dual orientation lines along a linear equivalence.** A continuous linear
equivalence `e : E ≃L[ℝ] F` induces `(k ⊗ o_E)^∨ ≅ (k ⊗ o_F)^∨`: the dual of the inverse of the
scalar extension of the transport `o_E ≃ o_F` of `TauCeti.orientationModuleCongr`. It sends a
functional `f` to the functional with value `f x` at the transport of `x`
(`TauCeti.dualOrientationModuleCongr_hom_apply`). -/
def dualOrientationModuleCongr (e : E ≃L[ℝ] F) :
    dualOrientationModule k E ≅ dualOrientationModule k F :=
  (LinearEquiv.baseChange ℤ k _ _ (orientationModuleCongr e)).symm.dualMap.toModuleIso

/-- The transport of dual orientation lines along `e` sends a functional `f` to the functional
with value `f x` at the transport of `x`. -/
@[simp]
theorem dualOrientationModuleCongr_hom_apply (e : E ≃L[ℝ] F)
    (f : Dual k (k ⊗[ℤ] orientationModule E)) (x : k ⊗[ℤ] orientationModule E) :
    (dualOrientationModuleCongr k e).hom f
        (LinearEquiv.baseChange ℤ k _ _ (orientationModuleCongr e) x) = f x := by
  simp [dualOrientationModuleCongr]

end TauCeti
