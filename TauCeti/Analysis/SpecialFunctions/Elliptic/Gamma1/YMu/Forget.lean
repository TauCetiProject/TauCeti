/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Forget
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YMu.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Basic

/-!
# Change of level under the uniformisation of the multiplicatively marked curve

Let `4 ≤ d` and `d ∣ N`, and fix representing objects for the multiplicative level problems
at levels `N` and `d` over `ℂ`. Projection from the quotient by `Γ₁(N)` to the quotient by `Γ₁(d)`
corresponds under the complex uniformisations to the morphism `Y_μ(N) → Y_μ(d)` restricting
the marking.
This identifies the analytic and algebraic maps used to forget an auxiliary level.

The markings themselves are compatible for all positive levels with `d ∣ N`. We use
`UpperHalfPlane.restrict_muMarkedWeierstrassCurve` to compare the embeddings on the same
Weierstrass equation before passing to classifying points.
-/

public section

open UpperHalfPlane CongruenceSubgroup CategoryTheory AlgebraicGeometry MulAction Opposite
  WeierstrassCurve
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ModuliProblem

variable {d N : ℕ} [NeZero d] [NeZero N]

namespace UpperHalfPlane

/-- Restricting the standard marking of the complex torus to `μ_d` gives its standard marking
at level `d`. -/
@[simp]
theorem multiplicativeLevelForget_app_muMarking (z : ℍ) (h : d ∣ N) :
    (multiplicativeLevelForget h).app _ (z.muMarking N) = z.muMarking d := by
  have hmark (m : ℕ) [NeZero m] :
      let β := multiplicativeLevelEquiv z.periodPair.weierstrassCurve.toEllObj (z.muMarking m)
      @MuMarkedWeierstrassCurve.mk ℂ _ m _ z.periodPair.weierstrassCurve _ β.val
        β.property.1 β.property.2 = z.muMarkedWeierstrassCurve m := by
    let β := multiplicativeLevelEquiv z.periodPair.weierstrassCurve.toEllObj (z.muMarking m)
    obtain ⟨_, _⟩ := β.property
    apply (z.mk_eq_muMarkedWeierstrassCurve_iff m β.val).mpr
    rw [← toEllipticCurveGeomPointsMulEquiv_symm_ofAdd_coe_multiplicativeLevelEquivExactOrder,
      coe_multiplicativeLevelEquivExactOrder_muMarking]
  apply (multiplicativeLevelEquiv _).injective
  apply Subtype.ext
  rw [multiplicativeLevelEquiv_multiplicativeLevelForget_app]
  have he := z.restrict_muMarkedWeierstrassCurve h
  rw [← hmark N, ← hmark d] at he
  simpa only [MuMarkedWeierstrassCurve.restrict, MuMarkedWeierstrassCurve.mk_inj] using he

end UpperHalfPlane

namespace TauCeti

/-- **The uniformisation of `Y_μ` is natural in the level.** The projection on analytic
quotients is the map on complex points induced by forgetting part of the marking. -/
theorem gamma1QuotientHomeomorphYMuPoints_map_of_le (hd : 4 ≤ d) (hdN : d ∣ N)
    {Y Z : EllObj (Spec (.of ℂ))}
    (hY : (multiplicativeLevel (Spec (.of ℂ)) N).RepresentableBy Y)
    (hZ : (multiplicativeLevel (Spec (.of ℂ)) d).RepresentableBy Z)
    (q : orbitRel.Quotient (Gamma1 N) ℍ) :
    gamma1QuotientHomeomorphYMuPoints hd hZ
        (Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le
          (Gamma1_le_Gamma1_of_dvd hdN)) q) =
      SchemePointTopology.map (hY.homOfNatTrans hZ (multiplicativeLevelForget hdN)).base
        (EllObj.Hom.base_structureMap _)
        (gamma1QuotientHomeomorphYMuPoints (hd.trans (Nat.le_of_dvd (NeZero.pos N) hdN)) hY q) := by
  induction q using Quotient.inductionOn with
  | h z =>
    rw [Setoid.map_of_le_mk, gamma1QuotientHomeomorphYMuPoints_mk,
      gamma1QuotientHomeomorphYMuPoints_mk, hY.map_classifyingPoint,
      multiplicativeLevelForget_app_muMarking]

end TauCeti
