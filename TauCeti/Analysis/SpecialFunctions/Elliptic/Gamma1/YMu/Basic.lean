/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.YOnePoints
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Fricke.Marking
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.Homeomorph
public import TauCeti.Topology.Algebra.PointTopology.Scheme.BaseChange

/-!
# The uniformisation of `Y_μ(N)`

Let `N ≥ 4`, and let `Y` be an elliptic curve over a `ℂ`-scheme representing the multiplicative
level problem over `ℂ`, so that its base is the moduli scheme `Y_μ(N)` of pairs `(E, α)` with
`α : μ_N ↪ E[N]` a closed immersion of group schemes. For `z ∈ ℍ` the curve `E_z = ℂ / (ℤ z + ℤ)`
carries the marking `α_z` with `α_z(exp(2πi/N)) = 1/N` (`UpperHalfPlane.muMarking`). Sending `z` to
the point of `Y_μ(N)` classifying `(E_z, α_z)` induces the uniformisation

`u_μ : Γ₁(N) \ ℍ ≃ₜ Y_μ(N)(ℂ)`,

a homeomorphism for the topology of complex points (`TauCeti.gamma1QuotientHomeomorphYMuPoints`).
It is the uniformisation `u₁` of `Y₁(N)` followed by the inverse of the comparison
`v_ζ : Y_μ(N)(ℂ) ≃ₜ Y₁(N)(ℂ)`, `(E, α) ↦ (E, α(ζ))`, for `ζ = exp(2πi/N)`
(`TauCeti.yMuPointsHomeomorphYOnePoints`). It does not depend on the representing object `Y`, as it
is characterised by the pairs that its values classify: a pair `(W, α)` is classified by `u_μ(z)`
exactly when `(W, α(ζ))` is isomorphic to `(E_z, 1/N)`.

The quotient of `E_z` by the point `1/N` carries a marking by `μ_N`, whose image is the kernel of
the dual isogeny (`UpperHalfPlane.quotientMarking`). The point of `Y_μ(N)` classifying this quotient
with its marking is `u_μ(-1/(N z))`, the value of `u_μ` at the image of `z` under the Fricke
involution of `Γ₁(N) \ ℍ`.

## Main definitions

* `UpperHalfPlane.muMarking`: the multiplicative level structure `α_z` of `E_z`.
* `UpperHalfPlane.quotientMuMarking`: the multiplicative level structure of the quotient of `E_z` by
  the point `1/N`.
* `TauCeti.yMuPointsHomeomorphYOnePoints`: the comparison `v_ζ` on complex points.
* `TauCeti.gamma1QuotientHomeomorphYMuPoints`: the uniformisation `u_μ` as a homeomorphism.

## Main results

* `TauCeti.classifyingPoint_eq_gamma1QuotientHomeomorphYMuPoints_mk_iff`: the pairs classified by
  `u_μ(z)`.
* `TauCeti.gamma1QuotientHomeomorphYMuPoints_mk`: `u_μ(z)` classifies `(E_z, α_z)`.
* `TauCeti.gamma1QuotientHomeomorphYMuPoints_smul`: `u_μ` commutes with the diamond operators.
* `TauCeti.gamma1QuotientHomeomorphYMuPoints_gamma1QuotientFricke_mk`: `u_μ(-1/(N z))` classifies
  the quotient of `E_z` by `1/N` with its dual marking.

## References

* N. M. Katz, *p-adic interpolation of real analytic Eisenstein series*, Ann. of Math. 104 (1976),
  Chapter II, for the multiplicative markings `μ_N ↪ E[N]` over `ℂ`.
* M. Fütterer, *Motivic p-adic L-functions for families of modular forms*, doctoral thesis,
  Heidelberg, 2018, Chapter II §3.4, for the quotient isogeny and its marking.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §1.5.
-/

public noncomputable section

open UpperHalfPlane CongruenceSubgroup CategoryTheory AlgebraicGeometry MulAction Opposite
  WeierstrassCurve

open scoped MatrixGroups

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ModuliProblem
  TauCeti.SchemePointTopology

/-! ### The markings -/

namespace UpperHalfPlane

variable (N : ℕ) [NeZero N] (z : ℍ)

/-- **The multiplicative level structure `α_z` of `E_z`**: the closed immersion of group schemes
`μ_N ↪ E_z[N]` with `α_z(exp(2πi/N)) = 1/N`. -/
def muMarking : (multiplicativeLevel (Spec (.of ℂ)) N).obj
    (op z.periodPair.weierstrassCurve.toEllObj) :=
  (z.periodPair.weierstrassCurve.multiplicativeLevelEquivExactOrder
    (Complex.isPrimitiveRoot_exp N (NeZero.ne N))).symm
      ⟨z.periodPair.weierstrassPoint (1 / N), z.addOrderOf_weierstrassPoint_one_div⟩

/-- The marking `α_z` takes the value `1/N` at `exp(2πi/N)`. -/
@[simp]
theorem coe_multiplicativeLevelEquivExactOrder_muMarking :
    (z.periodPair.weierstrassCurve.multiplicativeLevelEquivExactOrder
      (Complex.isPrimitiveRoot_exp N (NeZero.ne N)) (z.muMarking N)).val =
        z.periodPair.weierstrassPoint (1 / N) := by
  rw [muMarking, Equiv.apply_symm_apply]

/-- **The multiplicative level structure of the quotient of `E_z` by the point `1/N`**: the closed
immersion of group schemes with values the points of `UpperHalfPlane.quotientMarking`, whose image
is the kernel of the dual isogeny. -/
def quotientMuMarking : (multiplicativeLevel (Spec (.of ℂ)) N).obj
    (op (z.quotientPeriodPair N).weierstrassCurve.toEllObj) :=
  ((z.quotientPeriodPair N).weierstrassCurve.multiplicativeLevelPointsEquiv
    (Nat.cast_ne_zero.mpr (NeZero.ne N))).symm
      ⟨(AddSubgroup.subtype _).comp (z.quotientMarking N).toAddMonoidHom,
        Subtype.val_injective.comp (z.quotientMarking N).injective⟩

/-- On points, `UpperHalfPlane.quotientMuMarking` is `UpperHalfPlane.quotientMarking`. -/
@[simp]
theorem multiplicativeLevelPointsEquiv_quotientMuMarking_apply
    (ξ : Additive (rootsOfUnity N ℂ)) :
    ((z.quotientPeriodPair N).weierstrassCurve.multiplicativeLevelPointsEquiv
      (Nat.cast_ne_zero.mpr (NeZero.ne N)) (z.quotientMuMarking N)).val ξ =
        (z.quotientMarking N ξ).val := by
  simp [quotientMuMarking]

/-- The marking of the quotient takes the value `-z/N` at `exp(2πi/N)`. -/
@[simp]
theorem coe_multiplicativeLevelEquivExactOrder_quotientMuMarking :
    ((z.quotientPeriodPair N).weierstrassCurve.multiplicativeLevelEquivExactOrder
      (Complex.isPrimitiveRoot_exp N (NeZero.ne N)) (z.quotientMuMarking N)).val =
        (z.quotientPeriodPair N).weierstrassPoint (-z / N) := by
  rw [coe_multiplicativeLevelEquivExactOrder,
    multiplicativeLevelPointsEquiv_quotientMuMarking_apply, coe_quotientMarking_exp]

end UpperHalfPlane

namespace TauCeti

variable {N : ℕ} [NeZero N] (hN : 4 ≤ N) {Y : EllObj (Spec (.of ℂ))}
  (h : (multiplicativeLevel (Spec (.of ℂ)) N).RepresentableBy Y)

/-! ### The uniformisation -/

/-- **The comparison `v_ζ : Y_μ(N)(ℂ) ≃ₜ Y₁(N)(ℂ)`**, `(E, α) ↦ (E, α(ζ))`, on complex points, for
`N ≥ 4` and `ζ = exp(2πi/N)`: composition with
`TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelToYOne`. Here `Y₁(N)` is a scheme over
`ℤ` through `Spec ℤ[A, B][Δ⁻¹]`. -/
def yMuPointsHomeomorphYOnePoints :
    Points (R := ℂ) Y.structureMap ≃ₜ Points (R := ℂ) (UniversalTate.yOneι.{0} N ≫
      Spec.algebraMap ℤ (ULift.{0} UniversalTate.Ring)) :=
  pointsBaseChangeHomeomorph (isPullback_multiplicativeLevelToYOne_algebraMap
    (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection hN h)

/-- The comparison `v_ζ` acts on complex points by composition with the morphism `v_ζ`. -/
@[simp]
theorem yMuPointsHomeomorphYOnePoints_apply_val (x : Points (R := ℂ) Y.structureMap) :
    (yMuPointsHomeomorphYOnePoints hN h x).val = x.val ≫ multiplicativeLevelToYOne
      (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection hN h := by
  rw [yMuPointsHomeomorphYOnePoints, coe_pointsBaseChangeHomeomorph,
    pointsBaseChangeEquiv_apply_val]

/-- **The uniformisation of `Y_μ(N)`.** For `N ≥ 4` and any elliptic curve `Y` representing the
multiplicative level problem over `ℂ`, the homeomorphism `u_μ : Γ₁(N) \ ℍ ≃ₜ Y_μ(N)(ℂ)` sending
the orbit of `z` to the point classifying `(E_z, α_z)`, where `α_z(exp(2πi/N)) = 1/N`
(`TauCeti.gamma1QuotientHomeomorphYMuPoints_mk`). -/
def gamma1QuotientHomeomorphYMuPoints :
    orbitRel.Quotient (Gamma1 N) ℍ ≃ₜ Points (R := ℂ) Y.structureMap :=
  (gamma1QuotientHomeomorphYOnePoints N hN).trans (yMuPointsHomeomorphYOnePoints hN h).symm

/-- **`v_ζ⁻¹ ∘ u₁ = u_μ`** on complex points, for `ζ = exp(2πi/N)`. -/
@[simp]
theorem yMuPointsHomeomorphYOnePoints_symm_gamma1QuotientHomeomorphYOnePoints
    (q : orbitRel.Quotient (Gamma1 N) ℍ) :
    (yMuPointsHomeomorphYOnePoints hN h).symm (gamma1QuotientHomeomorphYOnePoints N hN q) =
      gamma1QuotientHomeomorphYMuPoints hN h q := by
  rw [gamma1QuotientHomeomorphYMuPoints, Homeomorph.trans_apply]

/-- **The uniformisations of `Y_μ(N)` and `Y₁(N)` are compatible**: `v_ζ ∘ u_μ = u₁` on complex
points, for `ζ = exp(2πi/N)`. -/
@[simp]
theorem yMuPointsHomeomorphYOnePoints_gamma1QuotientHomeomorphYMuPoints
    (q : orbitRel.Quotient (Gamma1 N) ℍ) :
    yMuPointsHomeomorphYOnePoints hN h (gamma1QuotientHomeomorphYMuPoints hN h q) =
      gamma1QuotientHomeomorphYOnePoints N hN q := by
  rw [gamma1QuotientHomeomorphYMuPoints, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]

-- Not a `simp` lemma: it would rewrite inside `u_μ (u_μ⁻¹ x)` before `simp` can cancel.
/-- The inverse of `u_μ` is `u₁⁻¹ ∘ v_ζ`. -/
theorem gamma1QuotientHomeomorphYMuPoints_symm_apply (x : Points (R := ℂ) Y.structureMap) :
    (gamma1QuotientHomeomorphYMuPoints hN h).symm x =
      (gamma1QuotientHomeomorphYOnePoints N hN).symm (yMuPointsHomeomorphYOnePoints hN h x) := by
  rw [Homeomorph.symm_apply_eq, gamma1QuotientHomeomorphYMuPoints, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]

/-- The compatibility `v_ζ ∘ u_μ = u₁` in terms of the underlying morphisms of schemes. -/
@[reassoc (attr := simp)]
theorem gamma1QuotientHomeomorphYMuPoints_val_comp_multiplicativeLevelToYOne
    (q : orbitRel.Quotient (Gamma1 N) ℍ) :
    (gamma1QuotientHomeomorphYMuPoints hN h q).val ≫
        multiplicativeLevelToYOne
          (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection hN h =
      gamma1QuotientEquivYOnePoints N hN q := by
  rw [← yMuPointsHomeomorphYOnePoints_apply_val,
    yMuPointsHomeomorphYOnePoints_gamma1QuotientHomeomorphYMuPoints,
    gamma1QuotientHomeomorphYOnePoints_apply_val]

/-- **The pairs classified by `u_μ(z)`**: an elliptic Weierstrass equation `W` over `ℂ` with a
multiplicative level structure `α` is classified by `u_μ(z)` exactly when some change of variables
carries `(W, α(exp(2πi/N)))` to `(E_z, 1/N)`. -/
theorem classifyingPoint_eq_gamma1QuotientHomeomorphYMuPoints_mk_iff {W : WeierstrassCurve ℂ}
    [W.IsElliptic] {α : (multiplicativeLevel (Spec (.of ℂ)) N).obj (op W.toEllObj)} {z : ℍ} :
    h.classifyingPoint W α = gamma1QuotientHomeomorphYMuPoints hN h ⟦z⟧ ↔
      ∃ C : VariableChange ℂ, C • (⟨W, (W.multiplicativeLevelEquivExactOrder
        (Complex.isPrimitiveRoot_exp N (NeZero.ne N)) α).val⟩ : PointedWeierstrassCurve ℂ) =
          z.pointedWeierstrassCurve N := by
  -- both sides compare the classes of two curves with a point of exact order `N`
  let X : PointedWeierstrassCurve.exactOrder ℂ N :=
    ⟨⟨W, _⟩, (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr
      ⟨‹_›, (W.multiplicativeLevelEquivExactOrder
        (Complex.isPrimitiveRoot_exp N (NeZero.ne N)) α).property⟩⟩
  let X' : PointedWeierstrassCurve.exactOrder ℂ N :=
    ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩
  have hq : (⟦X⟧ : orbitRel.Quotient (VariableChange ℂ) _) = ⟦X'⟧ ↔
      ∃ C : VariableChange ℂ, C • X.val = X'.val := by
    rw [eq_comm, Quotient.eq, orbitRel_apply, mem_orbit_iff]
    simp only [Subtype.ext_iff, SubMulAction.val_smul]
  -- these classes are determined by the Tate coordinates of the images of the points in `Y₁(N)`
  have hx : (UniversalTate.yOnePointsEquiv ℂ N
      (yMuPointsHomeomorphYOnePoints hN h (h.classifyingPoint W α)).val : ℂ × ℂ) =
        PointedWeierstrassCurve.exactOrderQuotientEquivTateNormalForm ℂ hN ⟦X⟧ := by
    rw [yMuPointsHomeomorphYOnePoints_apply_val,
      PointedWeierstrassCurve.coe_exactOrderQuotientEquivTateNormalForm_mk,
      coe_yOnePointsEquiv_classifyingPoint_val_comp_multiplicativeLevelToYOne]
  have hz : (UniversalTate.yOnePointsEquiv ℂ N
      (gamma1QuotientHomeomorphYOnePoints N hN ⟦z⟧).val : ℂ × ℂ) =
        PointedWeierstrassCurve.exactOrderQuotientEquivTateNormalForm ℂ hN ⟦X'⟧ := by
    rw [gamma1QuotientHomeomorphYOnePoints_apply_val,
      yOnePointsEquiv_gamma1QuotientEquivYOnePoints_mk,
      PointedWeierstrassCurve.coe_exactOrderQuotientEquivTateNormalForm_mk]
  rw [← hq, ← (yMuPointsHomeomorphYOnePoints hN h).injective.eq_iff,
    yMuPointsHomeomorphYOnePoints_gamma1QuotientHomeomorphYMuPoints, Subtype.ext_iff,
    ← (UniversalTate.yOnePointsEquiv ℂ N).injective.eq_iff, Subtype.ext_iff, hx, hz,
    ← Subtype.ext_iff, Equiv.apply_eq_iff_eq]

/-- **`u_μ(z)` classifies `(E_z, α_z)`.** -/
theorem gamma1QuotientHomeomorphYMuPoints_mk (z : ℍ) :
    gamma1QuotientHomeomorphYMuPoints hN h ⟦z⟧ =
      h.classifyingPoint z.periodPair.weierstrassCurve (z.muMarking N) :=
  ((classifyingPoint_eq_gamma1QuotientHomeomorphYMuPoints_mk_iff hN h).mpr
    ⟨1, by rw [one_smul, coe_multiplicativeLevelEquivExactOrder_muMarking,
      pointedWeierstrassCurve_def]⟩).symm

/-- **The value of `u_μ` at the Fricke image of `z`.** The point `u_μ(-1/(N z))` classifies the
quotient of `E_z` by the point `1/N`, with the marking of the kernel of the dual isogeny by
`μ_N`. -/
theorem gamma1QuotientHomeomorphYMuPoints_gamma1QuotientFricke_mk (z : ℍ) :
    gamma1QuotientHomeomorphYMuPoints hN h (gamma1QuotientFricke N ⟦z⟧) =
      h.classifyingPoint (z.quotientPeriodPair N).weierstrassCurve (z.quotientMuMarking N) := by
  rw [gamma1QuotientFricke_mk, eq_comm,
    classifyingPoint_eq_gamma1QuotientHomeomorphYMuPoints_mk_iff]
  exact ⟨z.frickeVariableChange, by
    rw [coe_multiplicativeLevelEquivExactOrder_quotientMuMarking,
      ← quotientPointedWeierstrassCurve_def,
      frickeVariableChange_smul_quotientPointedWeierstrassCurve]⟩

/-- **The uniformisation of `Y_μ(N)` commutes with the diamond operators**: the action of a unit
`d` modulo `N` on `Γ₁(N) \ ℍ` corresponds to the automorphism `(E, α) ↦ (E, α ∘ [d])` of
`Y_μ(N)`. -/
theorem gamma1QuotientHomeomorphYMuPoints_smul (d : (ZMod N)ˣ)
    (q : orbitRel.Quotient (Gamma1 N) ℍ) :
    gamma1QuotientHomeomorphYMuPoints hN h (d • q) =
      SchemePointTopology.map (h.homOfNatTrans h (multiplicativeLevelDiamondHom d)).base
        (EllObj.Hom.base_structureMap _) (gamma1QuotientHomeomorphYMuPoints hN h q) := by
  obtain ⟨γ, rfl⟩ := Gamma0Map_toHomUnits_surjective d
  induction q using Quotient.inductionOn with
  | h z =>
    rw [units_smul_gamma1Quotient_mk, gamma1QuotientHomeomorphYMuPoints_mk hN h z,
      h.map_classifyingPoint, eq_comm, classifyingPoint_eq_gamma1QuotientHomeomorphYMuPoints_mk_iff]
    -- `d • (1 / N)` can be computed with the lower-right entry of `γ`
    have hd : ((Gamma0Map N).toHomUnits γ : ZMod N).val • z.periodPair.weierstrassPoint (1 / N) =
        (γ : SL(2, ℤ)) 1 1 • z.periodPair.weierstrassPoint (1 / N) := by
      rw [← natCast_zsmul, zsmul_eq_zsmul_iff_modEq, z.addOrderOf_weierstrassPoint_one_div,
        ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
        MonoidHom.coe_toHomUnits, Gamma0Map_apply]
    rw [coe_multiplicativeLevelEquivExactOrder_multiplicativeLevelDiamondHom_app,
      coe_multiplicativeLevelEquivExactOrder_muMarking, hd]
    exact ⟨_, smul_mk_zsmul_weierstrassPoint_one_div N γ.property z⟩

end TauCeti
