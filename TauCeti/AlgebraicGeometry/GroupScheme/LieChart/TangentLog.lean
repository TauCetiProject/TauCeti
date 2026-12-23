/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.LieChart.Signature
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp.Torsion
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# The tangent logarithm of a Lie chart with the signature condition

Let `G` be a commutative group scheme over `S` with an action `ρ` of a commutative semiring `O`,
and `z` a Lie chart of `G` over `s : Spec B ⟶ S` with matrices `m a`, satisfying the signature
condition `TauCeti.HasSignature χ m b b'` with `χ b' = 0`: some vector `X` with a unit entry has
`m a *ᵥ X = χ a • X` for all `a`, and `m b = X ξᵀ`. A *tangent logarithm* is a function `ω` sending
each point of `G` over `Spec.map φ ≫ s`, for `φ : B ⟶ C`, to an element of `C`, such that on
points infinitesimal for a surjective `ψ : C ⟶ C'` with square-zero kernel it turns the action of
`a` into multiplication by `φ (χ a)`, is additive, takes values in the kernel of `ψ`, commutes with
changes of rings, and vanishes only at points killed by `ρ b`. The logarithm is
`ω y = ∑ j, φ (ξ j) * dz y j`, read off the coordinates `dz y` relative to the unit: `ρ b` sends
`y` to the point with coordinates `φ X * ω y`.

## Main definitions

* `TauCeti.GroupScheme.IsTangentLogAt`: the properties of a tangent logarithm at one point.
* `TauCeti.GroupScheme.IsTangentLog`: a tangent logarithm, with these properties at every point
  infinitesimal for a surjective ring homomorphism with square-zero kernel.

## Main results

* `TauCeti.GroupScheme.IsLieChart.exists_isTangentLog_of_hasSignature`: under the signature
  condition with `χ b' = 0`, a Lie chart has a tangent logarithm.
* `TauCeti.GroupScheme.IsLieChart.unitCoordinates_comp_asHom_eq_of_eq_mul`: if `m b = X ξᵀ`, then
  `ρ b` sends an infinitesimal point `y` to the point with coordinates `φ X * ⟨φ ξ, dz y⟩`.
* `TauCeti.GroupScheme.IsTangentLog.comp_mul_asHom_eq_one`: an infinitesimal point is killed by
  `b * a` when `φ (χ a) = 0`.

## Implementation notes

Adapted from `New.ThetaObject.IsTangentLogAt`, `New.ThetaObject.IsTangentLog` and
`New.ThetaObject.exists_isTangentLog` in
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean
(Apache 2.0, Copyright 2026 Anthropic, PBC). The source states this for the group scheme of an
object of a theta family over a local ring, with `b = star β - b₀` and `b' = β - b₀`, and takes for
`ω y` a coordinate of `ρ b y`; here `G`, `O`, the base ring `B` and the elements `b`, `b'` are
arbitrary, and `ω y` is the pairing of `ξ` with the coordinates of `y`.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped Matrix CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [IsCommMonObj G] {O : Type*} [Semiring O]
  {ρ : O →+* End (CommGrp.mk G)} {B : CommRingCat.{u}}

variable (ρ) in
/-- **The properties of a tangent logarithm at one point.** Let `G` carry an action `ρ` of `O`,
`s : Spec B ⟶ S`, `χ : O → B` and `b : O`. A function `ω` sending each point of `G` over
`Spec.map φ ≫ s` to an element of `C`, for `φ : B ⟶ C`, satisfies these properties at a point `y`
over `Spec.map φ ≫ s`, for `ψ : C ⟶ C'`, if it turns the action of `a` on `y` into multiplication by
`φ (χ a)`, vanishes at `y` only if `ρ b` kills `y`, is additive at `y` on points infinitesimal for
`ψ`, takes at `y` a value in the kernel of `ψ`, and commutes at `y` with changes of rings. -/
structure IsTangentLogAt (s : Spec B ⟶ S) (χ : O → B) (b : O)
    (ω : ∀ ⦃C : CommRingCat.{u}⦄ (φ : B ⟶ C), (Over.mk (Spec.map φ ≫ s) ⟶ G) → C)
    {C C' : CommRingCat.{u}} (φ : B ⟶ C) (ψ : C ⟶ C') (y : Over.mk (Spec.map φ ≫ s) ⟶ G) :
    Prop where
  /-- `ω` turns the action of `a` into multiplication by `φ (χ a)`. -/
  comp_asHom (a : O) : ω φ (y ≫ (ρ a).asHom.hom.hom.hom) = φ (χ a) * ω φ y
  /-- A zero of `ω` is killed by `ρ b`. -/
  comp_asHom_eq_one : ω φ y = 0 → y ≫ (ρ b).asHom.hom.hom.hom = 1
  /-- `ω` is additive on points infinitesimal for `ψ`. -/
  mul ⦃x : Over.mk (Spec.map φ ≫ s) ⟶ G⦄ :
    x ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s) → ω φ (y * x) = ω φ y + ω φ x
  /-- The value of `ω` lies in the kernel of `ψ`. -/
  mem_ker : ω φ y ∈ RingHom.ker ψ.hom
  /-- `ω` commutes with a change of rings `φ' : C ⟶ D`. -/
  comp ⦃D : CommRingCat.{u}⦄ (φ' : C ⟶ D)
    (q : Over.mk (Spec.map (φ ≫ φ') ≫ s) ⟶ Over.mk (Spec.map φ ≫ s)) :
    q.left = Spec.map φ' → ω (φ ≫ φ') (q ≫ y) = φ' (ω φ y)

variable (ρ) in
/-- **Tangent logarithms.** A function `ω` sending each point of `G` over `Spec.map φ ≫ s` to an
element of `C`, for `φ : B ⟶ C`, is a *tangent logarithm* for `χ : O → B` and `b : O` if it
satisfies `TauCeti.GroupScheme.IsTangentLogAt` at every point infinitesimal for a surjective
`ψ : C ⟶ C'` whose kernel has square zero. -/
def IsTangentLog (s : Spec B ⟶ S) (χ : O → B) (b : O)
    (ω : ∀ ⦃C : CommRingCat.{u}⦄ (φ : B ⟶ C), (Over.mk (Spec.map φ ≫ s) ⟶ G) → C) : Prop :=
  ∀ ⦃C C' : CommRingCat.{u}⦄ (φ : B ⟶ C) (ψ : C ⟶ C'), Function.Surjective ψ →
    RingHom.ker ψ.hom ^ 2 = ⊥ → ∀ y ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s),
      IsTangentLogAt ρ s χ b ω φ ψ y

/-- **Infinitesimal points killed by a product.** For a tangent logarithm for `χ` and `b`, a point
infinitesimal for a surjective `ψ` with square-zero kernel is killed by `b * a` when `φ (χ a) = 0`.
-/
theorem IsTangentLog.comp_mul_asHom_eq_one {s : Spec B ⟶ S} {χ : O → B} {b : O}
    {ω : ∀ ⦃C : CommRingCat.{u}⦄ (φ : B ⟶ C), (Over.mk (Spec.map φ ≫ s) ⟶ G) → C}
    (hω : IsTangentLog ρ s χ b ω) {C C' : CommRingCat.{u}} {φ : B ⟶ C} {ψ : C ⟶ C'}
    (hψ : Function.Surjective ψ) (hker : RingHom.ker ψ.hom ^ 2 = ⊥)
    {y : Over.mk (Spec.map φ ≫ s) ⟶ G}
    (hy : y ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s)) {a : O} (ha : φ (χ a) = 0) :
    y ≫ (ρ (b * a)).asHom.hom.hom.hom = 1 := by
  have hay : y ≫ (ρ a).asHom.hom.hom.hom ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s) :=
    by simpa using infinitesimalPoints_le_comap (ρ a).asHom.hom.hom.hom hy
  rw [ρ.comp_mul_asHom]
  refine (hω φ ψ hψ hker _ hay).comp_asHom_eq_one ?_
  rw [(hω φ ψ hψ hker y hy).comp_asHom, ha, zero_mul]

variable {n : Type u} [Fintype n]

/-- **The action of a rank-one matrix.** For a Lie chart over `s` whose matrix `m b` is `X ξᵀ`,
`ρ b` sends a point `y` infinitesimal for a surjective `ψ` with square-zero kernel to the point
with coordinates `φ X * ⟨φ ξ, dz y⟩`. -/
theorem IsLieChart.unitCoordinates_comp_asHom_eq_of_eq_mul {s : Spec B ⟶ S}
    {U : G.left.Opens} {z : n → Γ(G.left, U)} {m : O → Matrix n n B} (h : IsLieChart G ρ s U z m)
    {X ξ : n → B} {b : O} (hm : ∀ i j, m b i j = X i * ξ j) {C C' : CommRingCat.{u}}
    (φ : B ⟶ C) {ψ : C ⟶ C'} (hψ : Function.Surjective ψ) (hker : RingHom.ker ψ.hom ^ 2 = ⊥)
    {y : Over.mk (Spec.map φ ≫ s) ⟶ G}
    (hy : y ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s)) :
    unitCoordinates z (y ≫ (ρ b).asHom.hom.hom.hom) =
      fun i ↦ φ (X i) * ∑ j, φ (ξ j) * unitCoordinates z y j := by
  rw [h.unitCoordinates_comp_asHom φ ψ hψ hker y hy b]
  funext i
  simp [Matrix.mulVec, dotProduct, hm, Finset.mul_sum, mul_assoc]

/-- **The tangent logarithm of a Lie chart.** Let `z` be a Lie chart over `s : Spec B ⟶ S` with
matrices `m a` satisfying the signature condition `HasSignature χ m b b'` with `χ b' = 0`, for an
action of a commutative semiring `O`. Then there is a tangent logarithm for `χ` and `b`: the
pairing of `ξ` with the coordinates relative to the unit, where `m b = X ξᵀ`. -/
theorem IsLieChart.exists_isTangentLog_of_hasSignature [DecidableEq n] {O : Type*} [CommSemiring O]
    {ρ : O →+* End (CommGrp.mk G)} {s : Spec B ⟶ S} {U : G.left.Opens} {z : n → Γ(G.left, U)}
    {m : O → Matrix n n B} (h : IsLieChart G ρ s U z m) {χ : O → B} {b b' : O}
    (hχ : HasSignature χ m b b') (hb' : χ b' = 0) :
    ∃ ω, IsTangentLog ρ s χ b ω := by
  obtain ⟨X, ξ, ⟨l, hl⟩, hX, hm⟩ := hasSignature_iff.mp hχ
  have hm' (i j : n) : m b i j = X i * ξ j := by
    simpa [hb', Matrix.vecMulVec_apply] using congrFun (congrFun hm i) j
  refine ⟨fun C φ y ↦ ∑ j, φ (ξ j) * unitCoordinates z y j,
    fun C C' φ ψ hψ hker y hy ↦ ?_⟩
  have := TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_of_ker_sq_eq_bot hψ hker
  have hU := h.preimage_one_eq_top φ
  have hyU := preimage_left_eq_top_of_mem_infinitesimalPoints hU hy
  have hρy (a : O) :
      y ≫ (ρ a).asHom.hom.hom.hom ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s) := by
    simpa using infinitesimalPoints_le_comap (ρ a).asHom.hom.hom.hom hy
  refine ⟨fun a ↦ ?_, fun h₀ ↦ ?_, fun x hx ↦ ?_, ?_, fun D φ' q hq ↦ ?_⟩
  · -- Compare the `l`-th coordinates of `ρ b (ρ a y) = ρ a (ρ b y)`; `X l` is a unit.
    have e := congrFun (h.unitCoordinates_comp_asHom_eq_of_eq_mul hm' φ hψ hker (hρy a)) l
    rw [← ρ.comp_mul_asHom, mul_comm, ρ.comp_mul_asHom,
      h.unitCoordinates_comp_asHom φ ψ hψ hker _ (hρy b) a,
      h.unitCoordinates_comp_asHom_eq_of_eq_mul hm' φ hψ hker hy] at e
    have hXl := congrFun (hX a) l
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hXl
    refine ((hl.map φ.hom).mul_right_inj).1 (e.symm.trans ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [mul_left_comm, ← mul_assoc, ← map_mul, ← hXl, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]
  · -- A point infinitesimal for `ψ` is determined by its coordinates.
    refine (existsUnique_mem_infinitesimalPoints_unitCoordinates_eq h.isEtaleCoordinates hψ hker
      hU 0 fun _ ↦ zero_mem _).unique ⟨hρy b, ?_⟩ ⟨one_mem _, unitCoordinates_one z⟩
    rw [h.unitCoordinates_comp_asHom_eq_of_eq_mul hm' φ hψ hker hy]
    funext i
    simp [h₀]
  · simp [h.unitCoordinates_mul φ ψ hψ hker y hy x hx, mul_add, Finset.sum_add_distrib]
  · exact Ideal.sum_mem _ fun j _ ↦
      Ideal.mul_mem_left _ _ (unitCoordinates_mem_ker z hU hyU hy j)
  · rw [unitCoordinates_comp z hU hyU q hq]
    simp [map_sum]

end TauCeti.GroupScheme
