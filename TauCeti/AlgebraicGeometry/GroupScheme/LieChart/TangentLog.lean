/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.LieChart
public import TauCeti.LinearAlgebra.Matrix.SignatureCondition
public import TauCeti.AlgebraicGeometry.GroupScheme.Tangent.Log
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# The tangent logarithm of a Lie chart with the signature condition

Let `G` be a commutative group scheme over `S` with an action `ρ` of a semiring `O`, and `z` a Lie
chart of `G` over `s : Spec B ⟶ S` with matrices `m a`, satisfying the signature condition
`TauCeti.HasSignature χ m b b'` with `χ b' = 0` and `b` central in `O`: some vector `X` with a unit
entry has `m a *ᵥ X = χ a • X` for all `a`, and `m b = vecMulVec X ξ`. Then
`ω y = ⟨φ ξ, dz y⟩`, read off the coordinates `dz y` relative to the unit, is a tangent logarithm
(`TauCeti.GroupScheme.IsTangentLog`): `ρ b` sends `y` to the point with coordinates `ω y • φ X`.

## Main results

* `TauCeti.GroupScheme.IsLieChart.exists_isTangentLog_of_hasSignature`: under the signature
  condition with `χ b' = 0` and `b` central, a Lie chart has a tangent logarithm.

## Implementation notes

Adapted from `New.ThetaObject.exists_isTangentLog` in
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

variable {n : Type u} [Fintype n]

/-- **The tangent logarithm of a Lie chart.** Let `z` be a Lie chart over `s : Spec B ⟶ S` with
matrices `m a` satisfying the signature condition `HasSignature χ m b b'` with `χ b' = 0`, for an
action of a semiring `O` in which `b` is central. Then there is a tangent logarithm for `χ` and
`b`: the pairing of `ξ` with the coordinates relative to the unit, where `m b = vecMulVec X ξ`. -/
theorem IsLieChart.exists_isTangentLog_of_hasSignature [DecidableEq n] {s : Spec B ⟶ S}
    {U : G.left.Opens} {z : n → Γ(G.left, U)} {m : O → Matrix n n B} (h : IsLieChart G ρ s U z m)
    {χ : O → B} {b b' : O} (hb : ∀ a, Commute b a) (hχ : HasSignature χ m b b') (hb' : χ b' = 0) :
    ∃ ω, IsTangentLog ρ s χ b ω := by
  obtain ⟨X, ξ, ⟨l, hl⟩, hX, hm⟩ := hasSignature_iff.mp hχ
  rw [hb', zero_smul, sub_zero] at hm
  refine ⟨fun C φ y ↦ (φ.hom ∘ ξ) ⬝ᵥ unitCoordinates z y,
    (isTangentLog_iff ρ).2 fun C C' φ ψ hψ hker y hy ↦ ?_⟩
  have := TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_of_ker_sq_eq_bot hψ hker
  have hU := h.preimage_one_eq_top φ
  have hyU := preimage_left_eq_top_of_mem_infinitesimalPoints hU hy
  have hρy (a : O) :
      y ≫ (ρ a).asHom.hom.hom.hom ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s) := by
    simpa using infinitesimalPoints_le_comap (ρ a).asHom.hom.hom.hom hy
  have hρb := h.unitCoordinates_comp_asHom_eq_of_eq_vecMulVec hm φ hψ hker hy
  refine ⟨fun a ↦ ?_, fun h₀ ↦ ?_, fun x hx ↦ ?_, ?_, fun D φ' q hq ↦ ?_⟩
  · -- Compare the `l`-th coordinates of `ρ b (ρ a y) = ρ a (ρ b y)`; `X l` is a unit.
    have e := congrFun (h.unitCoordinates_comp_asHom_eq_of_eq_vecMulVec hm φ hψ hker (hρy a)) l
    rw [← ρ.comp_mul_asHom, (hb a).eq, ρ.comp_mul_asHom,
      h.unitCoordinates_comp_asHom φ ψ hψ hker _ (hρy b) a, hρb, Matrix.mulVec_smul,
      Pi.smul_apply, ← RingHom.map_mulVec, hX a, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, Function.comp_apply, ← mul_assoc, mul_comm _ (φ (χ a))]
      at e
    exact ((hl.map φ.hom).mul_left_inj).1 e.symm
  · -- A point infinitesimal for `ψ` is determined by its coordinates.
    refine (existsUnique_mem_infinitesimalPoints_unitCoordinates_eq h.isEtaleCoordinates hψ hker
      hU 0 fun _ ↦ zero_mem _).unique ⟨hρy b, ?_⟩ ⟨one_mem _, unitCoordinates_one z⟩
    rw [hρb, h₀, zero_smul]
  · rw [h.unitCoordinates_mul φ ψ hψ hker y hy x hx, dotProduct_add]
  · exact Ideal.sum_mem _ fun j _ ↦
      Ideal.mul_mem_left _ _ (unitCoordinates_mem_ker z hU hyU hy j)
  · rw [unitCoordinates_comp z hU hyU q hq, RingHom.map_dotProduct]
    -- `(φ ≫ φ').hom ∘ ξ` is `φ'.hom ∘ (φ.hom ∘ ξ)` by definition of composition
    rfl

end TauCeti.GroupScheme
