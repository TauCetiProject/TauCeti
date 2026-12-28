/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.PDE.SeibergWitten.Naturality
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Trace
public import TauCeti.Topology.VectorBundle.SpinStructure.TwoForm
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# The Clifford map and the quadratic two-form on the half-spinors of a `Spinᶜ` structure

Let `s` be a `Spinᶜ` structure on a real vector bundle `E → X` of rank four with fibre inner
products, and let `W⁺ = s.halfSpinorBundle o hQ b ρ hρ 1` be its positive half-spinor bundle
(`TauCeti.SpinCStructure.halfSpinorBundle`). Pointwise on a model Hermitian Clifford module, the
curvature equation `F_A⁺ = q(ψ) + η` of the Seiberg–Witten equations uses two maps:

* the Clifford map `C : α ↦ C(iα) = i c₂(α)` from two-forms to endomorphisms of the positive
  half-spinors (`TauCeti.SeibergWitten.cliffordRestriction`);
* the quadratic two-form `q(ψ) = C⁻¹ Q₀(ψ)`, a self-dual two-form with `C(q(ψ)) = Q₀(ψ)`, where
  `Q₀(ψ) = ψψ* - (‖ψ‖² / 2) Id` (`TauCeti.SeibergWitten.quadraticTwoForm`).

This file assembles them into fibrewise maps of the bundles of a `Spinᶜ` structure:

* `TauCeti.SpinCStructure.cliffordRestriction`: the real-linear map
  `C_x : ⋀² (E x) → End_ℂ (W⁺_x)`;
* `TauCeti.SpinCStructure.quadraticTwoForm`: the real-quadratic map `q_x : W⁺_x → ⋀² (E x)`.

A point `p` of the principal bundle over `x` is a unitary frame `[p, -] : S⁺ ≃ W⁺_x` and gives the
linear isometry `κ_p : E x ≃ V` (`TauCeti.OrthonormalFrameLift.vectorFrame`). In this frame `C_x` is
`C` transported by `⋀² κ_p` and `[p, -]` (`TauCeti.SpinCStructure.cliffordRestriction_mk`), and
`q_x` is `q` transported by `[p, -]⁻¹` and `⋀² κ_p⁻¹`
(`TauCeti.SpinCStructure.quadraticTwoForm_mk`).
Neither depends on `p`. Changing `p` to `p • g` changes the spinor frame by the half-spin
representation of `g` and the vector frame by its rotation, and `C` and `q` are equivariant for
this pair (`Orientation.HalfSpinModel.cliffordRestriction_map_toPositiveHalfSpinors_smul`,
`Orientation.HalfSpinModel.quadraticTwoForm_toPositiveHalfSpinors_smul`), because `[s, z]` acts
on the whole Clifford module by the unitary `z ρ(s)`, which intertwines Clifford multiplication
with the rotation of `s` (`TauCeti.SeibergWitten.cliffordRestriction_map`,
`TauCeti.SeibergWitten.quadraticTwoForm_positiveHalfSpinorsEquiv`). So is the real polarization
`q'` of `q` (`Orientation.HalfSpinModel.quadraticTwoFormPolar_toPositiveHalfSpinors_smul`).

The pointwise algebra of `C` and `q` then holds on every fibre: `C_x(q_x(ψ)) = Q₀(ψ)`, so
`C_x(q_x(ψ)) ψ = (‖ψ‖² / 2) ψ`; `q_x(c ψ) = |c|² q_x(ψ)`, so `q_x` is invariant under unit
phases, which is the invariance `q(u ψ) = q(ψ)` under gauge transformations `u : X → U(1)`;
`‖q_x(ψ)‖² = ‖ψ‖⁴ / 8`; each `C_x(α)` is self-adjoint and trace free; and on the wedge of
orthogonal vectors `C_x(a ∧ b) = i c(a) c(b)` is a product of Clifford multiplications
(`TauCeti.SpinCStructure.cliffordMul`). Together with `⟪q_x(ψ), α⟫ = Re⟪ψ, C_x(α) ψ⟫ / 4`, this
tests `q_x(ψ)` on the wedge of two vectors: `Re⟪ψ, c(u) c(v) (i ψ)⟫ = 4 ⟨u♭ ∧ v♭, q_x(ψ)⟩`,
where `u♭ = ⟪u, ·⟫`.

Both maps are natural for equivalences `φ : s ≃ t` of `Spinᶜ` structures on `E`, which keep the
frames of `E`: the isomorphism `[p, ψ] ↦ [φ p, ψ]` of positive half-spinor bundles satisfies
`C_x(α) (φ ψ) = φ (C_x(α) ψ)` and `q_x(φ ψ) = q_x(ψ)`
(`TauCeti.OrthonormalFrameLift.Equiv.cliffordRestriction_associatedContinuousLinearEquiv`,
`TauCeti.OrthonormalFrameLift.Equiv.quadraticTwoForm_associatedContinuousLinearEquiv`). So the
quadratic term `q(ψ)` of the curvature equation `F_A⁺ = q(ψ) + η` is the same two-form in two
equivalent `Spinᶜ` structures.

The self-dual subbundle of `⋀² E` for the orientation chosen by `s` is not constructed here. The
smoothness of `C_x` and `q_x` along smooth sections is in
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCliffordMap` and
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothQuadraticTwoForm`.

## Main definitions

* `Orientation.HalfSpinModel.toPositiveHalfSpinors`: the model half-spinors `S⁺` as the positive
  half-spinors of the model Clifford module.
* `TauCeti.SpinCStructure.cliffordRestriction`: the Clifford map `C_x` on the fibre over `x`.
* `TauCeti.SpinCStructure.quadraticTwoForm`: the quadratic two-form `q_x` on the fibre over `x`.

## Main results

* `TauCeti.SpinCStructure.cliffordRestriction_mk`, `TauCeti.SpinCStructure.quadraticTwoForm_mk`:
  `C_x` and `q_x` in every frame.
* `TauCeti.SpinCStructure.cliffordRestriction_eq_conj`: `C_x(α)` is the model `C(i ⋀² κ_p α)`
  conjugated by the unitary frame `[p, -]`.
* `TauCeti.SpinCStructure.cliffordRestriction_quadraticTwoForm`: `C_x(q_x(ψ)) = Q₀(ψ)`.
* `TauCeti.SpinCStructure.quadraticTwoForm_smul_of_norm_eq_one`: `q_x(u ψ) = q_x(ψ)` for `|u| = 1`.
* `TauCeti.SpinCStructure.norm_quadraticTwoForm_sq`: `‖q_x(ψ)‖² = ‖ψ‖⁴ / 8`.
* `TauCeti.SpinCStructure.inner_quadraticTwoForm_eq_re_inner`: `⟪q_x(ψ), α⟫ = Re⟪ψ, C_x(α) ψ⟫ / 4`.
* `TauCeti.SpinCStructure.cliffordRestriction_ιMulti_apply_of_inner_eq_zero`:
  `C_x(a ∧ b) ψ = i c(a) c(b) ψ` for `⟪a, b⟫ = 0`, and
  `TauCeti.SpinCStructure.cliffordRestriction_ιMulti_apply`:
  `C_x(a ∧ b) ψ = i (c(a) c(b) ψ + ⟪a, b⟫ ψ)` in general.
* `TauCeti.SpinCStructure.sum_sum_inner_smul_cliffordMul_cliffordMul`:
  `i ∑ⱼ ∑ₖ ⟪α, eⱼ ∧ eₖ⟫ c(eⱼ) c(eₖ) ψ = 2 C_x(α) ψ` for an orthonormal basis `eᵢ` of `E x`.
* `TauCeti.SpinCStructure.norm_cliffordRestriction_apply_le`: `‖C_x(α) ψ‖ ≤ √2 ‖α‖ ‖ψ‖`, and
  `TauCeti.SpinCStructure.abs_re_inner_cliffordRestriction_apply_self_le`:
  `|Re⟪C_x(α) ψ, ψ⟫| ≤ √2 ‖α‖ ‖ψ‖²`.
* `TauCeti.SpinCStructure.apply_cliffordRestriction_of_forall_apply_cliffordMul`: an endomorphism
  of `W⁺_x` commuting with all products `c(u) c(w)` commutes with every `C_x(α)`.
* `TauCeti.SpinCStructure.eq_trace_div_two_smul_of_forall_apply_cliffordMul`: the commutant of
  Clifford multiplication on `W⁺` is `ℂ`.
* `TauCeti.SpinCStructure.re_inner_cliffordMul_cliffordMul_I_smul`:
  `Re⟪ψ, c(u) c(v) (i ψ)⟫ = 4 ⟨u♭ ∧ v♭, q_x(ψ)⟩`.
* `TauCeti.OrthonormalFrameLift.Equiv.cliffordRestriction_associatedContinuousLinearEquiv`,
  `TauCeti.OrthonormalFrameLift.Equiv.quadraticTwoForm_associatedContinuousLinearEquiv`:
  equivalences of `Spinᶜ` structures intertwine `C_x` and preserve `q_x`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1–§4.1.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
-/

public section

noncomputable section

open Bundle MulOpposite Module Module.End TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped InnerProductSpace

universe w

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

/-! ### Equivariance on the model half-spinors -/

namespace Orientation.HalfSpinModel

open TauCeti.SpinCStructure (vectorRepresentation vectorRepresentation_apply
  vectorRepresentationIsometryEquiv coe_vectorRepresentationIsometryEquiv
  vectorRepresentationIsometryEquiv_toLinearMap orientation_map_vectorRepresentationIsometryEquiv)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3

/-- The dimension of `V`, in the form taken by the Hodge star of two-forms. -/
local notation "hkl" => (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V)

variable (o hQ b ρ hρ) in
/-- The model positive half-spinors `S⁺` as the positive half-spinors of the model Clifford
module, the domain of the Clifford map `TauCeti.SeibergWitten.cliffordRestriction`. -/
def toPositiveHalfSpinors : o.HalfSpinModel hQ b ρ hρ 1 ≃ₗᵢ[ℂ] positiveHalfSpinors o ρ :=
  toEigenspace.trans (LinearIsometryEquiv.ofEq _ _ (positiveHalfSpinors_eq_eigenspace o ρ).symm)

/-- `toPositiveHalfSpinors` does not change the underlying vector of `W`. -/
@[simp]
theorem coe_toPositiveHalfSpinors (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    (toPositiveHalfSpinors o hQ b ρ hρ ψ : W) = toEigenspace ψ :=
  (rfl)

/-- `g ∈ Spinᶜ(4)` acts on the whole Clifford module by a unitary `U` which intertwines Clifford
multiplication with its rotation `f`, an orientation-preserving isometry of `V`, and restricts to
its action on `S⁺`. For `g = [s, z]`, `U = z ρ(s)`. -/
private theorem exists_intertwiner (g : SpinC) :
    ∃ (f : V ≃ₗᵢ[ℝ] V) (U : W ≃ₗᵢ[ℂ] W) (ho : o.map (Fin 4) f.toLinearEquiv = o)
      (hU : ∀ v, U.toLinearEquiv.toLinearMap ∘ₗ ρ (ι Q v) =
        ρ (ι Q (f v)) ∘ₗ U.toLinearEquiv.toLinearMap),
      f.toLinearMap = vectorRepresentation hQ b g ∧
      ∀ ψ : o.HalfSpinModel hQ b ρ hρ 1, toPositiveHalfSpinors o hQ b ρ hρ (g • ψ) =
        positiveHalfSpinorsEquiv o ρ o ρ U.toLinearEquiv (comp_chirality_eq_chirality_comp ho hU)
          (toPositiveHalfSpinors o hQ b ρ hρ ψ) := by
  obtain ⟨⟨s, z⟩, hx⟩ := spinCGroup.mk_surjective Q (b.ne_zero_of_neg_norm_sq hQ)
    (b.realSpinCGroupHom hQ hpos (b.ne_zero_of_neg_norm_sq hQ) g)
  let f := vectorRepresentationIsometryEquiv hQ b g
  -- The rotation of `g` is the vector action of `s`.
  have hA (v : V) : f v = spinVectorAction Q s v := by
    simp only [f, coe_vectorRepresentationIsometryEquiv, vectorRepresentation_apply,
      LinearEquiv.coe_toLinearMap, ← hx, spinCGroup.toSpecialOrthogonal_mk,
      coe_spinToSpecialOrthogonal_apply]
  -- `ρ(s)` is unitary, since `s* s = 1`.
  have hs (w : W) : ‖ρ s w‖ = ‖w‖ := by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
      inner_map_apply_map_apply_of_mem_spinGroup hρ s.property]
  let li : W →ₗᵢ[ℂ] W :=
    { toLinearMap := (z : ℂ) • ρ s
      norm_map' w := by rw [LinearMap.smul_apply, norm_smul, Circle.norm_coe, one_mul, hs] }
  let U : W ≃ₗᵢ[ℂ] W := li.toLinearIsometryEquiv rfl
  have ho : o.map (Fin 4) f.toLinearEquiv = o :=
    orientation_map_vectorRepresentationIsometryEquiv hQ b o g
  have hU (v : V) : U.toLinearEquiv.toLinearMap ∘ₗ ρ (ι Q v) =
      ρ (ι Q (f v)) ∘ₗ U.toLinearEquiv.toLinearMap := by
    -- `ι (s v) s = s ι v` in the Clifford algebra.
    ext w
    have h := LinearMap.congr_fun (congrArg ρ (ι_spinVectorAction_apply_mul Q s v)) w
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp] at h
    simp [U, li, hA, h, -ι_spinVectorAction_apply]
  refine ⟨f, U, ho, hU, vectorRepresentationIsometryEquiv_toLinearMap hQ b g,
    fun ψ ↦ Subtype.ext ?_⟩
  rw [coe_toPositiveHalfSpinors, toEigenspace_smul, realSpinCHalfSpinSmoothHom_apply o hQ b ρ 1
    (b.ne_zero_of_neg_norm_sq hQ), ← hx]
  simp [U, li]

/-- **Clifford equivariance of the Clifford map on the model half-spinors**: `g ∈ Spinᶜ(4)`
intertwines `C(iα)` with `C(i ⋀²π(g) α)`, where `π(g)` is its rotation of `V`:
`C(i ⋀²π(g) α) (g • ψ) = g • (C(iα) ψ)`. -/
theorem cliffordRestriction_map_toPositiveHalfSpinors_smul (g : SpinC) (α : ⋀[ℝ]^2 V)
    (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    SeibergWitten.cliffordRestriction o ρ (exteriorPower.map 2 (vectorRepresentation hQ b g) α)
        (toPositiveHalfSpinors o hQ b ρ hρ (g • ψ)) =
      toPositiveHalfSpinors o hQ b ρ hρ (g • (toPositiveHalfSpinors o hQ b ρ hρ).symm
        (SeibergWitten.cliffordRestriction o ρ α (toPositiveHalfSpinors o hQ b ρ hρ ψ))) := by
  obtain ⟨f, U, ho, hU, hf, he⟩ := exists_intertwiner (o := o) (hρ := hρ) g
  have h := SeibergWitten.cliffordRestriction_map ho hU α
  rw [hf] at h
  rw [h, he, he]
  simp

/-- **`Spinᶜ` equivariance of the quadratic two-form on the model half-spinors**:
`q(g • ψ) = ⋀²π(g) q(ψ)`, where `π(g)` is the rotation of `V` by `g ∈ Spinᶜ(4)`. -/
theorem quadraticTwoForm_toPositiveHalfSpinors_smul (g : SpinC)
    (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    (SeibergWitten.quadraticTwoForm o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ (g • ψ)) :
        ⋀[ℝ]^2 V) =
      exteriorPower.map 2 (vectorRepresentation hQ b g)
        (SeibergWitten.quadraticTwoForm o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ)) := by
  obtain ⟨f, U, ho, hU, hf, he⟩ := exists_intertwiner (o := o) (hρ := hρ) g
  have h := SeibergWitten.quadraticTwoForm_positiveHalfSpinorsEquiv ho hU hkl hkl
    (toPositiveHalfSpinors o hQ b ρ hρ ψ)
  rw [hf] at h
  rw [he, h]

/-- **`Spinᶜ` equivariance of the polarization of the quadratic two-form on the model
half-spinors**: `q'(g • ψ, g • φ) = ⋀²π(g) q'(ψ, φ)`, where `π(g)` is the rotation of `V` by
`g ∈ Spinᶜ(4)`. -/
theorem quadraticTwoFormPolar_toPositiveHalfSpinors_smul (g : SpinC)
    (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    (SeibergWitten.quadraticTwoFormPolar o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ (g • ψ))
        (toPositiveHalfSpinors o hQ b ρ hρ (g • φ)) : ⋀[ℝ]^2 V) =
      exteriorPower.map 2 (vectorRepresentation hQ b g)
        (SeibergWitten.quadraticTwoFormPolar o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ)
          (toPositiveHalfSpinors o hQ b ρ hρ φ)) := by
  obtain ⟨f, U, ho, hU, hf, he⟩ := exists_intertwiner (o := o) (hρ := hρ) g
  have h := SeibergWitten.quadraticTwoFormPolar_positiveHalfSpinorsEquiv ho hU hkl hkl
    (toPositiveHalfSpinors o hQ b ρ hρ ψ) (toPositiveHalfSpinors o hQ b ρ hρ φ)
  rw [hf] at h
  rw [he, he, h]

end Orientation.HalfSpinModel

/-! ### The Clifford map and the quadratic two-form on the fibres -/

namespace TauCeti.SpinCStructure

open Orientation.HalfSpinModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3

/-- The dimension of `V`, in the form taken by the Hodge star of two-forms. -/
local notation "hkl" => (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V)

variable (o hQ b ρ hρ) in
/-- **The Clifford map** `C_x : ⋀² (E x) → End_ℂ (W⁺_x)` on the positive half-spinors of a
`Spinᶜ` structure of rank four: in a frame `p` it is the Clifford map `α ↦ C(iα) = i c₂(α)` of the
model (`TauCeti.SeibergWitten.cliffordRestriction`) applied to `⋀² κ_p α`
(`TauCeti.SpinCStructure.cliffordRestriction_mk`), which does not depend on `p`. It is defined in a
chosen frame. -/
def cliffordRestriction (s : SpinCStructure F E 4) (x : X) :
    ⋀[ℝ]^2 (E x) →ₗ[ℝ]
      (s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℂ] s.halfSpinorBundle o hQ b ρ hρ 1 x) :=
  let p : s.P x := Classical.arbitrary _
  let e := ((toPositiveHalfSpinors o hQ b ρ hρ).symm.trans
    (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p)).toContinuousLinearEquiv
  (e.conjContinuousAlgEquiv.toAlgEquiv.toLinearMap.restrictScalars ℝ) ∘ₗ
    SeibergWitten.cliffordRestriction o ρ ∘ₗ exteriorPower.map 2 (s.vectorFrame b p).toLinearMap

/-- **The Clifford map in a frame**: `C_x(α) [p, ψ] = [p, C(i ⋀² κ_p α) ψ]` for every point `p`
of the principal bundle over `x`. -/
@[simp]
theorem cliffordRestriction_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x) (α : ⋀[ℝ]^2 (E x))
    (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    s.cliffordRestriction o hQ b ρ hρ x α (AssociatedBundle.mk SpinC p ψ) =
      AssociatedBundle.mk SpinC p ((toPositiveHalfSpinors o hQ b ρ hρ).symm
        (SeibergWitten.cliffordRestriction o ρ
          (exteriorPower.map 2 (s.vectorFrame b p).toLinearMap α)
          (toPositiveHalfSpinors o hQ b ρ hρ ψ))) := by
  simp only [cliffordRestriction, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    AlgEquiv.toLinearMap_apply, ContinuousAlgEquiv.coe_toAlgEquiv,
    ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv, LinearIsometryEquiv.coe_symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_symm, Function.comp_apply,
    AssociatedBundle.mkLinearIsometryEquiv_apply]
  -- Compare the chosen frame `p₀` with `p = p₀ • g`.
  generalize (Classical.arbitrary (s.P x)) = p₀
  rw [AssociatedBundle.mkLinearIsometryEquiv_symm_apply_mk]
  obtain ⟨g, hg⟩ : ∃ g, PrincipalBundle.division SpinC p₀ p = g := ⟨_, rfl⟩
  obtain rfl : op g • p₀ = p := hg ▸ PrincipalBundle.smul_division p₀ p
  rw [hg, map_vectorFrame_eq_comp hQ s p₀ g, LinearMap.comp_apply,
    cliffordRestriction_map_toPositiveHalfSpinors_smul, LinearIsometryEquiv.symm_apply_apply,
    AssociatedBundle.mk_smul]

/-- **The Clifford map as a conjugate**: for every point `p` of the principal bundle over `x`,
`C_x(α)` is the model `C(i ⋀² κ_p α)` conjugated by the unitary frame `[p, -] : S⁺ ≃ W⁺_x`. -/
theorem cliffordRestriction_eq_conj (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (α : ⋀[ℝ]^2 (E x)) :
    s.cliffordRestriction o hQ b ρ hρ x α =
      ContinuousLinearEquiv.conjContinuousAlgEquiv
        ((toPositiveHalfSpinors o hQ b ρ hρ).symm.trans
          (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p)).toContinuousLinearEquiv
        (SeibergWitten.cliffordRestriction o ρ
          (exteriorPower.map 2 (s.vectorFrame b p).toLinearMap α)) := by
  ext ψ
  obtain ⟨ψ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC)
    (F := o.HalfSpinModel hQ b ρ hρ 1) p).2 ψ
  simp [cliffordRestriction_mk]

variable (o hQ b ρ hρ) in
/-- **The quadratic two-form** `q_x : W⁺_x → ⋀² (E x)` on the positive half-spinors of a `Spinᶜ`
structure of rank four: in a frame `p` it is `⋀² κ_p⁻¹` applied to the quadratic two-form
`q(ψ) = C⁻¹ Q₀(ψ)` of the model (`TauCeti.SeibergWitten.quadraticTwoForm`)
(`TauCeti.SpinCStructure.quadraticTwoForm_mk`), which does not depend on `p`. It is real-quadratic,
not linear. It is defined in a chosen frame. -/
def quadraticTwoForm (s : SpinCStructure F E 4) (x : X)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) : ⋀[ℝ]^2 (E x) :=
  let p : s.P x := Classical.arbitrary _
  exteriorPower.map 2 (s.vectorFrame b p).symm.toLinearMap
    (SeibergWitten.quadraticTwoForm o ρ hkl
      (toPositiveHalfSpinors o hQ b ρ hρ
        ((AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p).symm ψ)))

/-- **The quadratic two-form in a frame**: `q_x [p, ψ] = ⋀² κ_p⁻¹ q(ψ)` for every point `p` of the
principal bundle over `x`. -/
@[simp]
theorem quadraticTwoForm_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    s.quadraticTwoForm o hQ b ρ hρ x (AssociatedBundle.mk SpinC p ψ) =
      exteriorPower.map 2 (s.vectorFrame b p).symm.toLinearMap
        (SeibergWitten.quadraticTwoForm o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ)) := by
  simp only [quadraticTwoForm]
  -- Compare the chosen frame `p₀` with `p = p₀ • g`.
  generalize (Classical.arbitrary (s.P x)) = p₀
  rw [AssociatedBundle.mkLinearIsometryEquiv_symm_apply_mk]
  obtain ⟨g, hg⟩ : ∃ g, PrincipalBundle.division SpinC p₀ p = g := ⟨_, rfl⟩
  obtain rfl : op g • p₀ = p := hg ▸ PrincipalBundle.smul_division p₀ p
  rw [hg, quadraticTwoForm_toPositiveHalfSpinors_smul, ← LinearMap.comp_apply,
    ← exteriorPower.map_comp]
  congr 2
  ext v
  -- `κ_{p₀}⁻¹ ∘ π(g) = κ_{p₀ • g}⁻¹`, since `κ_{p₀} = π(g) ∘ κ_{p₀ • g}`.
  simp only [LinearMap.comp_apply, vectorRepresentation_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv]
  rw [LinearIsometryEquiv.symm_apply_eq, vectorFrame_eq_toSpecialOrthogonal_vectorFrame_smul s p₀ g,
    LinearIsometryEquiv.apply_symm_apply]

/-! ### The pointwise algebra on the fibres -/

/-- **`q_x` is homogeneous of degree two for the real structure**: `q_x(c ψ) = |c|² q_x(ψ)`. -/
theorem quadraticTwoForm_smul (s : SpinCStructure F E 4) {x : X} (c : ℂ)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoForm o hQ b ρ hρ x (c • ψ) = ‖c‖ ^ 2 • s.quadraticTwoForm o hQ b ρ hρ x ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [← AssociatedBundle.mk_smul_scalar, quadraticTwoForm_mk, quadraticTwoForm_mk,
    LinearIsometryEquiv.map_smul, SeibergWitten.quadraticTwoForm_smul, Submodule.coe_smul,
    map_smul]

/-- **`q_x` is invariant under unit phases**: `q_x(u ψ) = q_x(ψ)` when `|u| = 1`. Applied
fibrewise, this is the invariance `q(u ψ) = q(ψ)` under every gauge transformation
`u : X → U(1)`. -/
theorem quadraticTwoForm_smul_of_norm_eq_one (s : SpinCStructure F E 4) {x : X} {u : ℂ}
    (hu : ‖u‖ = 1) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoForm o hQ b ρ hρ x (u • ψ) = s.quadraticTwoForm o hQ b ρ hρ x ψ := by
  rw [quadraticTwoForm_smul, hu, one_pow, one_smul]

/-- `q_x(0) = 0`. -/
@[simp]
theorem quadraticTwoForm_zero (s : SpinCStructure F E 4) {x : X} :
    s.quadraticTwoForm o hQ b ρ hρ x 0 = 0 := by
  simpa using s.quadraticTwoForm_smul (o := o) (hQ := hQ) (b := b) (hρ := hρ) (x := x) 0 0

/-- `q_x(-ψ) = q_x(ψ)`. -/
@[simp]
theorem quadraticTwoForm_neg (s : SpinCStructure F E 4) {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoForm o hQ b ρ hρ x (-ψ) = s.quadraticTwoForm o hQ b ρ hρ x ψ := by
  simpa using s.quadraticTwoForm_smul_of_norm_eq_one (u := -1) (by simp) ψ

/-- **`C_x(q_x(ψ)) = Q₀(ψ)`**: in complex rank two, `q_x(ψ)` is the two-form that the Clifford
map sends to the trace-free part `Q₀(ψ) = ψψ* - (‖ψ‖² / 2) Id` of `ψψ*`
(`TauCeti.SeibergWitten.quadraticEnd`). -/
theorem cliffordRestriction_quadraticTwoForm (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (s : SpinCStructure F E 4) {x : X} (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.cliffordRestriction o hQ b ρ hρ x (s.quadraticTwoForm o hQ b ρ hρ x ψ) =
      SeibergWitten.quadraticEnd ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  -- In the frame `p`, both sides are the model identity `C(q(ψ)) = Q₀(ψ)`, transported by the
  -- unitary frame `[p, -]`.
  rw [quadraticTwoForm_mk, cliffordRestriction_eq_conj s p,
    LinearIsometryEquiv.toLinearEquiv_symm, exteriorPower.map_map_symm,
    SeibergWitten.cliffordRestriction_quadraticTwoForm o hQ hkl hρ h₂,
    ← SeibergWitten.quadraticEnd_linearIsometryEquiv_apply]
  simp

/-- **`C_x(q_x(ψ)) ψ = (‖ψ‖² / 2) ψ`** in complex rank two: `ψ` is an eigenvector of the
endomorphism `C_x(q_x(ψ))`. This is the identity that turns the curvature term of the
Weitzenböck formula into `‖ψ‖⁴ / 4`. -/
theorem cliffordRestriction_quadraticTwoForm_apply_self
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (s : SpinCStructure F E 4) {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.cliffordRestriction o hQ b ρ hρ x (s.quadraticTwoForm o hQ b ρ hρ x ψ) ψ =
      ((‖ψ‖ : ℂ) ^ 2 / 2) • ψ := by
  rw [cliffordRestriction_quadraticTwoForm h₂, SeibergWitten.quadraticEnd_apply_self]

/-- **`q_x(ψ)` vanishes exactly when `ψ` does**, in complex rank two. -/
theorem quadraticTwoForm_eq_zero_iff (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (s : SpinCStructure F E 4) {x : X} {ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x} :
    s.quadraticTwoForm o hQ b ρ hρ x ψ = 0 ↔ ψ = 0 := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [quadraticTwoForm_mk, ← AssociatedBundle.mk_zero (G := SpinC) p,
    (AssociatedBundle.mk_bijective p).injective.eq_iff,
    (exteriorPower.map_injective_field (s.vectorFrame b p).symm.injective).eq_iff' (map_zero _),
    Submodule.coe_eq_zero, SeibergWitten.quadraticTwoForm_eq_zero_iff o hQ hkl hρ h₂,
    LinearIsometryEquiv.map_eq_zero_iff]

/-- **The norm of the quadratic two-form**: `‖q_x(ψ)‖² = ‖ψ‖⁴ / 8` in complex rank two, for the
inner product of two-forms induced by the fibre metric of `E`. -/
theorem norm_quadraticTwoForm_sq (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (s : SpinCStructure F E 4) {x : X} [FiniteDimensional ℝ (E x)]
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    ‖s.quadraticTwoForm o hQ b ρ hρ x ψ‖ ^ 2 = ‖ψ‖ ^ 4 / 8 := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [quadraticTwoForm_mk, exteriorPower.norm_map_linearIsometryEquiv,
    AssociatedBundle.norm_mk, ← (toPositiveHalfSpinors o hQ b ρ hρ).norm_map, Submodule.norm_coe,
    SeibergWitten.norm_quadraticTwoForm_sq o hQ hkl hρ h₂]

/-- **`C_x(α)` is self-adjoint**, for the Hermitian metric of the half-spinor bundle. -/
theorem isSelfAdjoint_cliffordRestriction (s : SpinCStructure F E 4) {x : X}
    (α : ⋀[ℝ]^2 (E x)) : IsSelfAdjoint (s.cliffordRestriction o hQ b ρ hρ x α) := by
  let p : s.P x := Classical.arbitrary _
  rw [cliffordRestriction_eq_conj s p]
  exact (SeibergWitten.isSelfAdjoint_cliffordRestriction o hρ _).map
    ((toPositiveHalfSpinors o hQ b ρ hρ).symm.trans
      (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p)).conjStarAlgEquiv

/-- `C_x(α) ψ` is orthogonal to the infinitesimal gauge direction `i ψ` for the real inner
product: `Re⟪i ψ, C_x(α) ψ⟫ = 0`. -/
theorem re_inner_I_smul_cliffordRestriction_apply (s : SpinCStructure F E 4) {x : X}
    (α : ⋀[ℝ]^2 (E x)) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    (⟪Complex.I • ψ, s.cliffordRestriction o hQ b ρ hρ x α ψ⟫_ℂ).re = 0 := by
  have h := (s.isSelfAdjoint_cliffordRestriction (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ)
    α).isSymmetric.im_inner_self_apply ψ
  rw [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  simpa using h

/-- **`C_x(α)` is trace free.** -/
@[simp]
theorem trace_cliffordRestriction (s : SpinCStructure F E 4) {x : X} (α : ⋀[ℝ]^2 (E x)) :
    LinearMap.trace ℂ (s.halfSpinorBundle o hQ b ρ hρ 1 x)
      (s.cliffordRestriction o hQ b ρ hρ x α) = 0 := by
  let p : s.P x := Classical.arbitrary _
  rw [cliffordRestriction_eq_conj s p]
  exact (LinearMap.trace_conj' _ ((toPositiveHalfSpinors o hQ b ρ hρ).symm.trans
    (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p)).toLinearEquiv).trans
    (SeibergWitten.trace_cliffordRestriction o ρ hQ _)

/-- **The pairing of `q_x` with a two-vector**: `⟪q_x(ψ), α⟫ = Re⟪ψ, C_x(α) ψ⟫ / 4` for every
`α ∈ ⋀² (E x)`, self-dual or not. -/
theorem inner_quadraticTwoForm_eq_re_inner (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (α : ⋀[ℝ]^2 (E x)) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    ⟪s.quadraticTwoForm o hQ b ρ hρ x ψ, α⟫_ℝ =
      (⟪ψ, s.cliffordRestriction o hQ b ρ hρ x α ψ⟫_ℂ).re / 4 := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [cliffordRestriction_mk, quadraticTwoForm_mk, AssociatedBundle.inner_mk,
    ← (toPositiveHalfSpinors o hQ b ρ hρ).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    ← SeibergWitten.inner_quadraticTwoForm_eq_re_inner o ρ hQ hkl]
  refine (exteriorPower.inner_map_map (s.vectorFrame b p).toLinearIsometry _ _).symm.trans ?_
  congr 1
  exact exteriorPower.map_map_symm (s.vectorFrame b p).toLinearEquiv _

/-- **On the wedge of orthogonal vectors the Clifford map is a product of Clifford
multiplications**: `C_x(u ∧ w) ψ = i c(u) c(w) ψ` when `⟪u, w⟫ = 0`, where `c(w) : W⁺_x → W⁻_x`
and `c(u) : W⁻_x → W⁺_x` are Clifford multiplication (`TauCeti.SpinCStructure.cliffordMul`). -/
theorem cliffordRestriction_ιMulti_apply_of_inner_eq_zero (s : SpinCStructure F E 4) {x : X}
    {u w : E x} (h : ⟪u, w⟫_ℝ = 0) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.cliffordRestriction o hQ b ρ hρ x (exteriorPower.ιMulti ℝ 2 ![u, w]) ψ =
      Complex.I • s.cliffordMul o hQ b ρ hρ (ε := (-1 : ℂ)) (neg_neg (1 : ℂ)).symm x u
        (s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) rfl x w ψ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [cliffordRestriction_mk, cliffordMul_mk, cliffordMul_mk, ← AssociatedBundle.mk_smul_scalar,
    exteriorPower.map_apply_ιMulti_two]
  congr 1
  apply (toPositiveHalfSpinors o hQ b ρ hρ).injective
  apply Subtype.ext
  have h' : ⟪s.vectorFrame b p u, s.vectorFrame b p w⟫_ℝ = 0 := by
    rw [LinearIsometryEquiv.inner_map_map, h]
  rw [LinearIsometryEquiv.apply_symm_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv,
    SeibergWitten.coe_cliffordRestriction_ιMulti_apply_of_inner_eq_zero o ρ hQ h']
  simp [map_mul]

/-- The scalar algebra of `cliffordRestriction_ιMulti_apply`. -/
private theorem smul_neg_sq_smul_add_add {M : Type*} [AddCommGroup M] [Module ℂ M] (t n : ℝ)
    (B ψ : M) : (t : ℂ) • ((-n ^ 2 : ℝ) : ℂ) • ψ + B + ((t * n ^ 2 : ℝ) : ℂ) • ψ = B := by
  push_cast
  module

/-- **The Clifford map on a wedge**: `C_x(u ∧ w) ψ = i (c(u) c(w) ψ + ⟪u, w⟫ ψ)`. -/
theorem cliffordRestriction_ιMulti_apply (s : SpinCStructure F E 4) {x : X} (u w : E x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.cliffordRestriction o hQ b ρ hρ x (exteriorPower.ιMulti ℝ 2 ![u, w]) ψ =
      Complex.I • (s.cliffordMul o hQ b ρ hρ (ε := (-1 : ℂ)) (neg_neg (1 : ℂ)).symm x u
        (s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) rfl x w ψ) + ((⟪u, w⟫_ℝ : ℝ) : ℂ) • ψ) := by
  -- Only the component of `w` orthogonal to `u` contributes to `u ∧ w`.
  obtain ⟨y, hy, w, hw, rfl⟩ := (ℝ ∙ u).exists_add_mem_mem_orthogonal w
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw
  have hι : exteriorPower.ιMulti ℝ 2 ![u, t • u + w] = exteriorPower.ιMulti ℝ 2 ![u, w] := by
    rw [exteriorPower.ιMulti_two_add_right, exteriorPower.ιMulti_two_smul_right,
      exteriorPower.ιMulti_two_self, smul_zero, zero_add]
  have hc : s.cliffordMul o hQ b ρ hρ (ε := (-1 : ℂ)) (neg_neg (1 : ℂ)).symm x u
        (s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) rfl x (t • u + w) ψ) =
      (t : ℂ) • ((-‖u‖ ^ 2 : ℝ) : ℂ) • ψ +
        s.cliffordMul o hQ b ρ hρ (ε := (-1 : ℂ)) (neg_neg (1 : ℂ)).symm x u
          (s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) rfl x w ψ) := by
    rw [map_add, LinearMap.add_apply, map_add, _root_.map_smul, LinearMap.smul_apply,
      LinearMap.map_smul_of_tower, cliffordMul_cliffordMul]
    exact congrArg (· + _) (Complex.coe_smul t _).symm
  have hg : ⟪u, t • u + w⟫_ℝ = t * ‖u‖ ^ 2 := by
    rw [inner_add_right, h, add_zero, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hι, cliffordRestriction_ιMulti_apply_of_inner_eq_zero s h, hg, hc]
  exact congrArg (Complex.I • ·) (smul_neg_sq_smul_add_add t ‖u‖ _ ψ).symm

/-- **The Clifford map as a contraction**: for an orthonormal basis `eᵢ` of `E x`,
`i ∑ⱼ ∑ₖ ⟪α, eⱼ ∧ eₖ⟫ c(eⱼ) c(eₖ) ψ = 2 C_x(α) ψ`. This is how the curvature term of a Weitzenböck
formula acts through the Clifford map. -/
theorem sum_sum_inner_smul_cliffordMul_cliffordMul (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ (E x))
    (α : ⋀[ℝ]^2 (E x)) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    ∑ j, ∑ k, ⟪α, exteriorPower.ιMulti ℝ 2 ![e j, e k]⟫_ℝ •
        Complex.I • s.cliffordMul o hQ b ρ hρ (ε := (-1 : ℂ)) (neg_neg (1 : ℂ)).symm x (e j)
          (s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) rfl x (e k) ψ) =
      (2 : ℝ) • s.cliffordRestriction o hQ b ρ hρ x α ψ := by
  rw [← _root_.smul_apply, ← _root_.map_smul, ← e.sum_sum_inner_smul_ιMulti_two α]
  simp only [_root_.map_sum, _root_.map_smul, _root_.sum_apply, _root_.smul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rcases eq_or_ne j k with rfl | hjk
  · -- The diagonal terms vanish on both sides.
    rw [exteriorPower.ιMulti_two_self, inner_zero_right, zero_smul, zero_smul]
  · rw [cliffordRestriction_ιMulti_apply_of_inner_eq_zero s (e.orthonormal.2 hjk)]

/-- **The Clifford map is bounded**: `‖C_x(α) ψ‖ ≤ √2 ‖α‖ ‖ψ‖`. -/
theorem norm_cliffordRestriction_apply_le (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (α : ⋀[ℝ]^2 (E x)) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    ‖s.cliffordRestriction o hQ b ρ hρ x α ψ‖ ≤ √2 * ‖α‖ * ‖ψ‖ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [cliffordRestriction_mk, AssociatedBundle.norm_mk, AssociatedBundle.norm_mk,
    LinearIsometryEquiv.norm_map, ← (toPositiveHalfSpinors o hQ b ρ hρ).norm_map ψ,
    ← exteriorPower.norm_map_linearIsometryEquiv (s.vectorFrame b p) α]
  exact SeibergWitten.norm_cliffordRestriction_apply_le o hQ hρ _ _

/-- **The quadratic form of the action of a two-vector**: `|Re⟪C_x(α) ψ, ψ⟫| ≤ √2 ‖α‖ ‖ψ‖²`. -/
theorem abs_re_inner_cliffordRestriction_apply_self_le (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (α : ⋀[ℝ]^2 (E x)) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    |(⟪s.cliffordRestriction o hQ b ρ hρ x α ψ, ψ⟫_ℂ).re| ≤ √2 * ‖α‖ * ‖ψ‖ ^ 2 :=
  calc _ ≤ ‖s.cliffordRestriction o hQ b ρ hρ x α ψ‖ * ‖ψ‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ √2 * ‖α‖ * ‖ψ‖ * ‖ψ‖ := by
        gcongr
        exact s.norm_cliffordRestriction_apply_le _ _
    _ = √2 * ‖α‖ * ‖ψ‖ ^ 2 := by ring

/-- An endomorphism of `W⁺_x` commuting with all products `c(u) c(w)` commutes with the Clifford map
`C_x` of every two-vector: the two-vectors `u ∧ w` with `u ⟂ w` span. -/
theorem apply_cliffordRestriction_of_forall_apply_cliffordMul (s : SpinCStructure F E 4)
    {x : X} {T : Module.End ℂ (s.halfSpinorBundle o hQ b ρ hρ 1 x)}
    (hT : ∀ (u w : E x) φ, T (s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x u
        (s.cliffordMul o hQ b ρ hρ rfl x w φ)) =
      s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x u
        (s.cliffordMul o hQ b ρ hρ rfl x w (T φ)))
    (α : ⋀[ℝ]^2 (E x)) (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    T (s.cliffordRestriction o hQ b ρ hρ x α φ) = s.cliffordRestriction o hQ b ρ hρ x α (T φ) := by
  induction exteriorPower.mem_span_ιMulti α using Submodule.span_induction with
  | mem α hα =>
    obtain ⟨v, rfl⟩ := hα
    obtain ⟨w, hperp, hw⟩ := exteriorPower.exists_inner_eq_zero_and_ιMulti_two_eq (v 0) (v 1)
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, hw, cliffordRestriction_ιMulti_apply_of_inner_eq_zero s hperp,
      cliffordRestriction_ιMulti_apply_of_inner_eq_zero s hperp, _root_.map_smul, hT]
  | zero => simp
  | add α β _ _ hα hβ => simp only [_root_.map_add, _root_.add_apply, hα, hβ]
  | smul r α _ hα =>
    simp only [_root_.map_smul, _root_.smul_apply, ← Complex.coe_smul r, hα]

/-- **The commutant of Clifford multiplication on `W⁺` is `ℂ`.** When `W⁺` has complex rank two, an
endomorphism of `W⁺_x` commuting with all products `c(u) c(w)` of two Clifford multiplications is
half its trace. -/
theorem eq_trace_div_two_smul_of_forall_apply_cliffordMul
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (s : SpinCStructure F E 4)
    {x : X} {T : Module.End ℂ (s.halfSpinorBundle o hQ b ρ hρ 1 x)}
    (hT : ∀ (u w : E x) φ, T (s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x u
        (s.cliffordMul o hQ b ρ hρ rfl x w φ)) =
      s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x u
        (s.cliffordMul o hQ b ρ hρ rfl x w (T φ))) :
    T = (LinearMap.trace ℂ _ T / 2) • 1 := by
  -- `C_x(q(ψ)) = Q₀(ψ)`, so `T` commutes with every `Q₀(ψ)`.
  obtain ⟨a, ha⟩ := SeibergWitten.exists_eq_smul_one_of_forall_apply_quadraticEnd (T := T)
    fun ψ ↦ by
      rw [← cliffordRestriction_quadraticTwoForm h₂]
      exact apply_cliffordRestriction_of_forall_apply_cliffordMul s hT _ _
  have hrank : finrank ℂ (s.halfSpinorBundle o hQ b ρ hρ 1 x) = 2 := by
    rw [finrank_halfSpinorBundle, ← positiveHalfSpinors_eq_eigenspace, h₂]
  have htr : LinearMap.trace ℂ _ T = a * 2 := by
    rw [ha, _root_.map_smul, LinearMap.trace_one, hrank, smul_eq_mul, Nat.cast_ofNat]
  rw [htr, mul_div_cancel_right₀ _ two_ne_zero, ← ha]

/-- **The quadratic two-form tested on `u ∧ v`.** For vectors `u` and `v` of the fibre at `x` of a
bundle of rank four with a `Spinᶜ` structure, and a positive half-spinor `ψ`,

`Re⟪ψ, c(u) c(v) (i ψ)⟫ = 4 ⟨u♭ ∧ v♭, q_x(ψ)⟩`,

where `u♭ = ⟪u, ·⟫`. -/
theorem re_inner_cliffordMul_cliffordMul_I_smul (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (u v : E x) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    (⟪ψ, s.cliffordMul o hQ b ρ hρ (ε := (-1 : ℂ)) (neg_neg (1 : ℂ)).symm x u
        (s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) rfl x v (Complex.I • ψ))⟫_ℂ).re =
      4 * alternatingFormInner (E x) 2
        ((ContinuousAlternatingMap.ofSubsingleton ℝ (E x) ℝ (0 : Fin 1) (innerSL ℝ u)).wedge
          (ContinuousAlternatingMap.ofSubsingleton ℝ (E x) ℝ (0 : Fin 1) (innerSL ℝ v)))
        (alternatingFormEquiv (E x) 2 (s.quadraticTwoForm o hQ b ρ hρ x ψ)) := by
  -- Only the component `w` of `v` orthogonal to `u` contributes, to either side.
  obtain ⟨y, hy, w, hw, rfl⟩ := (ℝ ∙ u).exists_add_mem_mem_orthogonal v
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw
  have hι : exteriorPower.ιMulti ℝ 2 ![u, t • u + w] = exteriorPower.ιMulti ℝ 2 ![u, w] := by
    rw [exteriorPower.ιMulti_two_add_right, exteriorPower.ιMulti_two_smul_right,
      exteriorPower.ιMulti_two_self, smul_zero, zero_add]
  rw [ofSubsingleton_innerSL_eq_alternatingFormEquiv_ιMulti (t • u + w),
    ← alternatingFormEquiv_ιMulti_pair, hι, alternatingFormInner_alternatingFormEquiv,
    real_inner_comm, inner_quadraticTwoForm_eq_re_inner,
    cliffordRestriction_ιMulti_apply_of_inner_eq_zero s h]
  simp only [map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.map_smul_of_tower, cliffordMul_cliffordMul, smul_add, inner_add_right,
    Complex.add_re, inner_smul_right, inner_smul_right_eq_smul, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]
  ring

end TauCeti.SpinCStructure

/-! ### Equivalences of `Spinᶜ` structures -/

namespace TauCeti.OrthonormalFrameLift.Equiv

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {s t : SpinCStructure F E 4}

/-- **Equivalences of `Spinᶜ` structures intertwine the Clifford maps**: the isomorphism
`[p, ψ] ↦ [φ p, ψ]` of positive half-spinor bundles induced by an equivalence `φ : s ≃ t`
(`TauCeti.PrincipalBundle.Equiv.associatedContinuousLinearEquiv`) satisfies
`C_x(α) (φ ψ) = φ (C_x(α) ψ)` for every `α ∈ ⋀² (E x)`. -/
@[simp]
theorem cliffordRestriction_associatedContinuousLinearEquiv (φ : s.Equiv t) {x : X}
    (α : ⋀[ℝ]^2 (E x)) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    t.cliffordRestriction o hQ b ρ hρ x α
        (φ.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ 1) x ψ) =
      φ.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ 1) x
        (s.cliffordRestriction o hQ b ρ hρ x α ψ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    SpinCStructure.cliffordRestriction_mk, SpinCStructure.cliffordRestriction_mk,
    PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk, vectorFrame_toEquiv]

/-- **Equivalences of `Spinᶜ` structures preserve the quadratic two-form**: for the isomorphism
`[p, ψ] ↦ [φ p, ψ]` of positive half-spinor bundles induced by an equivalence `φ : s ≃ t`,
`q_x(φ ψ) = q_x(ψ)` in `⋀² (E x)`. -/
@[simp]
theorem quadraticTwoForm_associatedContinuousLinearEquiv (φ : s.Equiv t) {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    t.quadraticTwoForm o hQ b ρ hρ x
        (φ.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ 1) x ψ) =
      s.quadraticTwoForm o hQ b ρ hρ x ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    SpinCStructure.quadraticTwoForm_mk, SpinCStructure.quadraticTwoForm_mk, vectorFrame_toEquiv]

end TauCeti.OrthonormalFrameLift.Equiv
