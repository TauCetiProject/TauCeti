/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.QuadraticTwoForm
public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Map
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Bilinear
public import TauCeti.Topology.VectorBundle.SpinStructure.TwoForm

/-!
# The quadratic two-form of a `Spinᶜ` structure as a smooth bundle map

Let `s` be a `Spinᶜ` structure of rank four on a real vector bundle `E → X` with fibre inner
products, with positive half-spinor bundle `W⁺ = s.halfSpinorBundle o hQ b ρ hρ 1` and bundle of
two-vectors `Λ²_s = P ×_{Spinᶜ(4)} ⋀² V` (`TauCeti.SpinCStructure.twoFormBundle`), whose fibres are
identified with `⋀² (E x)` (`TauCeti.SpinCStructure.twoFormEquiv`). On every fibre the quadratic
two-form `q_x : W⁺_x → ⋀² (E x)` (`TauCeti.SpinCStructure.quadraticTwoForm`) is the model map
`q(ψ) = τ(ψψ*) / 4` read in a frame; it is the term `q(Ψ)` of the curvature equation
`F_A⁺ = q(Ψ) + η` of the Seiberg–Witten equations. This file shows that `ψ ↦ q(ψ)` sends smooth
sections of `W⁺` to smooth sections of `Λ²_s`, so that the curvature equation is an equation
between smooth sections of one bundle.

**The model.** On the model positive half-spinors `S⁺`, the quadratic two-form is a
`Spinᶜ(4)`-equivariant map `S⁺ → ⋀² V`, `q(g ψ) = π(g) q(ψ)`
(`Orientation.HalfSpinModel.quadraticTwoFormHom`), by the equivariance of `q` on the model
half-spinors (`Orientation.HalfSpinModel.quadraticTwoForm_toPositiveHalfSpinors_smul`). Its real
polarization `q'(ψ, φ) = q(ψ + φ) - q(ψ) - q(φ)`, which is the real derivative of `q`
(`TauCeti.SeibergWitten.hasFDerivAt_quadraticTwoForm`), is a real-bilinear map
`S⁺ × S⁺ → ⋀² V` (`Orientation.HalfSpinModel.quadraticTwoFormPolarL`), equivariant in the same way
(`Orientation.HalfSpinModel.quadraticTwoFormPolarL_smul_smul`). Since `q` is smooth
(`TauCeti.SeibergWitten.contDiff_quadraticTwoForm`), so is the equivariant map
(`Orientation.HalfSpinModel.contDiff_quadraticTwoFormHom`).

**The bundle maps.** An equivariant map of model fibres descends to the associated bundles
(`TauCeti.AssociatedBundle.map`). Through the identification of `⋀² (E x)` with `Λ²_s x`, the
descent of the model `q` is `q_x` (`TauCeti.SpinCStructure.twoFormEquiv_quadraticTwoForm`). An
equivariant bilinear map descends to a fibrewise bilinear map
(`TauCeti.AssociatedBundle.bilinearMap`); the descended polarization `q' : W⁺ × W⁺ → Λ²_s`
(`TauCeti.SpinCStructure.quadraticTwoFormPolarBundle`) is the model map in every frame,
`q' [p, ψ] [p, φ] = [p, q'(ψ, φ)]`, and it is the polarization of `q_x`:

* `q'_x(ψ, φ) = q'_x(φ, ψ)` (`TauCeti.SpinCStructure.quadraticTwoFormPolarBundle_comm`);
* `q'_x(ψ, ψ) = 2 q_x(ψ)` (`TauCeti.SpinCStructure.quadraticTwoFormPolarBundle_self`);
* `q_x(ψ + φ) = q_x(ψ) + q_x(φ) + q'_x(ψ, φ)` (`TauCeti.SpinCStructure.quadraticTwoForm_add`).

**Smoothness.** A smooth equivariant map of model fibres induces a smooth map of associated
bundles (`ContMDiff.associatedBundleTotalSpaceMap`), so `q(ψ)` is a `C^n` section of `Λ²_s` for a
`C^n` section `ψ` of `W⁺` (`ContMDiff.quadraticTwoForm`, with the local versions
`ContMDiffWithinAt.quadraticTwoForm`, `ContMDiffAt.quadraticTwoForm` and
`ContMDiffOn.quadraticTwoForm`). In every associated chart the descended polarization is the
constant model map, so it is a `C^n` section of the bundle `Hom (W⁺, Hom (W⁺, Λ²_s))` for every `n`
(`TauCeti.SpinCStructure.contMDiff_quadraticTwoFormPolarBundle`), and it sends `C^n` sections `Ψ`
and `ψ` of `W⁺` to the `C^n` section `q'(Ψ, ψ)` of `Λ²_s` (`ContMDiff.quadraticTwoFormPolarBundle`):
this is the term of the linearization of the curvature equation at a smooth spinor `Ψ`. As for the
Clifford map (`TauCeti.SpinCStructure.contMDiff_cliffordRestrictionTwoFormBundle`), smoothness is
measured in the charts of the associated bundles, which are those of the principal bundle `P`; no
smoothness of `P` itself is used.

## Main definitions

* `Orientation.HalfSpinModel.quadraticTwoFormHom`: the model quadratic two-form as an equivariant
  map `S⁺ → ⋀² V`.
* `Orientation.HalfSpinModel.quadraticTwoFormPolarL`: its polarization as a continuous
  real-bilinear map `S⁺ × S⁺ → ⋀² V`.
* `TauCeti.SpinCStructure.quadraticTwoFormPolarBundle`: the polarization
  `W⁺_x → Hom_ℝ (W⁺_x, Λ²_s x)` on the fibres of the half-spinor bundle.

## Main results

* `Orientation.HalfSpinModel.quadraticTwoFormPolarL_smul_smul`: the model polarization is
  equivariant.
* `TauCeti.SpinCStructure.twoFormEquiv_quadraticTwoForm`: `q_x` is the descent of the model `q`.
* `TauCeti.SpinCStructure.quadraticTwoFormPolarBundle_self`,
  `TauCeti.SpinCStructure.quadraticTwoForm_add`: the descended polarization is the polarization of
  `q_x`.
* `TauCeti.SpinCStructure.quadraticTwoFormPolarBundle_comm`: it is symmetric.
* `TauCeti.SpinCStructure.cliffordRestriction_twoFormEquiv_symm_quadraticTwoFormPolarBundle`,
  `TauCeti.SpinCStructure.inner_twoFormEquiv_symm_quadraticTwoFormPolarBundle`,
  `TauCeti.SpinCStructure.norm_twoFormEquiv_symm_quadraticTwoFormPolarBundle_sq`: its image under
  the Clifford map, its pairing `⟪q'_x(ψ, φ), α⟫ = Re⟪φ, C_x(α) ψ⟫ / 2` with two-vectors and its
  norm `‖q'_x(ψ, φ)‖² = (‖ψ‖² ‖φ‖² - Re⟪i ψ, φ⟫²) / 2`.
* `ContMDiff.quadraticTwoForm`: `q` sends `C^n` sections of `W⁺` to `C^n` sections of `Λ²_s`.
* `TauCeti.SpinCStructure.contMDiff_quadraticTwoFormPolarBundle`: the descended polarization is a
  `C^n` section of the iterated Hom bundle.
* `ContMDiff.quadraticTwoFormPolarBundle`: the descended polarization preserves `C^n` sections.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §§10.7 and 10.9.
-/

public section

noncomputable section

open Bundle MulOpposite Module TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped Manifold ContDiff InnerProductSpace

universe w

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_smoothQuadraticSpace : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- The dimension of `V`, in the form taken by the Hodge star of two-forms. -/
local notation "hkl" => (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V)

/-! ### The model quadratic two-form and its polarization -/

namespace Orientation.HalfSpinModel

open TauCeti.SeibergWitten TauCeti.SpinCStructure.TwoFormModel

variable (o hQ b ρ hρ) in
/-- **The polarization of the model quadratic two-form** `(ψ, φ) ↦ q'(ψ, φ)` on the model positive
half-spinors, as a continuous real-bilinear map with values in the model two-vectors: the
polarization `TauCeti.SeibergWitten.quadraticTwoFormPolar` read through `toPositiveHalfSpinors`. -/
def quadraticTwoFormPolarL :
    o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ]
      o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] TauCeti.SpinCStructure.TwoFormModel hQ b :=
  let e : o.HalfSpinModel hQ b ρ hρ 1 →ₗ[ℝ] positiveHalfSpinors o ρ :=
    (toPositiveHalfSpinors o hQ b ρ hρ).toLinearEquiv.toLinearMap.restrictScalars ℝ
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun ψ φ ↦ (toExteriorPower (hQ := hQ) (b := b)).symm
        (quadraticTwoFormPolar o ρ hkl (e ψ) (e φ) : ⋀[ℝ]^2 V))
      (fun _ _ _ ↦ by simp only [map_add, add_apply, Submodule.coe_add])
      (fun _ _ _ ↦ by simp only [map_smul, smul_apply, Submodule.coe_smul])
      (fun _ _ _ ↦ by simp only [map_add, Submodule.coe_add])
      (fun _ _ _ ↦ by simp only [map_smul, Submodule.coe_smul]))

/-- The model polarization is `q'(ψ, φ)`, read through `toPositiveHalfSpinors`. -/
theorem quadraticTwoFormPolarL_apply_apply (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    quadraticTwoFormPolarL o hQ b ρ hρ ψ φ = (toExteriorPower (hQ := hQ) (b := b)).symm
      (quadraticTwoFormPolar o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ)
        (toPositiveHalfSpinors o hQ b ρ hρ φ) : ⋀[ℝ]^2 V) :=
  (rfl)

/-- The model polarization is `q'(ψ, φ)`, read through `toPositiveHalfSpinors`. -/
@[simp]
theorem toExteriorPower_quadraticTwoFormPolarL_apply_apply (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    toExteriorPower (quadraticTwoFormPolarL o hQ b ρ hρ ψ φ) =
      (quadraticTwoFormPolar o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ)
        (toPositiveHalfSpinors o hQ b ρ hρ φ) : ⋀[ℝ]^2 V) := by
  rw [quadraticTwoFormPolarL_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- **`Spinᶜ` equivariance of the model polarization**: `q'(g ψ, g φ) = g q'(ψ, φ)` for
`g ∈ Spinᶜ(4)`, acting on the two-vectors through its rotation. -/
theorem quadraticTwoFormPolarL_smul_smul (g : SpinC) (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    quadraticTwoFormPolarL o hQ b ρ hρ (g • ψ) (g • φ) =
      g • quadraticTwoFormPolarL o hQ b ρ hρ ψ φ := by
  apply (toExteriorPower (hQ := hQ) (b := b)).injective
  rw [toExteriorPower_quadraticTwoFormPolarL_apply_apply, toExteriorPower_smul,
    toExteriorPower_quadraticTwoFormPolarL_apply_apply,
    quadraticTwoFormPolar_toPositiveHalfSpinors_smul]

/-- On the diagonal the model polarization is `2 q`. -/
theorem toExteriorPower_quadraticTwoFormPolarL_self (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    toExteriorPower (quadraticTwoFormPolarL o hQ b ρ hρ ψ ψ) =
      (2 : ℝ) • (quadraticTwoForm o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ) : ⋀[ℝ]^2 V) := by
  rw [toExteriorPower_quadraticTwoFormPolarL_apply_apply, quadraticTwoFormPolar_self,
    Submodule.coe_smul]

variable (o hQ b ρ hρ) in
/-- **The model quadratic two-form** `ψ ↦ q(ψ)` on the model positive half-spinors, with values in
the model two-vectors, as a `Spinᶜ(4)`-equivariant map: `q(g ψ) = g q(ψ)`, with `g` acting on the
two-vectors through its rotation. It is `TauCeti.SeibergWitten.quadraticTwoForm` read through
`toPositiveHalfSpinors`. -/
def quadraticTwoFormHom :
    o.HalfSpinModel hQ b ρ hρ 1 →[SpinC] TauCeti.SpinCStructure.TwoFormModel hQ b where
  toFun ψ := (toExteriorPower (hQ := hQ) (b := b)).symm
    (quadraticTwoForm o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ) : ⋀[ℝ]^2 V)
  map_smul' g ψ := by
    apply (toExteriorPower (hQ := hQ) (b := b)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, id_eq, toExteriorPower_smul,
      LinearIsometryEquiv.apply_symm_apply, quadraticTwoForm_toPositiveHalfSpinors_smul]

/-- The model quadratic two-form is `q(ψ)`, read through `toPositiveHalfSpinors`. -/
theorem quadraticTwoFormHom_apply (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    quadraticTwoFormHom o hQ b ρ hρ ψ = (toExteriorPower (hQ := hQ) (b := b)).symm
      (quadraticTwoForm o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ) : ⋀[ℝ]^2 V) :=
  (rfl)

/-- The model quadratic two-form is `q(ψ)`, read through `toPositiveHalfSpinors`. -/
@[simp]
theorem toExteriorPower_quadraticTwoFormHom_apply (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    toExteriorPower (quadraticTwoFormHom o hQ b ρ hρ ψ) =
      (quadraticTwoForm o ρ hkl (toPositiveHalfSpinors o hQ b ρ hρ ψ) : ⋀[ℝ]^2 V) := by
  rw [quadraticTwoFormHom_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The model polarization is the second difference of the model quadratic two-form:
`q'(ψ, φ) = q(ψ + φ) - q(ψ) - q(φ)`. -/
theorem quadraticTwoFormPolarL_eq_sub (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    quadraticTwoFormPolarL o hQ b ρ hρ ψ φ = quadraticTwoFormHom o hQ b ρ hρ (ψ + φ) -
      quadraticTwoFormHom o hQ b ρ hρ ψ - quadraticTwoFormHom o hQ b ρ hρ φ := by
  apply (toExteriorPower (hQ := hQ) (b := b)).injective
  simp only [map_sub, map_add, toExteriorPower_quadraticTwoFormPolarL_apply_apply,
    toExteriorPower_quadraticTwoFormHom_apply, quadraticTwoForm_add, Submodule.coe_add]
  abel

/-- The model quadratic two-form is a smooth map of the underlying real vector spaces. -/
theorem contDiff_quadraticTwoFormHom {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadraticTwoFormHom o hQ b ρ hρ) :=
  ((toExteriorPower (hQ := hQ) (b := b)).symm.toLinearIsometry.comp
    (Submodule.subtypeₗᵢ _)).toContinuousLinearMap.contDiff.comp
      ((contDiff_quadraticTwoForm o ρ hkl).comp
        ((toPositiveHalfSpinors o hQ b ρ hρ).toContinuousLinearEquiv.contDiff.restrict_scalars ℝ))

end Orientation.HalfSpinModel

/-! ### The quadratic two-form and its polarization on the half-spinor bundle -/

namespace TauCeti.SpinCStructure

open Orientation.HalfSpinModel TwoFormModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

variable (o hQ b ρ hρ) in
/-- **The polarization of the quadratic two-form on the half-spinor bundle**
`W⁺_x → Hom_ℝ (W⁺_x, Λ²_s x)` of a `Spinᶜ` structure of rank four: the model polarization
`(ψ, φ) ↦ q'(ψ, φ)` descended to the associated bundles, so that `q' [p, ψ] [p, φ] = [p, q'(ψ, φ)]`
in every frame `p` (`TauCeti.SpinCStructure.quadraticTwoFormPolarBundle_mk`). Through `twoFormEquiv`
it is the polarization of `q_x` (`TauCeti.SpinCStructure.quadraticTwoForm_add`). -/
def quadraticTwoFormPolarBundle (s : SpinCStructure F E 4) (x : X) :
    s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ]
      s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] s.twoFormBundle hQ b x :=
  AssociatedBundle.bilinearMap (quadraticTwoFormPolarL o hQ b ρ hρ)
    quadraticTwoFormPolarL_smul_smul x

/-- **The polarization in a frame**: `q' [p, ψ] [p, φ] = [p, q'(ψ, φ)]`. -/
@[simp]
theorem quadraticTwoFormPolarBundle_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    s.quadraticTwoFormPolarBundle o hQ b ρ hρ x (AssociatedBundle.mk SpinC p ψ)
        (AssociatedBundle.mk SpinC p φ) =
      AssociatedBundle.mk SpinC p (quadraticTwoFormPolarL o hQ b ρ hρ ψ φ) :=
  AssociatedBundle.bilinearMap_mk (quadraticTwoFormPolarL o hQ b ρ hρ)
    quadraticTwoFormPolarL_smul_smul p ψ φ

/-- **The polarization of `q_x` is symmetric**: `q'_x(ψ, φ) = q'_x(φ, ψ)`. -/
theorem quadraticTwoFormPolarBundle_comm (s : SpinCStructure F E 4) {x : X}
    (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoFormPolarBundle o hQ b ρ hρ x ψ φ =
      s.quadraticTwoFormPolarBundle o hQ b ρ hρ x φ ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  obtain ⟨φ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC)
    (F := o.HalfSpinModel hQ b ρ hρ 1) p).2 φ
  rw [quadraticTwoFormPolarBundle_mk, quadraticTwoFormPolarBundle_mk,
    quadraticTwoFormPolarL_apply_apply, quadraticTwoFormPolarL_apply_apply,
    SeibergWitten.quadraticTwoFormPolar_comm]

/-- **The polarization of `q_x` on the diagonal**: `q'_x(ψ, ψ) = 2 q_x(ψ)`, through the
identification of `⋀² (E x)` with `Λ²_s x`. -/
@[simp]
theorem quadraticTwoFormPolarBundle_self (s : SpinCStructure F E 4) {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoFormPolarBundle o hQ b ρ hρ x ψ ψ =
      (2 : ℝ) • s.twoFormEquiv hQ b x (s.quadraticTwoForm o hQ b ρ hρ x ψ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  apply (s.twoFormEquiv hQ b x).symm.injective
  rw [map_smul, LinearEquiv.symm_apply_apply, quadraticTwoFormPolarBundle_mk, twoFormEquiv_symm_mk,
    toExteriorPower_quadraticTwoFormPolarL_self, quadraticTwoForm_mk, map_smul]

/-- **Real polarization of `q_x`**: `q_x(ψ + φ) = q_x(ψ) + q_x(φ) + q'_x(ψ, φ)`, through the
identification of `⋀² (E x)` with `Λ²_s x`. -/
theorem quadraticTwoForm_add (s : SpinCStructure F E 4) {x : X}
    (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoForm o hQ b ρ hρ x (ψ + φ) =
      s.quadraticTwoForm o hQ b ρ hρ x ψ + s.quadraticTwoForm o hQ b ρ hρ x φ +
        (s.twoFormEquiv hQ b x).symm (s.quadraticTwoFormPolarBundle o hQ b ρ hρ x ψ φ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  obtain ⟨φ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC)
    (F := o.HalfSpinModel hQ b ρ hρ 1) p).2 φ
  rw [← AssociatedBundle.mk_add, quadraticTwoForm_mk, quadraticTwoForm_mk, quadraticTwoForm_mk,
    quadraticTwoFormPolarBundle_mk, twoFormEquiv_symm_mk,
    toExteriorPower_quadraticTwoFormPolarL_apply_apply, map_add,
    SeibergWitten.quadraticTwoForm_add, Submodule.coe_add, Submodule.coe_add, map_add, map_add]

/-- **The Clifford map of the polarization**: `C_x(q'_x(ψ, φ)) = ψφ* + φψ* - Re⟪ψ, φ⟫ Id` in complex
rank two, the polarization of `C_x(q_x(ψ)) = ψψ* - (‖ψ‖² / 2) Id`. -/
theorem cliffordRestriction_twoFormEquiv_symm_quadraticTwoFormPolarBundle
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (s : SpinCStructure F E 4) {x : X}
    (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.cliffordRestriction o hQ b ρ hρ x
        ((s.twoFormEquiv hQ b x).symm (s.quadraticTwoFormPolarBundle o hQ b ρ hρ x ψ φ)) =
      SeibergWitten.quadraticEndPolar ψ φ := by
  have h := congrArg (s.cliffordRestriction o hQ b ρ hρ x) (s.quadraticTwoForm_add ψ φ)
  simp only [map_add, cliffordRestriction_quadraticTwoForm h₂, SeibergWitten.quadraticEnd_add]
    at h
  exact (add_left_cancel h).symm

/-- **The pairing of the polarization with a two-vector**:
`⟪q'_x(ψ, φ), α⟫ = Re⟪φ, C_x(α) ψ⟫ / 2`. -/
theorem inner_twoFormEquiv_symm_quadraticTwoFormPolarBundle (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (α : ⋀[ℝ]^2 (E x)) (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    ⟪(s.twoFormEquiv hQ b x).symm (s.quadraticTwoFormPolarBundle o hQ b ρ hρ x ψ φ), α⟫_ℝ =
      (⟪φ, s.cliffordRestriction o hQ b ρ hρ x α ψ⟫_ℂ).re / 2 := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  obtain ⟨φ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC)
    (F := o.HalfSpinModel hQ b ρ hρ 1) p).2 φ
  -- Move `α` into the frame `p`, where both sides are the model identity.
  have hα : α = exteriorPower.map 2 (s.vectorFrame b p).symm.toLinearMap
      (exteriorPower.map 2 (s.vectorFrame b p).toLinearMap α) := by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    simp
  rw [quadraticTwoFormPolarBundle_mk, twoFormEquiv_symm_mk,
    toExteriorPower_quadraticTwoFormPolarL_apply_apply, cliffordRestriction_mk,
    AssociatedBundle.inner_mk,
    ← LinearIsometryEquiv.inner_map_map (toPositiveHalfSpinors o hQ b ρ hρ),
    LinearIsometryEquiv.apply_symm_apply,
    ← SeibergWitten.inner_quadraticTwoFormPolar_eq_re_inner o hQ hkl hρ]
  conv_lhs => rw [hα]
  exact exteriorPower.inner_map_map (s.vectorFrame b p).symm.toLinearIsometry _ _

/-- **The norm of the polarization**: `‖q'_x(ψ, φ)‖² = (‖ψ‖² ‖φ‖² - Re⟪i ψ, φ⟫²) / 2` in complex
rank two. So `φ ↦ q'_x(ψ, φ)` is `‖ψ‖ / √2` times an isometry on the real orthogonal complement of
the infinitesimal phase direction `i ψ`, which it annihilates. -/
theorem norm_twoFormEquiv_symm_quadraticTwoFormPolarBundle_sq
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    ‖(s.twoFormEquiv hQ b x).symm (s.quadraticTwoFormPolarBundle o hQ b ρ hρ x ψ φ)‖ ^ 2 =
      (‖ψ‖ ^ 2 * ‖φ‖ ^ 2 - (⟪Complex.I • ψ, φ⟫_ℂ).re ^ 2) / 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_twoFormEquiv_symm_quadraticTwoFormPolarBundle,
    cliffordRestriction_twoFormEquiv_symm_quadraticTwoFormPolarBundle h₂,
    SeibergWitten.quadraticEndPolar_apply_apply, ← inner_conj_symm φ ψ]
  simp only [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_left,
    inner_self_eq_norm_sq_to_K, ← inner_conj_symm φ ψ]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.sub_re, Complex.add_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.conj_I, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **The quadratic two-form as an associated map**: through the identification of `⋀² (E x)` with
`Λ²_s x`, `q_x` is the map of associated bundles induced by the equivariant model map
`Orientation.HalfSpinModel.quadraticTwoFormHom`. -/
theorem twoFormEquiv_quadraticTwoForm (s : SpinCStructure F E 4) {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.twoFormEquiv hQ b x (s.quadraticTwoForm o hQ b ρ hρ x ψ) =
      AssociatedBundle.map (quadraticTwoFormHom o hQ b ρ hρ) ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  apply (s.twoFormEquiv hQ b x).symm.injective
  rw [LinearEquiv.symm_apply_apply, AssociatedBundle.map_mk, twoFormEquiv_symm_mk,
    quadraticTwoForm_mk, toExteriorPower_quadraticTwoFormHom_apply]

section Smooth

variable {n : ℕ∞ω} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]

/-- **The polarization of the quadratic two-form is a smooth bundle map**: `x ↦ q'_x` is a `C^n`
section of the bundle `Hom (W⁺, Hom (W⁺, Λ²_s))`, for every `n`, in the charts of the associated
bundles. -/
theorem contMDiff_quadraticTwoFormPolarBundle (s : SpinCStructure F E 4) :
    ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ]
        o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] TwoFormModel hQ b)) n
      (fun x ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ]
        o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] TwoFormModel hQ b) x
          (s.quadraticTwoFormPolarBundle o hQ b ρ hρ x)) :=
  AssociatedBundle.contMDiff_bilinearMap _ _

end Smooth

end TauCeti.SpinCStructure

/-! ### Smooth sections -/

section Smooth

open TauCeti TauCeti.SpinCStructure Orientation.HalfSpinModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {n : ℕ∞ω} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {s : SpinCStructure F E 4} {f : M → X} {ψ φ : ∀ m, s.halfSpinorBundle o hQ b ρ hρ 1 (f m)}
  {t : Set M} {m₀ : M}

/-- **The polarization of the quadratic two-form preserves smooth sections**: for `C^n` families
`ψ` and `φ` of positive half-spinors over a common base map, `q'(ψ, φ)` is a `C^n` family of
two-vectors. -/
theorem ContMDiff.quadraticTwoFormPolarBundle
    (hψ : ContMDiff IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ (⟨f m, ψ m⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1))))
    (hφ : ContMDiff IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ (⟨f m, φ m⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1)))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.quadraticTwoFormPolarBundle o hQ b ρ hρ (f m) (ψ m) (φ m)⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) :=
  hψ.associatedBundleBilinearMap _ _ hφ

/-- **The quadratic two-form preserves families `C^n` within a set at a point**: if a family `ψ`
of positive half-spinors over a base map is `C^n` within `t` at `m₀`, so is the family `q(ψ)` of
two-vectors. -/
theorem ContMDiffWithinAt.quadraticTwoForm
    (hψ : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ (⟨f m, ψ m⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1))) t m₀) :
    ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.twoFormEquiv hQ b (f m) (s.quadraticTwoForm o hQ b ρ hρ (f m) (ψ m))⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) t m₀ := by
  simpa only [twoFormEquiv_quadraticTwoForm] using
    hψ.associatedBundleMap (quadraticTwoFormHom o hQ b ρ hρ)
      contDiff_quadraticTwoFormHom.contMDiff.contMDiffAt

/-- **The quadratic two-form preserves families `C^n` at a point.** -/
theorem ContMDiffAt.quadraticTwoForm
    (hψ : ContMDiffAt IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ (⟨f m, ψ m⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1))) m₀) :
    ContMDiffAt IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.twoFormEquiv hQ b (f m) (s.quadraticTwoForm o hQ b ρ hρ (f m) (ψ m))⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) m₀ := by
  simpa only [twoFormEquiv_quadraticTwoForm] using
    ContMDiffAt.associatedBundleMap (quadraticTwoFormHom o hQ b ρ hρ)
      contDiff_quadraticTwoFormHom.contMDiff.contMDiffAt hψ

/-- **The quadratic two-form preserves families `C^n` on a set.** -/
theorem ContMDiffOn.quadraticTwoForm
    (hψ : ContMDiffOn IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ (⟨f m, ψ m⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1))) t) :
    ContMDiffOn IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.twoFormEquiv hQ b (f m) (s.quadraticTwoForm o hQ b ρ hρ (f m) (ψ m))⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) t := by
  simpa only [twoFormEquiv_quadraticTwoForm] using
    hψ.associatedBundleMap (quadraticTwoFormHom o hQ b ρ hρ) contDiff_quadraticTwoFormHom.contMDiff

/-- **The quadratic two-form preserves smooth sections**: for a `C^n` family `ψ` of positive
half-spinors over a base map, `q(ψ)` is a `C^n` family of two-vectors. In particular `q` sends
`C^n` sections of `W⁺` to `C^n` sections of `Λ²_s`. -/
theorem ContMDiff.quadraticTwoForm
    (hψ : ContMDiff IM (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun m ↦ (⟨f m, ψ m⟩ :
        TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1)))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.twoFormEquiv hQ b (f m) (s.quadraticTwoForm o hQ b ρ hρ (f m) (ψ m))⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) := by
  simpa only [twoFormEquiv_quadraticTwoForm] using
    ContMDiff.associatedBundleMap (quadraticTwoFormHom o hQ b ρ hρ)
      contDiff_quadraticTwoFormHom.contMDiff hψ

end Smooth
