/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.HalfSpin

/-!
# The charge-conjugate half-spin representation of the Spinᶜ quotient

Charge conjugation of `Spinᶜ(4)` is the smooth involutive automorphism `χ : [s, z] ↦ [s, z⁻¹]`
(`CliffordAlgebra.spinCGroup.chargeConj`, smooth by
`CliffordAlgebra.spinCGroup.contMDiff_realChargeConj`). The charge conjugate of a `Spinᶜ`
structure with principal bundle `P` has the spinors associated with `P` through the half-spin
representation composed with `χ`. This file sets up that representation as a model fibre and the
charge conjugation of spinors into it.

* `Orientation.SpinCConjHalfSpinor o hQ b ρ ε` is the `ε`-eigenspace of the chirality element on
  the Clifford module `W`, as for `Orientation.SpinCHalfSpinor`, with `Spinᶜ(4)` acting by
  `g • ψ = ρ(χ g) ψ` (`Orientation.SpinCConjHalfSpinor.linearEquiv_smul`). The action is smooth.
  The central circle acts on it with weight `-1`, `[1, z] • ψ = z⁻¹ ψ`
  (`Orientation.SpinCConjHalfSpinor.ofCircle_smul`), so the derivative `ζ_t` of the central circle
  at the identity acts by `-t i`
  (`Orientation.SpinCConjHalfSpinor.fundamentalLinearMap_realCentralLift`), the opposite of its
  action `t i` on `Orientation.SpinCHalfSpinor`.
* For a conjugate-linear map `j : W → W'` of Clifford modules commuting with Clifford
  multiplication, `j (c(v) w) = c(v) (j w)`, such as the quaternionic structure of the spinors,
  `j` maps the `ε`-eigenspace of `W` to the `conj ε`-eigenspace of `W'`. This restriction
  (`Orientation.SpinCHalfSpinor.chargeConjCLM`) is real-linear and conjugate-linear over `ℂ`
  (`Orientation.SpinCHalfSpinor.chargeConjCLM_smul_complex`), and it intertwines the half-spin
  representation with the charge-conjugate one,
  `j (g • ψ) = g • j ψ` (`Orientation.SpinCHalfSpinor.chargeConjCLM_smul`): at `g = [s, z]` both
  sides are `z⁻¹ ρ'(s) (j ψ)`, since `j (z w) = conj z (j w)` and `conj z = z⁻¹` on the circle
  (`CliffordAlgebra.map_coe_spinCGroupHalfSpinRep_apply`).

So `j` descends to a real-linear map of associated bundles, from the spinor bundle of a principal
`Spinᶜ(4)`-bundle to the bundle associated with it through the charge-conjugate representation.
That map, and its compatibility with induced connections and gauge transformations, are in
`TauCeti.Geometry.Manifold.VectorBundle.SpinC.ChargeConjugation`.

## Main definitions

* `Orientation.SpinCConjHalfSpinor`: the charge-conjugate half-spin representation.
* `Orientation.SpinCHalfSpinor.chargeConjCLM`: charge conjugation of half-spinors by `j`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §6.8.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Appendix D.
-/

public section

noncomputable section

namespace Orientation

open Module Module.End Manifold TauCeti TauCeti.CliffordAlgebra CliffordAlgebra
open scoped Manifold ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "I" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W) (ε : ℂ)

local notation "S" => eigenspace (ρ (chirality Q o)) ε

/-- The `ε`-eigenspace of the chirality element on the Clifford module `W`, on which `Spinᶜ(4)`
acts by the half-spin representation composed with charge conjugation `χ [s, z] = [s, z⁻¹]`
(`CliffordAlgebra.spinCGroup.chargeConj`): `g • ψ = ρ(χ g) ψ`. It is the model fibre of the
spinor bundle `W^ε` of the charge conjugate of a `Spinᶜ` structure, read on the principal bundle of
the structure itself. -/
def SpinCConjHalfSpinor (_o : Orientation ℝ V (Fin 4)) (_hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (_b : OrthonormalBasis (Fin 4) ℝ V) (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W) (ε : ℂ) :
    Type _ :=
  eigenspace (ρ (chirality Q _o)) ε

namespace SpinCConjHalfSpinor

instance : NormedAddCommGroup (SpinCConjHalfSpinor o hQ b ρ ε) :=
  inferInstanceAs (NormedAddCommGroup S)

instance : NormedSpace ℂ (SpinCConjHalfSpinor o hQ b ρ ε) :=
  inferInstanceAs (NormedSpace ℂ S)

instance : FiniteDimensional ℂ (SpinCConjHalfSpinor o hQ b ρ ε) :=
  inferInstanceAs (FiniteDimensional ℂ S)

/-- The charge-conjugate half-spinor model is the `ε`-eigenspace of the chirality element. -/
def linearEquiv : SpinCConjHalfSpinor o hQ b ρ ε ≃ₗ[ℂ] S :=
  LinearEquiv.refl ℂ _

omit [FiniteDimensional ℂ W] in
/-- The identification of the charge-conjugate half-spinor model with the chirality eigenspace of
`W` preserves norms. -/
@[simp]
theorem norm_linearEquiv (ψ : SpinCConjHalfSpinor o hQ b ρ ε) :
    ‖(linearEquiv o hQ b ρ ε ψ : W)‖ = ‖ψ‖ :=
  (rfl)

/-- `Spinᶜ(4)` acts on the charge-conjugate half-spinor model by the half-spin representation
composed with charge conjugation. -/
instance : DistribMulAction SpinC (SpinCConjHalfSpinor o hQ b ρ ε) :=
  letI : DistribMulAction SpinC S := DistribMulAction.compHom S
    ((realSpinCHalfSpinSmoothHom o hQ b ρ ε).toMonoidHom.comp
      (spinCGroup.chargeConj (realCliffordForm 4 0) hpos).toMonoidHom)
  inferInstanceAs (DistribMulAction SpinC S)

/-- Under the identification with the chirality eigenspace, `g` acts on the charge-conjugate
model by the half-spin representation of `χ g`, `χ [s, z] = [s, z⁻¹]`. -/
@[simp]
theorem linearEquiv_smul (g : SpinC) (ψ : SpinCConjHalfSpinor o hQ b ρ ε) :
    linearEquiv o hQ b ρ ε (g • ψ) =
      realSpinCHalfSpinSmoothHom o hQ b ρ ε (spinCGroup.chargeConj (realCliffordForm 4 0) hpos g)
        (linearEquiv o hQ b ρ ε ψ) :=
  (rfl)

/-- The action of `Spinᶜ(4)` on the charge-conjugate model, transported from the chirality
eigenspace. -/
theorem smul_def (g : SpinC) (ψ : SpinCConjHalfSpinor o hQ b ρ ε) :
    g • ψ = (linearEquiv o hQ b ρ ε).symm
      (realSpinCHalfSpinSmoothHom o hQ b ρ ε (spinCGroup.chargeConj (realCliffordForm 4 0) hpos g)
        (linearEquiv o hQ b ρ ε ψ)) := by
  rw [LinearEquiv.eq_symm_apply, linearEquiv_smul]

/-- **The central circle acts on charge-conjugate half-spinors with weight `-1`**,
`[1, z] • ψ = z⁻¹ ψ`, since `χ [1, z] = [1, z⁻¹]`. -/
@[simp]
theorem ofCircle_smul (z : Circle) (ψ : SpinCConjHalfSpinor o hQ b ρ ε) :
    spinCGroup.ofCircle _ hpos z • ψ = (z : ℂ)⁻¹ • ψ :=
  (linearEquiv o hQ b ρ ε).injective <| by
    rw [linearEquiv_smul, spinCGroup.chargeConj_ofCircle, realSpinCHalfSpinSmoothHom_ofCircle,
      Circle.coe_inv, map_smul]
    simp

instance : SMulCommClass SpinC ℂ (SpinCConjHalfSpinor o hQ b ρ ε) where
  smul_comm g c ψ := (linearEquiv o hQ b ρ ε).injective <| by
    simp only [linearEquiv_smul, map_smul]

instance : SMulCommClass SpinC ℝ (SpinCConjHalfSpinor o hQ b ρ ε) where
  smul_comm g c ψ := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]

/-- The charge-conjugate half-spin action is smooth, since charge conjugation of `Spinᶜ(4)` and the
half-spin representation are. -/
instance : ContMDiffSMul I 𝓘(ℝ, SpinCConjHalfSpinor o hQ b ρ ε) ∞ SpinC
    (SpinCConjHalfSpinor o hQ b ρ ε) where
  contMDiff_smul := by
    let e : SpinCConjHalfSpinor o hQ b ρ ε ≃L[ℝ] S :=
      ((linearEquiv o hQ b ρ ε).toContinuousLinearEquiv).restrictScalars ℝ
    have he : ContMDiff (ModelWithCorners.prod I 𝓘(ℝ, SpinCConjHalfSpinor o hQ b ρ ε))
        (ModelWithCorners.prod I 𝓘(ℝ, S)) ∞
        (fun p : SpinC × SpinCConjHalfSpinor o hQ b ρ ε ↦
          (spinCGroup.chargeConj (realCliffordForm 4 0) hpos p.1, e p.2)) :=
      ((spinCGroup.contMDiff_realChargeConj 4 hpos).comp contMDiff_fst).prodMk
        (e.contDiff.contMDiff.comp contMDiff_snd)
    simp only [smul_def]
    exact e.symm.contDiff.contMDiff.comp
      ((contMDiff_realSpinCHalfSpinSmoothHom_apply o hQ b ρ ε).comp he)

instance : ContinuousSMul SpinC (SpinCConjHalfSpinor o hQ b ρ ε) :=
  ContMDiffSMul.continuousSMul («I» := I) (I' := 𝓘(ℝ, SpinCConjHalfSpinor o hQ b ρ ε)) ∞

/-- **The central lift acts on charge-conjugate half-spinors by `-t i`**: the central circle acts
with weight `-1`. -/
@[simp]
theorem fundamentalLinearMap_realCentralLift (t : ℝ) (ψ : SpinCConjHalfSpinor o hQ b ρ ε) :
    TauCeti.fundamentalLinearMap I SpinC (SpinCConjHalfSpinor o hQ b ρ ε)
      (spinCGroup.realCentralLift 4 hpos t) ψ = (-((t : ℂ) * Complex.I)) • ψ := by
  rw [spinCGroup.fundamentalLinearMap_realCentralLift 4 hpos (-1)
      (fun z ψ ↦ by rw [ofCircle_smul, zpow_neg_one]) t ψ, Int.cast_neg, Int.cast_one, neg_one_mul,
    neg_mul]

end SpinCConjHalfSpinor

/-! ### Charge conjugation of half-spinors -/

namespace SpinCHalfSpinor

variable {o hQ b ρ ε}
variable {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'} {ε' : ℂ} (j : W →ₛₗ[starRingEnd ℂ] W')
  (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) (hε : starRingEnd ℂ ε = ε')

/-- **Charge conjugation of half-spinors**: a conjugate-linear map `j : W → W'` of Clifford modules
commuting with Clifford multiplication restricts to a real-linear map from the half-spinor model
`W^ε` to the charge-conjugate half-spinor model `W'^ε'`, `ε' = conj ε`. It is `j` on the
underlying vectors (`Orientation.SpinCHalfSpinor.coe_linearEquiv_chargeConjCLM`). -/
def chargeConjCLM : SpinCHalfSpinor o hQ b ρ ε →L[ℝ] SpinCConjHalfSpinor o hQ b ρ' ε' :=
  LinearMap.toContinuousLinearMap
    { toFun ψ := (SpinCConjHalfSpinor.linearEquiv o hQ b ρ' ε').symm
        ⟨j (linearEquiv o hQ b ρ ε ψ), hε ▸
          map_mem_eigenspace_chirality (fun r ↦ Complex.conj_ofReal r) hj
            (linearEquiv o hQ b ρ ε ψ).property⟩
      map_add' ψ φ := by
        rw [← map_add]
        congr 1
        exact Subtype.ext (by simp)
      map_smul' c ψ := by
        -- A real scalar is a complex one, which `j` fixes since it is real.
        rw [RingHom.id_apply, ← Complex.coe_smul c ψ, ← Complex.coe_smul c, ← LinearEquiv.map_smul]
        congr 1
        refine Subtype.ext ?_
        rw [Submodule.coe_smul, Subtype.coe_mk, Subtype.coe_mk, LinearEquiv.map_smul,
          Submodule.coe_smul, map_smulₛₗ, Complex.conj_ofReal] }

omit [FiniteDimensional ℂ W'] in
/-- Charge conjugation of half-spinors is `j` on the underlying vectors of the Clifford
modules. -/
@[simp]
theorem coe_linearEquiv_chargeConjCLM (ψ : SpinCHalfSpinor o hQ b ρ ε) :
    (SpinCConjHalfSpinor.linearEquiv o hQ b ρ' ε' (chargeConjCLM j hj hε ψ) : W') =
      j (linearEquiv o hQ b ρ ε ψ) :=
  (rfl)

omit [FiniteDimensional ℂ W'] in
/-- **Charge conjugation of half-spinors is conjugate-linear**: `j (c ψ) = conj c (j ψ)`. -/
theorem chargeConjCLM_smul_complex (c : ℂ) (ψ : SpinCHalfSpinor o hQ b ρ ε) :
    chargeConjCLM j hj hε (c • ψ) = starRingEnd ℂ c • chargeConjCLM j hj hε ψ :=
  (SpinCConjHalfSpinor.linearEquiv o hQ b ρ' ε').injective <| Subtype.ext <| by
    simp [map_smulₛₗ]

/-- **Charge conjugation of half-spinors intertwines the half-spin representation with its charge
conjugate**: `j (g • ψ) = g • j ψ`, where `g` acts on the target through charge conjugation of
`Spinᶜ(4)`, `g • j ψ = ρ'(χ g) (j ψ)`. At `g = [s, z]` both sides are `z⁻¹ ρ'(s) (j ψ)`. -/
theorem chargeConjCLM_smul (g : SpinC) (ψ : SpinCHalfSpinor o hQ b ρ ε) :
    chargeConjCLM j hj hε (g • ψ) = g • chargeConjCLM j hj hε ψ := by
  apply (SpinCConjHalfSpinor.linearEquiv o hQ b ρ' ε').injective
  apply Subtype.ext
  rw [SpinCConjHalfSpinor.linearEquiv_smul, coe_linearEquiv_chargeConjCLM, linearEquiv_smul,
    realSpinCHalfSpinSmoothHom_apply o hQ b ρ ε (b.ne_zero_of_neg_norm_sq hQ),
    realSpinCHalfSpinSmoothHom_apply o hQ b ρ' ε' (b.ne_zero_of_neg_norm_sq hQ),
    OrthonormalBasis.realSpinCGroupHom_chargeConj]
  exact map_coe_spinCGroupHalfSpinRep_apply o ρ ε (b.ne_zero_of_neg_norm_sq hQ) hj _
    (ψ' := SpinCConjHalfSpinor.linearEquiv o hQ b ρ' ε' (chargeConjCLM j hj hε ψ)) rfl

end SpinCHalfSpinor

end Orientation
