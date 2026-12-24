/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.LaurentExpansion.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality

/-!
# Pullback of the invariant differential along the formal series of an isogeny

Let `φ : W₁ → W₂` be an isogeny of Weierstrass curves over a field `K`. Expanding `φ^*η` at
infinity in the local parameter `z₁ = -x₁ / y₁` obeys the Laurent chain rule
(`TauCeti.Isogeny.differentialLaurentExpansion_pullbackDifferential`), specializing
`TauCeti.differentialLaurentExpansion_mapSemilinear`. When the invariant-differential denominators
`2y + a₁x + a₃` of `W₁` and `W₂` are nonzero, applying
`W₁.functionFieldLaurentExpansion.differentialLaurentExpansion` to an equation `φ^* ω₂ = c • ω₁`
and comparing with the formal-group invariant differential identifies `c` with the linear
coefficient of `φ.formalSeries` (Silverman III.5, IV.4).

When `W₂` (hence `W₁`) is an elliptic curve,
`TauCeti.Isogeny.existsUnique_pullbackDifferential_invariantDifferential_eq_smul` supplies such a
constant `c ∈ K`, giving `φ^* ω₂ = (PowerSeries.coeff 1 φ.formalSeries) • ω₁`, and on
formal-group invariant differentials
`(P₂ ∘ φ.formalSeries) · (φ.formalSeries)' = (PowerSeries.coeff 1 φ.formalSeries) • P₁`.

In particular `φ^* ω₂ ≠ 0` exactly when `PowerSeries.coeff 1 φ.formalSeries ≠ 0`, which by
`TauCeti.Isogeny.coeff_one_formalSeries_ne_zero_iff_isSeparable` happens exactly when `φ` is
separable.

For endomorphisms, the differential scalar defines a ring homomorphism to the ground field.
It is injective in characteristic zero by faithfulness of the induced formal-group homomorphism
and the formal logarithm.

## Main results

* `TauCeti.Isogeny.differentialLaurentExpansion_pullbackDifferential`: Laurent chain rule for
  pulled-back Kähler differentials.
* `TauCeti.Isogeny.coeff_one_formalSeries_eq_of_pullbackDifferential_eq_smul` (and its
  formal-group companion): comparing the pullback scalar `c` with
  `PowerSeries.coeff 1 φ.formalSeries` when both invariant-differential denominators are nonzero.
* `TauCeti.Isogeny.pullbackDifferential_invariantDifferential_eq_smul` and
  `TauCeti.Isogeny.Hom.pullbackDifferential_invariantDifferential_eq_smul`: for elliptic curves,
  `φ^* ω₂ = c • ω₁` with `c = PowerSeries.coeff 1 φ.formalSeries`.
* `TauCeti.Isogeny.Hom.differentialScalar_eq_coeff_one_formalSeries`: the differential scalar of a
  morphism of elliptic curves is the linear coefficient of its formal series.
* `TauCeti.Isogeny.Hom.differentialScalar_map`: base change commutes with the differential scalar.
* `TauCeti.Isogeny.subst_formalSeries_invariantDifferential_mul_derivative` and
  `TauCeti.Isogeny.Hom.subst_formalSeries_invariantDifferential_mul_derivative`: pullback of the
  formal-group invariant differential along an isogeny or morphism of elliptic curves.
* `WeierstrassCurve.endDifferentialRingHom`: the differential scalar as a ring homomorphism.
* `WeierstrassCurve.endDifferentialRingHom_injective`: injectivity in characteristic zero.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.5–6 and IV.4–5.
-/

public section

open WeierstrassCurve HahnSeries KaehlerDifferential
open scoped LaurentSeries PowerSeries

namespace TauCeti.Isogeny

variable {K : Type*} [Field K]

/-! ### Pullback of the invariant differential and the linear coefficient -/

section Differential

variable {W₁ W₂ : WeierstrassCurve K}

/-- **Laurent chain rule for pulled-back Kähler differentials**: expanding `φ^*η` at infinity
substitutes `φ.formalSeries` into the expansion of `η` and multiplies by `(φ.formalSeries)'`. -/
theorem differentialLaurentExpansion_pullbackDifferential
    (φ : Isogeny W₁.toAffine W₂.toAffine)
    (η : KaehlerDifferential K W₂.toAffine.FunctionField) :
    W₁.functionFieldLaurentExpansion.differentialLaurentExpansion (φ.pullbackDifferential η) =
      LaurentSeries.substAlgHom φ.constantCoeff_formalSeries φ.formalSeries_ne_zero
        (W₂.functionFieldLaurentExpansion.differentialLaurentExpansion η) *
        _root_.LaurentSeries.derivative K (φ.formalSeries : K⸨X⸩) := by
  rw [φ.pullbackDifferential_apply]
  exact TauCeti.differentialLaurentExpansion_mapSemilinear
    φ.constantCoeff_formalSeries φ.formalSeries_ne_zero
    φ.functionFieldLaurentExpansion_fieldPullback η

/-- If `φ^* ω₂ = c • ω₁` and both invariant-differential denominators are nonzero, then pulling
back the formal-group invariant differential along `φ.formalSeries` multiplies the invariant
differential of `formalGroup W₁` by `c`. -/
theorem subst_formalSeries_invariantDifferential_mul_derivative_of_pullbackDifferential_eq_smul
    (φ : Isogeny W₁.toAffine W₂.toAffine) {c : K}
    (hd₁ : Affine.invariantDifferentialDenom W₁.toAffine ≠ 0)
    (hd₂ : Affine.invariantDifferentialDenom W₂.toAffine ≠ 0)
    (hc : φ.pullbackDifferential (Affine.invariantDifferential W₂.toAffine) =
      c • Affine.invariantDifferential W₁.toAffine) :
    PowerSeries.subst φ.formalSeries (formalGroup W₂).invariantDifferential *
      PowerSeries.derivative φ.formalSeries =
      c • (formalGroup W₁).invariantDifferential := by
  apply ofPowerSeries_injective (R := K) (Γ := ℤ)
  have h := congrArg W₁.functionFieldLaurentExpansion.differentialLaurentExpansion hc
  rw [φ.differentialLaurentExpansion_pullbackDifferential,
    W₂.differentialLaurentExpansion_invariantDifferential hd₂, map_smul,
    W₁.differentialLaurentExpansion_invariantDifferential hd₁,
    LaurentSeries.substAlgHom_coe] at h
  simpa only [PowerSeries.coe_mul, PowerSeries.coe_derivative, PowerSeries.coe_smul] using h

/-- **The pullback scalar of the invariant differential is the linear coefficient of
`φ.formalSeries`** (Silverman III.5, IV.4): if `φ^* ω₂ = c • ω₁` and both invariant-differential
denominators are nonzero, then `PowerSeries.coeff 1 φ.formalSeries = c`. -/
theorem coeff_one_formalSeries_eq_of_pullbackDifferential_eq_smul
    (φ : Isogeny W₁.toAffine W₂.toAffine) {c : K}
    (hd₁ : Affine.invariantDifferentialDenom W₁.toAffine ≠ 0)
    (hd₂ : Affine.invariantDifferentialDenom W₂.toAffine ≠ 0)
    (hc : φ.pullbackDifferential (Affine.invariantDifferential W₂.toAffine) =
      c • Affine.invariantDifferential W₁.toAffine) :
    PowerSeries.coeff 1 φ.formalSeries = c := by
  have h := congrArg PowerSeries.constantCoeff
    (φ.subst_formalSeries_invariantDifferential_mul_derivative_of_pullbackDifferential_eq_smul
      hd₁ hd₂ hc)
  -- `PowerSeries.constantCoeff` is `MvPowerSeries.constantCoeff` on the `Unit` index type, so
  -- `constantCoeff_subst_of_constantCoeff_zero` evaluates the constant term of the composite.
  have hsub : PowerSeries.constantCoeff
      (PowerSeries.subst φ.formalSeries (formalGroup W₂).invariantDifferential) = 1 :=
    (PowerSeries.constantCoeff_subst_of_constantCoeff_zero φ.constantCoeff_formalSeries
      (formalGroup W₂).invariantDifferential).trans
      (by simp [(formalGroup W₂).constantCoeff_invariantDifferential])
  have hder : PowerSeries.constantCoeff (PowerSeries.derivative φ.formalSeries) =
      PowerSeries.coeff 1 φ.formalSeries := by
    simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
  simpa [map_mul, hsub, hder, (formalGroup W₁).constantCoeff_invariantDifferential] using h

/-- **An isogeny of elliptic curves pulls back the invariant differential by the linear
coefficient of its formal series** (Silverman III.5, IV.4): when `W₂` is an elliptic curve,
`φ^* ω₂ = (PowerSeries.coeff 1 φ.formalSeries) • ω₁`. -/
theorem pullbackDifferential_invariantDifferential_eq_smul [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    φ.pullbackDifferential (Affine.invariantDifferential W₂.toAffine) =
      PowerSeries.coeff 1 φ.formalSeries • Affine.invariantDifferential W₁.toAffine := by
  have := φ.isElliptic
  obtain ⟨c, hc, -⟩ := existsUnique_pullbackDifferential_invariantDifferential_eq_smul φ
  rwa [φ.coeff_one_formalSeries_eq_of_pullbackDifferential_eq_smul
    (Affine.invariantDifferentialDenom_ne_zero W₁.toAffine)
    (Affine.invariantDifferentialDenom_ne_zero W₂.toAffine) hc]

/-- **Pullback of the formal-group invariant differential along an isogeny**
(Silverman IV.4.2(b)): when `W₂` is an elliptic curve,
`(P₂ ∘ φ.formalSeries) · (φ.formalSeries)' = (PowerSeries.coeff 1 φ.formalSeries) • P₁`. -/
theorem subst_formalSeries_invariantDifferential_mul_derivative [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    PowerSeries.subst φ.formalSeries (formalGroup W₂).invariantDifferential *
      PowerSeries.derivative φ.formalSeries =
      PowerSeries.coeff 1 φ.formalSeries • (formalGroup W₁).invariantDifferential := by
  simpa using φ.formalGroupHom.subst_invariantDifferential_mul_derivative

/-- **Pullback of the formal-group invariant differential along a morphism**
(Silverman IV.4.2(b)): when `W₂` is an elliptic curve,
`(P₂ ∘ f.formalSeries) · (f.formalSeries)' = (PowerSeries.coeff 1 f.formalSeries) • P₁`. -/
theorem Hom.subst_formalSeries_invariantDifferential_mul_derivative [W₂.IsElliptic]
    (f : Hom W₁.toAffine W₂.toAffine) :
    PowerSeries.subst f.formalSeries (formalGroup W₂).invariantDifferential *
      PowerSeries.derivative f.formalSeries =
      PowerSeries.coeff 1 f.formalSeries • (formalGroup W₁).invariantDifferential := by
  simpa using f.formalGroupHom.subst_invariantDifferential_mul_derivative

/-- **A morphism of elliptic curves pulls back the invariant differential by the linear
coefficient of its formal series**: when `W₂` is an elliptic curve,
`f^* ω₂ = (PowerSeries.coeff 1 f.formalSeries) • ω₁`. -/
theorem Hom.pullbackDifferential_invariantDifferential_eq_smul [W₂.IsElliptic]
    (f : Hom W₁.toAffine W₂.toAffine) :
    f.pullbackDifferential (Affine.invariantDifferential W₂.toAffine) =
      PowerSeries.coeff 1 f.formalSeries • Affine.invariantDifferential W₁.toAffine := by
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp
  · rw [Hom.pullbackDifferential_ofIsogeny, Hom.formalSeries_ofIsogeny,
      Isogeny.pullbackDifferential_invariantDifferential_eq_smul]

/-- **The differential scalar of a morphism of elliptic curves is the linear coefficient of its
formal series**: when `W₁` and `W₂` are elliptic,
`f.differentialScalar = PowerSeries.coeff 1 f.formalSeries`. -/
theorem Hom.differentialScalar_eq_coeff_one_formalSeries [W₁.IsElliptic] [W₂.IsElliptic]
    (f : Hom W₁.toAffine W₂.toAffine) :
    f.differentialScalar = PowerSeries.coeff 1 f.formalSeries :=
  (Hom.differentialScalar_eq_of_pullbackDifferential_eq_smul
    (Hom.pullbackDifferential_invariantDifferential_eq_smul f)).symm

/-- Base change along a field homomorphism commutes with the differential scalar. -/
@[simp]
theorem Hom.differentialScalar_map [W₁.IsElliptic] [W₂.IsElliptic] {L : Type*} [Field L]
    (f : Hom W₁.toAffine W₂.toAffine) (g : K →+* L) :
    (f.map g).differentialScalar = g f.differentialScalar := by
  calc
    (f.map g).differentialScalar
        = PowerSeries.coeff 1 (f.map g).formalSeries :=
          Hom.differentialScalar_eq_coeff_one_formalSeries (f.map g)
    _ = PowerSeries.coeff 1 (PowerSeries.map g f.formalSeries) := by
          rw [Hom.formalSeries_map]
    _ = g (PowerSeries.coeff 1 f.formalSeries) :=
          PowerSeries.coeff_map g 1 f.formalSeries
    _ = g f.differentialScalar := by
          rw [Hom.differentialScalar_eq_coeff_one_formalSeries]

end Differential

end TauCeti.Isogeny

namespace WeierstrassCurve

open TauCeti.Isogeny WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]

/-- The action of an elliptic-curve endomorphism on the invariant differential line, as a
ring homomorphism to the ground field. The scalar is the linear coefficient of its formal
series. -/
noncomputable def endDifferentialRingHom : Hom W.toAffine W.toAffine →+* F where
  toFun f := PowerSeries.coeff 1 f.formalSeries
  map_zero' := by simp
  map_one' := by simp [Hom.one_def]
  map_add' f g := by
    apply smul_left_injective F (invariantDifferential_ne_zero W.toAffine)
    dsimp only
    rw [← Hom.pullbackDifferential_invariantDifferential_eq_smul, add_smul,
      ← Hom.pullbackDifferential_invariantDifferential_eq_smul,
      ← Hom.pullbackDifferential_invariantDifferential_eq_smul,
      Hom.pullbackDifferential_add_invariantDifferential]
  map_mul' f g := by
    rw [Hom.mul_def, ← Hom.formalGroupHom_toPowerSeries, Hom.formalGroupHom_comp,
      TauCeti.FormalGroupHom.coeff_one_comp, Hom.formalGroupHom_toPowerSeries,
      Hom.formalGroupHom_toPowerSeries]

/-- The differential scalar is the linear coefficient of the induced formal series. -/
theorem endDifferentialRingHom_apply (f : Hom W.toAffine W.toAffine) :
    endDifferentialRingHom W f = PowerSeries.coeff 1 f.formalSeries := (rfl)

/-- The identity endomorphism has differential scalar one. -/
@[simp]
theorem endDifferentialRingHom_id : endDifferentialRingHom W (Hom.id W.toAffine) = 1 := by
  rw [← Hom.one_def, map_one]

/-- The differential scalar of a composite of endomorphisms is the product of their scalars. -/
@[simp]
theorem endDifferentialRingHom_comp (f g : Hom W.toAffine W.toAffine) :
    endDifferentialRingHom W (f.comp g) =
      endDifferentialRingHom W f * endDifferentialRingHom W g := by
  rw [← Hom.mul_def, map_mul]

/-- Pullback of the invariant differential along an endomorphism is multiplication by its
scalar under `endDifferentialRingHom`. -/
theorem pullbackDifferential_invariantDifferential_eq_endDifferentialRingHom_smul
    (f : Hom W.toAffine W.toAffine) :
    f.pullbackDifferential (invariantDifferential W.toAffine) =
      endDifferentialRingHom W f • invariantDifferential W.toAffine := by
  rw [endDifferentialRingHom_apply]
  exact Hom.pullbackDifferential_invariantDifferential_eq_smul f

/-- In characteristic zero an endomorphism is determined by its differential scalar. -/
theorem endDifferentialRingHom_injective [CharZero F] :
    Function.Injective (endDifferentialRingHom W) := fun f g h ↦
  Hom.formalGroupHom_injective (TauCeti.FormalGroupHom.coeff_one_injective (by
    simpa only [Hom.formalGroupHom_toPowerSeries, endDifferentialRingHom_apply] using h))

end WeierstrassCurve
