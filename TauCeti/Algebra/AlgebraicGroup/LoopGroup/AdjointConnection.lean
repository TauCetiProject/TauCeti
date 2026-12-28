/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.RegularConnection
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Infinitesimal
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Basic
import TauCeti.RingTheory.PowerSeries.Primitive
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The adjoint connection on the formal disc

Let `G` be the affine group over a commutative ring `k` with commutative coordinate Hopf algebra
`H`, let `R` be a commutative `k`-algebra, and let `d + A dt` be a connection on the trivial
`G`-torsor over the formal disc `Spec R⟦t⟧`. It induces the adjoint connection
`∇_ad x = x′ + [A, x]` (`Derivation.adConnection`) on the tangent vectors `Lie(G)(R⟦t⟧)`. This file
proves the infinitesimal versions of the results of
`TauCeti.Algebra.AlgebraicGroup.LoopGroup.RegularConnection` on gauge transformations between
connections on the disc.

Over a `ℚ`-algebra `R`, the equation `∇_ad x = y` has exactly one solution with any given value
`x(0) ∈ Lie(G)(R)`. So `∇_ad` is surjective, and its kernel, the module of infinitesimal
automorphisms of the connection, is `Lie(G)(R)`. When `R` has no additive torsion, a tangent vector
`x` over the punctured disc with `∇_ad x` regular is itself regular.

No finiteness or smoothness is asked of `G`. As for gauge transformations, the proofs trivialise
the connection by a positive loop `u`. The adjoint action of `u` turns `∇_ad` into the derivative
of tangent vectors, for which the statements are about the coefficients of single power series.

## Main definitions

* `TauCeti.HopfAlgebra.kerAdConnectionEquiv A`: the horizontal sections of `∇_ad` on the disc are
  the elements of `Lie(G)(R)`, by evaluation at `t = 0`.

## Main results

* `TauCeti.HopfAlgebra.existsUnique_adConnection_eq_and_mapValue_constantCoeff_eq`: the equation
  `∇_ad x = y` with given initial value.
* `TauCeti.HopfAlgebra.adConnection_derivative_surjective`: `∇_ad` is surjective on the disc.
* `TauCeti.HopfAlgebra.adConnection_mem_range_mapValue_ofPowerSeriesAlg_iff`: over the punctured
  disc, `∇_ad x` is regular exactly when `x` is.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.4, where these facts are
  used for opers on the disc.
-/

public section

open PowerSeries WithConv
open scoped LaurentSeries TensorProduct

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {R : Type w} [CommRing R] [Algebra k R]

section Disc

/-- The adjoint action of a loop `u` intertwines the adjoint connections of `A` and of its gauge
transform, here for `u` carrying `A` to the trivial connection. -/
private theorem tangentDeriv_adRepresentation_of_pointGauge_eq_zero {B : Type*} [CommRing B]
    [Algebra k B] (D : Derivation k B B) {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    {u : WithConv (H →ₐ[k] B)} (hu : D.pointGauge u A = 0)
    (x : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    D.tangentDeriv (Derivation.adRepresentation B
        ((Bialgebra.CounitAlgebra.pointsMulEquiv k H B).symm u) x) =
      Derivation.adRepresentation B ((Bialgebra.CounitAlgebra.pointsMulEquiv k H B).symm u)
        (D.adConnection A x) := by
  rw [Derivation.adRepresentation_apply, Derivation.adRepresentation_apply,
    ← D.adConnection_pointGauge_adDerivation, hu, D.adConnection_zero]

/-- The case `A = 0` of `existsUnique_adConnection_eq_and_mapValue_constantCoeff_eq`. -/
private theorem existsUnique_tangentDeriv_eq [Algebra ℚ R]
    (y : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧))
    (x₀ : Derivation k H (Bialgebra.CounitAlgebra k H R)) :
    ∃! x : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧),
      (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).tangentDeriv x = y ∧
        Derivation.mapValue (constantCoeffAlgHom k) x = x₀ := by
  have key (x : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) :
      ((d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).tangentDeriv x = y ∧
        Derivation.mapValue (constantCoeffAlgHom k) x = x₀) ↔
      x = Derivation.mapValue (IsScalarTower.toAlgHom k R R⟦X⟧) x₀ +
        Derivation.mapValueLinear ((primitive (R := R)).restrictScalars k) y := by
    simp only [Derivation.ext_iff,
      ← (Bialgebra.CounitAlgebra.algEquivSelf k H R⟦X⟧).injective.eq_iff,
      ← (Bialgebra.CounitAlgebra.algEquivSelf k H R).injective.eq_iff, ← forall_and]
    refine forall_congr' fun h ↦ ?_
    rw [_root_.add_apply, map_add, Derivation.algEquivSelf_tangentDeriv_apply,
      Derivation.algEquivSelf_mapValueLinear_apply, Derivation.mapValue_apply,
      Derivation.mapValue_apply, Bialgebra.CounitAlgebra.algEquivSelf_map,
      Bialgebra.CounitAlgebra.algEquivSelf_map, constantCoeffAlgHom_apply]
    exact (eq_C_add_primitive_iff (R := R)).symm
  exact ⟨_, (key _).mpr rfl, fun x hx ↦ (key x).mp hx⟩

/-- **The adjoint connection on the disc is solvable, uniquely with given initial value.** Over a
`ℚ`-algebra `R`, for every connection `d + A dt` on the disc, every `y ∈ Lie(G)(R⟦t⟧)` and every
`x₀ ∈ Lie(G)(R)`, the equation `x′ + [A, x] = y` has exactly one solution `x` with `x(0) = x₀`. -/
theorem existsUnique_adConnection_eq_and_mapValue_constantCoeff_eq [Algebra ℚ R]
    (A y : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧))
    (x₀ : Derivation k H (Bialgebra.CounitAlgebra k H R)) :
    ∃! x : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧),
      (d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).adConnection A x = y ∧
        Derivation.mapValue (constantCoeffAlgHom k) x = x₀ := by
  set D : Derivation k R⟦X⟧ R⟦X⟧ := d⁄dX.restrictScalars k
  obtain ⟨u, hu, hu₀⟩ := exists_pointGauge_eq_zero_and_positiveLoopEvalZero_eq A 1
  have hu₁ : AlgHom.mapValue (constantCoeffAlgHom k) u = 1 := by
    refine .trans (ofConv_injective (AlgHom.ext fun h ↦ ?_)) hu₀
    rw [ofConv_positiveLoopEvalZero_apply, AlgHom.mapValue_apply, ofConv_toConv,
      AlgHom.comp_apply, constantCoeffAlgHom_apply]
  -- `Ad u` turns the equation into `z′ = Ad u y`, and does not change the value at `t = 0`.
  let v := (Bialgebra.CounitAlgebra.pointsMulEquiv k H R⟦X⟧).symm u
  let E : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧) ≃
      Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧) :=
    (Derivation.adDerivationLieEquiv R⟦X⟧ v).toLinearEquiv.toEquiv
  have hE (x) : E x = Derivation.adRepresentation R⟦X⟧ v x :=
    (Derivation.adDerivationLieEquiv_apply v x).trans (Derivation.adRepresentation_apply ..).symm
  have h₀ (x) : Derivation.mapValue (constantCoeffAlgHom k) (E x) =
      Derivation.mapValue (constantCoeffAlgHom k) x := by
    rw [hE, Derivation.adRepresentation_apply, Derivation.mapValue_adDerivation,
      Bialgebra.CounitAlgebra.mapValue_pointsMulEquiv_symm_apply, hu₁, map_one,
      ← Derivation.adRepresentation_apply, map_one, one_apply_eq_self]
  refine (E.existsUnique_congr fun x ↦ ?_).mpr (existsUnique_tangentDeriv_eq (E y) x₀)
  rw [h₀, hE, tangentDeriv_adRepresentation_of_pointGauge_eq_zero D hu, ← hE, E.injective.eq_iff]

/-- **The adjoint connection on the disc is surjective**, for a `ℚ`-algebra `R`. -/
theorem adConnection_derivative_surjective [Algebra ℚ R]
    (A : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) :
    Function.Surjective
      ((d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).adConnection A) := fun y ↦
  have ⟨x, hx, _⟩ := existsUnique_adConnection_eq_and_mapValue_constantCoeff_eq A y 0
  ⟨x, hx.1⟩

/-- **The horizontal sections of the adjoint connection on the disc are the elements of
`Lie(G)(R)`**, by evaluation at `t = 0`, for a `ℚ`-algebra `R`. -/
noncomputable def kerAdConnectionEquiv [Algebra ℚ R]
    (A : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) :
    LinearMap.ker ((d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).adConnection A) ≃ₗ[k]
      Derivation k H (Bialgebra.CounitAlgebra k H R) :=
  .ofBijective ((Derivation.mapValue (constantCoeffAlgHom k)).domRestrict _) <| by
    refine ⟨fun x x' h ↦ Subtype.ext ?_, fun x₀ ↦ ?_⟩
    · exact (existsUnique_adConnection_eq_and_mapValue_constantCoeff_eq A 0 _).unique
        ⟨x.property, h⟩ ⟨x'.property, rfl⟩
    · obtain ⟨x, ⟨hx, hx₀⟩, -⟩ :=
        existsUnique_adConnection_eq_and_mapValue_constantCoeff_eq A 0 x₀
      exact ⟨⟨x, hx⟩, hx₀⟩

/-- The element of `Lie(G)(R)` attached to a horizontal section `x` is its value at `t = 0`. -/
@[simp]
theorem kerAdConnectionEquiv_apply [Algebra ℚ R]
    (A : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧))
    (x : LinearMap.ker ((d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).adConnection A)) :
    kerAdConnectionEquiv A x = Derivation.mapValue (constantCoeffAlgHom k) x.val :=
  (rfl)

end Disc

section Punctured

/-- The case `A = 0` of `adConnection_mem_range_mapValue_ofPowerSeriesAlg_iff`: a Laurent series
whose derivative is a power series is a power series. -/
private theorem mem_range_mapValue_of_tangentDeriv_mem [HasUniqueDiv R]
    {x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)}
    (hx : (relativeLaurentSeriesDerivation k R).tangentDeriv x ∈
      LinearMap.range (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k))) :
    x ∈ LinearMap.range (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)) := by
  rw [mem_range_mapValue_ofPowerSeriesAlg_iff] at hx ⊢
  intro h n hn
  have := hx h (n - 1) (by omega)
  rw [Derivation.algEquivSelf_tangentDeriv_apply, relativeLaurentSeriesDerivation_apply,
    LaurentSeries.coeff_derivative_sub_one] at this
  exact (smul_eq_zero.mp this).resolve_left hn.ne

/-- The case of a `ℚ`-algebra in `adConnection_mem_range_mapValue_ofPowerSeriesAlg_iff`. -/
private theorem mem_range_mapValue_of_adConnection_mem_of_rat [Algebra ℚ R]
    {A : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)}
    {x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)}
    (hx : (relativeLaurentSeriesDerivation k R).adConnection
        (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A) x ∈
      LinearMap.range (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k))) :
    x ∈ LinearMap.range (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)) := by
  have := HasUniqueDiv.of_module_rat R
  set D := relativeLaurentSeriesDerivation k R
  set ι : R⟦X⟧ →ₐ[k] R⸨X⸩ := HahnSeries.ofPowerSeriesAlg ℤ k
  obtain ⟨u, hu, -⟩ := exists_pointGauge_eq_zero_and_positiveLoopEvalZero_eq A 1
  have huι : D.pointGauge (AlgHom.mapValue ι u) (Derivation.mapValue ι A) = 0 := by
    rw [← Derivation.mapValue_pointGauge (d⁄dX.restrictScalars k) ι D
      (relativeLaurentSeriesDerivation_ofPowerSeriesAlg k R), hu, map_zero]
  -- The adjoint action of a positive loop preserves the regular tangent vectors.
  have hAd (p : WithConv (H →ₐ[k] R⟦X⟧)) {z : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)}
      (hz : z ∈ LinearMap.range (Derivation.mapValue ι)) :
      Derivation.adRepresentation R⸨X⸩
        ((Bialgebra.CounitAlgebra.pointsMulEquiv k H R⸨X⸩).symm (AlgHom.mapValue ι p)) z ∈
          LinearMap.range (Derivation.mapValue ι) := by
    obtain ⟨z, rfl⟩ := hz
    exact ⟨Derivation.adRepresentation R⟦X⟧
      ((Bialgebra.CounitAlgebra.pointsMulEquiv k H R⟦X⟧).symm p) z, by
        rw [Derivation.adRepresentation_apply, Derivation.mapValue_adDerivation,
          Bialgebra.CounitAlgebra.mapValue_pointsMulEquiv_symm_apply,
          Derivation.adRepresentation_apply]⟩
  -- `Ad u x` has a regular derivative, so it is regular.
  have hz := hAd u hx
  rw [← tangentDeriv_adRepresentation_of_pointGauge_eq_zero D huι] at hz
  simpa only [map_inv, Representation.inv_self_apply] using
    hAd u⁻¹ (mem_range_mapValue_of_tangentDeriv_mem hz)

/-- **Tangent vectors with regular adjoint derivative are regular.** Let `R` have no additive
torsion, let `d + A dt` be a connection on the disc, and let `x ∈ Lie(G)(R⸨t⸩)`. Then
`x′ + [A, x]` lies in `Lie(G)(R⟦t⟧)` exactly when `x` does. This is the infinitesimal version of
`TauCeti.HopfAlgebra.existsUnique_mapValue_eq_and_pointGauge_eq`. -/
theorem adConnection_mem_range_mapValue_ofPowerSeriesAlg_iff [HasUniqueDiv R]
    {A : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)}
    {x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)} :
    (relativeLaurentSeriesDerivation k R).adConnection
        (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A) x ∈
        LinearMap.range (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)) ↔
      x ∈ LinearMap.range (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · -- Embed `R` in the `ℚ`-algebra `R ⊗[ℤ] ℚ`; regularity descends.
    let : Algebra ℚ (R ⊗[ℤ] ℚ) := Algebra.TensorProduct.rightAlgebra
    let φ : R →ₐ[k] R ⊗[ℤ] ℚ := Algebra.TensorProduct.includeLeft
    have hφ : Function.Injective φ :=
      Algebra.TensorProduct.includeLeft_injective (algebraMap ℤ ℚ).injective_int
    have hφι (B : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)) :
        Derivation.mapValue (HahnSeries.mapAlgHom φ)
            (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) B) =
          Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)
            (Derivation.mapValue (PowerSeries.mapAlgHom φ) B) := by
      rw [Derivation.mapValue_mapValue, HahnSeries.mapAlgHom_comp_ofPowerSeriesAlg,
        Derivation.mapValue_mapValue]
    rw [← mapValue_mapAlgHom_mem_range_mapValue_ofPowerSeriesAlg_iff hφ] at hx ⊢
    rw [Derivation.mapValue_adConnection _ _ _ (relativeLaurentSeriesDerivation_mapAlgHom φ),
      hφι] at hx
    exact mem_range_mapValue_of_adConnection_mem_of_rat hx
  · rintro ⟨y, rfl⟩
    exact ⟨_, Derivation.mapValue_adConnection (d⁄dX.restrictScalars k) _ _
      (relativeLaurentSeriesDerivation_ofPowerSeriesAlg k R) A y⟩

end Punctured

end TauCeti.HopfAlgebra
