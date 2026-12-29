/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.RegularConnection
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Infinitesimal
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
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

* `Derivation.kerAdConnectionEquiv A`: over a `ℚ`-algebra `R`, the horizontal sections of `∇_ad` on
  the disc are the elements of `Lie(G)(R)`, by evaluation at `t = 0`.

## Main results

* `Derivation.existsUnique_adConnection_eq_and_mapValue_constantCoeff_eq`: over a `ℚ`-algebra, the
  equation `∇_ad x = y` has exactly one solution with given initial value.
* `Derivation.adConnection_derivative_surjective`: over a `ℚ`-algebra, `∇_ad` is surjective on the
  disc.
* `TauCeti.HopfAlgebra.adConnection_mem_range_mapValue_ofPowerSeriesAlg_iff`: over the punctured
  disc, when `R` has no additive torsion, `∇_ad x` is regular exactly when `x` is.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.4, where these facts are
  used for opers on the disc.
-/

public section

open TauCeti TauCeti.HopfAlgebra PowerSeries WithConv
open scoped LaurentSeries TensorProduct

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {R : Type w} [CommRing R] [Algebra k R]

namespace Derivation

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
    simp only [_root_.add_apply, map_add, algEquivSelf_tangentDeriv_apply,
      algEquivSelf_mapValueLinear_apply]
    simp only [mapValue_apply, Bialgebra.CounitAlgebra.algEquivSelf_map]
    -- Both sides are about the values at `h` in `R⟦X⟧` and `R`, and the inclusion of `R` is `C`.
    simp only [constantCoeffAlgHom_apply, IsScalarTower.coe_toAlgHom', PowerSeries.algebraMap_eq,
      restrictScalars_apply, LinearMap.coe_restrictScalars]
    exact eq_C_add_primitive_iff.symm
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
  let ρ := adjointRepresentation k H R⟦X⟧ u
  have hρ : Function.Bijective ρ := (adjointRepresentation k H R⟦X⟧).apply_bijective u
  have h₀ (x) : mapValue (constantCoeffAlgHom k) (ρ x) = mapValue (constantCoeffAlgHom k) x := by
    rw [mapValue_adjointRepresentation, hu₁, map_one, one_apply_eq_self]
  refine ((Equiv.ofBijective ρ hρ).existsUnique_congr fun x ↦ ?_).mpr
    (existsUnique_tangentDeriv_eq (ρ y) x₀)
  rw [Equiv.ofBijective_apply, h₀, ← adDerivation_pointsMulEquiv_symm,
    D.tangentDeriv_adDerivation_of_pointGauge_eq_zero hu, adDerivation_pointsMulEquiv_symm,
    hρ.injective.eq_iff]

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

/-- A horizontal section is the one attached to its value at `t = 0`. -/
@[simp]
theorem kerAdConnectionEquiv_symm_mapValue [Algebra ℚ R]
    (A : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧))
    (x : LinearMap.ker ((d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧).adConnection A)) :
    (kerAdConnectionEquiv A).symm (mapValue (constantCoeffAlgHom k) x.val) = x := by
  rw [← kerAdConnectionEquiv_apply, LinearEquiv.symm_apply_apply]

/-- The horizontal section attached to `x₀ ∈ Lie(G)(R)` has the value `x₀` at `t = 0`. -/
@[simp]
theorem mapValue_constantCoeff_kerAdConnectionEquiv_symm_apply [Algebra ℚ R]
    (A : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧))
    (x₀ : Derivation k H (Bialgebra.CounitAlgebra k H R)) :
    mapValue (constantCoeffAlgHom k) ((kerAdConnectionEquiv A).symm x₀).val = x₀ :=
  (kerAdConnectionEquiv_apply A _).symm.trans ((kerAdConnectionEquiv A).apply_symm_apply x₀)

end Derivation

namespace TauCeti.HopfAlgebra

/-- The case `A = 0` of `adConnection_mem_range_mapValue_ofPowerSeriesAlg_iff`: a Laurent series
whose derivative is a power series is a power series. -/
private theorem mem_range_mapValue_of_tangentDeriv_mem [HasUniqueDiv R]
    {x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)}
    (hx : (relativeLaurentSeriesDerivation k R).tangentDeriv x ∈
      LinearMap.range (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k))) :
    x ∈ LinearMap.range (Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)) := by
  rw [Derivation.mem_range_mapValue_ofPowerSeriesAlg_iff] at hx ⊢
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
    rw [relativeLaurentSeriesDerivation_pointGauge_mapValue, hu, map_zero]
  -- The adjoint action of a positive loop preserves the regular tangent vectors.
  have hAd (p : WithConv (H →ₐ[k] R⟦X⟧)) {z : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)}
      (hz : z ∈ LinearMap.range (Derivation.mapValue ι)) :
      Derivation.adjointRepresentation k H R⸨X⸩ (AlgHom.mapValue ι p) z ∈
        LinearMap.range (Derivation.mapValue ι) := by
    obtain ⟨z, rfl⟩ := hz
    exact ⟨_, Derivation.mapValue_adjointRepresentation ι p z⟩
  -- `Ad u x` has a regular derivative, so it is regular.
  have hz := hAd u hx
  rw [← Derivation.adDerivation_pointsMulEquiv_symm,
    ← D.tangentDeriv_adDerivation_of_pointGauge_eq_zero huι,
    Derivation.adDerivation_pointsMulEquiv_symm] at hz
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
    rw [← Derivation.mapValue_mapAlgHom_mem_range_mapValue_ofPowerSeriesAlg_iff hφ] at hx ⊢
    rw [Derivation.mapValue_adConnection _ _ _ (relativeLaurentSeriesDerivation_mapAlgHom φ),
      Derivation.mapValue_mapAlgHom_mapValue_ofPowerSeriesAlg] at hx
    exact mem_range_mapValue_of_adConnection_mem_of_rat hx
  · rintro ⟨y, rfl⟩
    exact ⟨_, Derivation.mapValue_adConnection (d⁄dX.restrictScalars k) _ _
      (relativeLaurentSeriesDerivation_ofPowerSeriesAlg k R) A y⟩

end TauCeti.HopfAlgebra
