/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.RingTheory.Derivation.DualNumber
import TauCeti.Algebra.DualNumber.Convolution

/-!
# The infinitesimal gauge action

Let `H` be a commutative Hopf algebra over `R`, the coordinate ring of an affine group `G`, and
let `D` be an `R`-derivation of a commutative `R`-algebra `B`. Tangent vectors `x` in
`Lie(G)(B)`, the derivations of `H` at the counit with values in `B`, can be differentiated
along `D` coefficientwise, giving the tangent vector `x′ = D ∘ x`
(`Derivation.tangentDeriv`). For a connection `D + A` on the trivial `G`-torsor over `B`, the
**adjoint connection** is the operator

`∇_ad x = x′ + [A, x]`

on `Lie(G)(B)` (`Derivation.adConnection`), the connection induced by `D + A` on the adjoint
bundle. It satisfies the Leibniz rule `∇_ad (b • x) = D b • x + b • ∇_ad x`.

The gauge action of `G(B)` on connections (`Derivation.pointGauge`) differentiates to `-∇_ad`.
Over the dual numbers `B[ε]`, with `D` extended coefficientwise
(`Derivation.mapCoeffsToDualNumber`), a tangent vector `x` gives the point `1 + ε x` of
`G(B[ε])` over the identity (`Derivation.dualNumberPoint`), and

`gauge (1 + ε x) A = A + ε ([x, A] - x′) = A - ε ∇_ad x`

(`Derivation.pointGauge_dualNumberPoint`). Consequently `1 + ε x` is an automorphism of the
connection `D + A` over `B[ε]` exactly when `∇_ad x = 0`, and the points of the gauge
stabilizer of `A` over `B[ε]` lying over the identity form a group isomorphic to the horizontal
sections `ker ∇_ad` (`Derivation.kerAdConnectionMulEquivStabilizer`). This is a group
isomorphism over `B[ε]`; it does not construct a Lie bracket on the stabilizer, and its intended
reading, that the Lie algebra of the automorphism group of a connection is the kernel of its
adjoint connection, is not formalized here. For the trivial connection `A = 0`, or for a
commutative group, `∇_ad` is the derivative `x ↦ x′`.

For `B = R⸨t⸩` and `D = d/dt` this is the infinitesimal gauge action `A ↦ [x, A] - x′` of
the loop algebra `𝔤⸨t⸩` on connections `d + A dt` on the punctured formal disc, computed with
coefficients in `R⸨t⸩[ε]`.

The adjoint connection is covariant for the gauge action: `Ad g` carries the adjoint connection
of `D + A` to that of `D + g · A`, `∇_{g · A} (Ad g x) = Ad g (∇_A x)`
(`Derivation.adConnection_pointGauge_adDerivation`). For `A = 0` this measures the failure of
`Ad g` to commute with `D`: `(Ad g x)′ = Ad g x′ + [dlog g, Ad g x]`
(`Derivation.tangentDeriv_adDerivation`). For loops this is the Maurer–Cartan equation behind the
action of the loop group on the affine Kac–Moody algebra.

## Main definitions

* `Derivation.tangentDeriv D`: the derivative `x ↦ D ∘ x` of tangent vectors along `D`.
* `Derivation.adConnection D A`: the adjoint connection `∇_ad x = x′ + [A, x]` of `D + A`.
* `Derivation.kerAdConnectionMulEquivStabilizer D A`: the horizontal sections of `∇_ad` form
  a group isomorphic to the automorphisms of `D + A` over `B[ε]` lying over the identity.

## Main results

* `Derivation.tangentDeriv_smul`, `Derivation.adConnection_smul`: the Leibniz rules.
* `Derivation.pointGauge_dualNumberPoint`: the infinitesimal gauge action is `-∇_ad`.
* `Derivation.dualNumberPoint_mem_pointGaugeStabilizer_iff`: `1 + ε x` fixes `A` exactly when
  `∇_ad x = 0`.
* `Derivation.adConnection_pointGauge_adDerivation`: gauge covariance of the adjoint connection.
* `Derivation.tangentDeriv_adDerivation`: `(Ad g x)′ = Ad g x′ + [dlog g, Ad g x]`.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.4, (1.2-4), and §1.2.6, (1.2-7).
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §1.1, (1.2), and §4.3.
-/

public section

open TauCeti WithConv TrivSqZeroExt DualNumber

namespace Derivation

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing B] [Algebra R B] (D : Derivation R B B)

section TangentDeriv

/-- A derivation `D` of `B` is linear over `H` on the counit algebra, where `H` acts through
its counit by scalars of `R`. -/
private noncomputable def counitAlgebraLinearMap :
    Bialgebra.CounitAlgebra R H B →ₗ[H] Bialgebra.CounitAlgebra R H B where
  toFun c := (Bialgebra.CounitAlgebra.algEquivSelf R H B).symm
    (D (Bialgebra.CounitAlgebra.algEquivSelf R H B c))
  map_add' c c' := by simp only [map_add]
  map_smul' h c := by
    apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
    simp only [AlgEquiv.apply_symm_apply, Bialgebra.CounitAlgebra.algEquivSelf_smul,
      RingHom.id_apply, ← Algebra.smul_def, D.map_smul]

private lemma counitAlgebraLinearMap_apply (c : Bialgebra.CounitAlgebra R H B) :
    counitAlgebraLinearMap (H := H) D c = (Bialgebra.CounitAlgebra.algEquivSelf R H B).symm
      (D (Bialgebra.CounitAlgebra.algEquivSelf R H B c)) :=
  (rfl)

/-- **The derivative of tangent vectors** along `D`: a tangent vector `x` in `Lie(G)(B)`, a
derivation of `H` at the counit, is sent to `x′ = D ∘ x`, again a tangent vector because
`D` kills the scalars through which `H` acts. -/
noncomputable def tangentDeriv :
    Derivation R H (Bialgebra.CounitAlgebra R H B) →ₗ[R]
      Derivation R H (Bialgebra.CounitAlgebra R H B) :=
  ((counitAlgebraLinearMap (H := H) D).compDer (R := R)).restrictScalars R

/-- The derivative of a tangent vector is `D` applied to its values. -/
theorem algEquivSelf_tangentDeriv_apply (x : Derivation R H (Bialgebra.CounitAlgebra R H B))
    (a : H) :
    Bialgebra.CounitAlgebra.algEquivSelf R H B (D.tangentDeriv x a) =
      D (Bialgebra.CounitAlgebra.algEquivSelf R H B (x a)) := by
  simp only [tangentDeriv, LinearMap.coe_restrictScalars, Derivation.coe_comp,
    LinearMap.comp_apply, Derivation.coeFn_coe,
    counitAlgebraLinearMap_apply, AlgEquiv.apply_symm_apply]

/-- **The Leibniz rule** for the derivative of tangent vectors over the coefficient ring:
`(b • x)′ = D b • x + b • x′`. -/
theorem tangentDeriv_smul (b : B) (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.tangentDeriv (b • x) = D b • x + b • D.tangentDeriv x := by
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
  simp only [algEquivSelf_tangentDeriv_apply, algEquivSelf_derivation_smul_apply, add_apply,
    map_add, D.leibniz, smul_eq_mul]
  ring

end TangentDeriv

section AdConnection

/-- **The adjoint connection** `∇_ad x = x′ + [A, x]` of the connection `D + A`: the connection
it induces on the tangent vectors `Lie(G)(B)`, the sections of the adjoint bundle. -/
noncomputable def adConnection (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    Derivation R H (Bialgebra.CounitAlgebra R H B) →ₗ[R]
      Derivation R H (Bialgebra.CounitAlgebra R H B) :=
  D.tangentDeriv + LieAlgebra.ad R _ A

theorem adConnection_apply (A x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.adConnection A x = D.tangentDeriv x + ⁅A, x⁆ :=
  (rfl)

/-- The adjoint connection of the trivial connection `D` is the derivative of tangent vectors. -/
@[simp]
theorem adConnection_zero : D.adConnection (H := H) 0 = D.tangentDeriv := by
  ext x : 1
  simp [adConnection_apply]

/-- For a commutative group the bracket vanishes, so the adjoint connection of every connection
is the derivative of tangent vectors. -/
theorem adConnection_of_isCocomm [_root_.Coalgebra.IsCocomm R H]
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.adConnection A = D.tangentDeriv := by
  ext x : 1
  rw [adConnection_apply, trivial_lie_zero, add_zero]

/-- **The Leibniz rule** for the adjoint connection over the coefficient ring:
`∇_ad (b • x) = D b • x + b • ∇_ad x`. -/
theorem adConnection_smul (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) (b : B)
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.adConnection A (b • x) = D b • x + b • D.adConnection A x := by
  rw [adConnection_apply, adConnection_apply, tangentDeriv_smul, lie_smul, smul_add, add_assoc]

end AdConnection

section InfinitesimalGauge

/- As in `TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints`, the `simp` calls below remove
`Bialgebra.CounitAlgebra.algEquivSelf_apply`: it would erase the identification of the counit
algebra with `B` inside dual-number coordinates, after which the component lemmas such as
`TrivSqZeroExt.fst_inr` no longer match. -/

/-- The adjoint connection, read in the coefficient algebra, is
`∇_ad x = x′ + A ⋆ x - x ⋆ A` in the convolution algebra. -/
private lemma toConv_algEquivSelf_comp_adConnection
    (A x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (D.adConnection A x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) =
      toConv ((D : B →ₗ[R] B) ∘ₗ
          (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
            (x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) +
        toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
            (A : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) *
          toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
            (x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) -
        toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
            (x : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) *
          toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
            (A : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) := by
  have hmul (d₁ d₂ : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
      (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
          (toConv (d₁ : H →ₗ[R] Bialgebra.CounitAlgebra R H B) *
            toConv (d₂ : H →ₗ[R] Bialgebra.CounitAlgebra R H B)).ofConv =
        (toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
            (d₁ : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) *
          toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
            (d₂ : H →ₗ[R] Bialgebra.CounitAlgebra R H B))).ofConv :=
    LinearMap.algHom_comp_convMul_distrib
      (Bialgebra.CounitAlgebra.algEquivSelf R H B).toAlgHom _ _
  rw [adConnection_apply, Derivation.coe_add_linearMap, LinearMap.comp_add, coe_bracket,
    LinearMap.comp_sub, hmul, hmul, toConv_add, toConv_sub, toConv_ofConv, toConv_ofConv,
    add_sub_assoc]
  congr 2
  ext a
  simp [algEquivSelf_tangentDeriv_apply, -Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- The classical part of the constant lift of a tangent vector `y` to `B[ε]` is `y`. -/
private lemma fstHom_comp_inl (y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (fstHom R B B).toLinearMap ∘ₗ
      (Bialgebra.CounitAlgebra.algEquivSelf R H B[ε]).toLinearMap ∘ₗ
        (mapValue (inlAlgHom R B B) y).toLinearMap =
      (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ y.toLinearMap := by
  ext a
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- The infinitesimal part of the constant lift of a tangent vector to `B[ε]` vanishes. -/
private lemma sndHom_comp_inl (y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (sndHom B B).restrictScalars R ∘ₗ
        (Bialgebra.CounitAlgebra.algEquivSelf R H B[ε]).toLinearMap ∘ₗ
          (mapValue (inlAlgHom R B B) y).toLinearMap = 0 := by
  ext a
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- The classical part of `ε y` vanishes. -/
private lemma fstHom_comp_eps_smul_inl (y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (fstHom R B B).toLinearMap ∘ₗ
      (Bialgebra.CounitAlgebra.algEquivSelf R H B[ε]).toLinearMap ∘ₗ
        ((ε : B[ε]) • mapValue (inlAlgHom R B B) y).toLinearMap = 0 := by
  ext a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    AlgEquiv.toLinearMap_apply, algEquivSelf_derivation_smul_apply]
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- The infinitesimal part of `ε y` is `y`. -/
private lemma sndHom_comp_eps_smul_inl (y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (sndHom B B).restrictScalars R ∘ₗ
        (Bialgebra.CounitAlgebra.algEquivSelf R H B[ε]).toLinearMap ∘ₗ
          ((ε : B[ε]) • mapValue (inlAlgHom R B B) y).toLinearMap =
      (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ y.toLinearMap := by
  ext a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    AlgEquiv.toLinearMap_apply, algEquivSelf_derivation_smul_apply]
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- **The infinitesimal gauge action.** Over the dual numbers `B[ε]`, with `D` extended
coefficientwise, the point `1 + ε x` carries the connection `D + A` to
`D + A + ε ([x, A] - x′) = D + A - ε ∇_ad x`. -/
theorem pointGauge_dualNumberPoint (A x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.mapCoeffsToDualNumber.pointGauge x.dualNumberPoint (mapValue (inlAlgHom R B B) A) =
      mapValue (inlAlgHom R B B) A -
        (ε : B[ε]) • mapValue (inlAlgHom R B B) (D.adConnection A x) := by
  rw [pointGauge_eq_iff]
  have hA'F : (fstHom R B B).toLinearMap ∘ₗ
      (Bialgebra.CounitAlgebra.algEquivSelf R H B[ε]).toLinearMap ∘ₗ
        (mapValue (inlAlgHom R B B) A -
          (ε : B[ε]) • mapValue (inlAlgHom R B B) (D.adConnection A x)).toLinearMap =
      (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ A.toLinearMap := by
    rw [Derivation.coe_sub_linearMap, LinearMap.comp_sub, LinearMap.comp_sub, fstHom_comp_inl,
      fstHom_comp_eps_smul_inl, sub_zero]
  have hA'S : (sndHom B B).restrictScalars R ∘ₗ
      (Bialgebra.CounitAlgebra.algEquivSelf R H B[ε]).toLinearMap ∘ₗ
        (mapValue (inlAlgHom R B B) A -
          (ε : B[ε]) • mapValue (inlAlgHom R B B) (D.adConnection A x)).toLinearMap =
      -((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (D.adConnection A x).toLinearMap) := by
    rw [Derivation.coe_sub_linearMap, LinearMap.comp_sub, LinearMap.comp_sub, sndHom_comp_inl,
      sndHom_comp_eps_smul_inl, zero_sub]
  -- `D` kills the identity point, whose values are scalars.
  have hD1 : (D : B →ₗ[R] B) ∘ₗ (1 : WithConv (H →ₗ[R] B)).ofConv = 0 := by
    ext a
    simp [LinearMap.convOne_apply]
  -- Compare the classical and the infinitesimal components of both sides of the gauge equation.
  refine ofConv_injective (DualNumber.linearMap_ext_fstHom_sndHom ?_ ?_)
  · rw [ofConv_toConv, fstHom_comp_mapCoeffsToDualNumber_comp, fstHom_comp_dualNumberPoint,
      ofConv_sub, LinearMap.comp_sub, LinearMap.algHom_comp_convMul_distrib,
      LinearMap.algHom_comp_convMul_distrib]
    simp only [fstHom_comp_dualNumberPoint, fstHom_comp_inl, hA'F, hD1, toConv_ofConv, one_mul,
      mul_one, sub_self]
  · rw [ofConv_toConv, sndHom_comp_mapCoeffsToDualNumber_comp, sndHom_comp_dualNumberPoint,
      ofConv_sub, LinearMap.comp_sub, WithConv.snd_comp_convMul, WithConv.snd_comp_convMul]
    simp only [fstHom_comp_dualNumberPoint, sndHom_comp_dualNumberPoint, fstHom_comp_inl,
      sndHom_comp_inl, hA'F, hA'S, toConv_ofConv, toConv_zero, toConv_neg,
      toConv_algEquivSelf_comp_adConnection, mul_one, mul_zero, zero_add, ← ofConv_sub]
    rw [← ofConv_toConv ((D : B →ₗ[R] B) ∘ₗ _)]
    congr 1
    abel

/-- **Infinitesimal automorphisms of a connection.** The point `1 + ε x` fixes the connection
`D + A` over `B[ε]` exactly when `x` is horizontal for the adjoint connection: `∇_ad x = 0`. -/
theorem dualNumberPoint_mem_pointGaugeStabilizer_iff
    (A x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    x.dualNumberPoint ∈
        D.mapCoeffsToDualNumber.pointGaugeStabilizer (mapValue (inlAlgHom R B B) A) ↔
      D.adConnection A x = 0 := by
  rw [mem_pointGaugeStabilizer_iff, pointGauge_dualNumberPoint, sub_eq_self]
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero, smul_zero]⟩
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
  have := congrArg (fun d : Derivation R H (Bialgebra.CounitAlgebra R H B[ε]) =>
    (Bialgebra.CounitAlgebra.algEquivSelf R H B[ε] (d a)).snd) h
  rw [algEquivSelf_derivation_smul_apply] at this
  simpa [-Bialgebra.CounitAlgebra.algEquivSelf_apply] using this

/-- **Infinitesimal automorphisms of a connection.** The automorphisms of `D + A` over `B[ε]`
lying over the identity of `G(B)` are the points `1 + ε x` with `∇_ad x = 0`, and their product
corresponds to the sum of the `x`: they form a group isomorphic to the additive group
`ker ∇_ad`. This is the group-level content of the statement that the Lie algebra of the
automorphism group of a connection is the kernel of its adjoint connection; no Lie bracket is
involved here. -/
noncomputable def kerAdConnectionMulEquivStabilizer
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    Multiplicative (LinearMap.ker (D.adConnection A)) ≃*
      ↥(D.mapCoeffsToDualNumber.pointGaugeStabilizer (mapValue (inlAlgHom R B B) A) ⊓
        (AlgHom.mapValue (H := H) (fstHom R B B)).ker) :=
  MulEquiv.ofBijective
    ({ toFun x := ⟨x.toAdd.val.dualNumberPoint, Subgroup.mem_inf.mpr
        ⟨(D.dualNumberPoint_mem_pointGaugeStabilizer_iff A _).mpr x.toAdd.property,
          mapValue_fstHom_dualNumberPoint _⟩⟩
       map_one' := Subtype.ext dualNumberPoint_zero
       map_mul' x y := Subtype.ext (dualNumberPoint_add _ _) } :
      Multiplicative (LinearMap.ker (D.adConnection A)) →*
        ↥(D.mapCoeffsToDualNumber.pointGaugeStabilizer (mapValue (inlAlgHom R B B) A) ⊓
          (AlgHom.mapValue (H := H) (fstHom R B B)).ker))
    ⟨fun x y h => Multiplicative.toAdd.injective
        (Subtype.ext (dualNumberPoint_injective (congrArg Subtype.val h))),
      fun ⟨g, hg⟩ => by
        obtain ⟨hstab, hker⟩ := Subgroup.mem_inf.mp hg
        obtain ⟨x, rfl⟩ := mem_ker_mapValue_fstHom_iff.mp hker
        exact ⟨Multiplicative.ofAdd
          ⟨x, (D.dualNumberPoint_mem_pointGaugeStabilizer_iff A x).mp hstab⟩, rfl⟩⟩

@[simp]
theorem coe_kerAdConnectionMulEquivStabilizer_apply
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B))
    (x : Multiplicative (LinearMap.ker (D.adConnection A))) :
    (D.kerAdConnectionMulEquivStabilizer A x : WithConv (H →ₐ[R] B[ε])) =
      x.toAdd.val.dualNumberPoint :=
  (rfl)

end InfinitesimalGauge

section GaugeCovariance

/-- **Gauge covariance of the adjoint connection.** The adjoint action of `g ∈ G(B)` carries the
adjoint connection of `D + A` to that of its gauge transform `g · A = Ad g A - dlog g`:
`∇_{g · A} (Ad g x) = Ad g (∇_A x)`. -/
theorem adConnection_pointGauge_adDerivation (g : WithConv (H →ₐ[R] B))
    (A x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.adConnection (D.pointGauge g A)
        (adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) x) =
      adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g)
        (D.adConnection A x) := by
  have hGGi : toConv g.ofConv.toLinearMap * toConv (g⁻¹).ofConv.toLinearMap = 1 :=
    WithConv.algHom_toConv_mul_toConv_inv g
  have hGiG (y : WithConv (H →ₗ[R] B)) :
      toConv (g⁻¹).ofConv.toLinearMap * (toConv g.ofConv.toLinearMap * y) = y := by
    rw [← mul_assoc, WithConv.algHom_toConv_inv_mul_toConv g, one_mul]
  -- `D` kills the identity point, whose values are scalars.
  have hD1 : toConv ((D : B →ₗ[R] B) ∘ₗ (1 : WithConv (H →ₗ[R] B)).ofConv) = 0 := by
    refine ofConv_injective (LinearMap.ext fun a => ?_)
    simp [LinearMap.convOne_apply]
  -- Differentiating `g ⋆ g⁻¹ = 1` gives `D ∘ g⁻¹ = -(g⁻¹ ⋆ (D ∘ g) ⋆ g⁻¹)`.
  have hDGi : toConv ((D : B →ₗ[R] B) ∘ₗ (g⁻¹).ofConv.toLinearMap) =
      -(toConv (g⁻¹).ofConv.toLinearMap * (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
        toConv (g⁻¹).ofConv.toLinearMap)) := by
    have h := Derivation.toConv_comp_convMul D (toConv g.ofConv.toLinearMap)
      (toConv (g⁻¹).ofConv.toLinearMap)
    rw [hGGi, hD1, ofConv_toConv, ofConv_toConv] at h
    rw [← hGiG (toConv ((D : B →ₗ[R] B) ∘ₗ (g⁻¹).ofConv.toLinearMap)),
      eq_neg_of_add_eq_zero_right h.symm, mul_neg]
  have hAd (y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
      (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
          ↑(adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) y) =
        (toConv g.ofConv.toLinearMap *
          toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
            (y : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) *
          toConv (g⁻¹).ofConv.toLinearMap).ofConv := by
    rw [← toConv_algEquivSelf_comp_adDerivation, ofConv_toConv]
  have key : toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (D.adConnection (D.pointGauge g A)
          (adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) x) :
            H →ₗ[R] Bialgebra.CounitAlgebra R H B)) =
      toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g)
          (D.adConnection A x) : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) := by
    conv_rhs => rw [toConv_algEquivSelf_comp_adDerivation, toConv_algEquivSelf_comp_adConnection]
    rw [toConv_algEquivSelf_comp_adConnection, pointGauge_def, Derivation.coe_sub_linearMap,
      LinearMap.comp_sub, toConv_sub, toConv_algEquivSelf_comp_pointRightLogDeriv, hAd, hAd,
      ofConv_toConv, Derivation.toConv_comp_convMul, ofConv_toConv,
      Derivation.toConv_comp_convMul, hDGi]
    -- Both sides are now words in `g`, `g⁻¹`, `D ∘ g` and the coefficients of `A` and `x`.
    simp only [toConv_ofConv, mul_add, add_mul, mul_sub, sub_mul, mul_neg, mul_assoc, hGiG]
    abel
  exact Derivation.ext fun a => (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
    (LinearMap.congr_fun (congrArg ofConv key) a)

/-- **The derivative of an adjoint transform.** For a point `g ∈ G(B)` and a tangent vector `x`,
`(Ad g x)′ = Ad g x′ + [dlog g, Ad g x]`: the adjoint action fails to commute with `D` by the
adjoint action of the logarithmic derivative `dlog g = (D g) g⁻¹`. This is the case `A = 0` of the
gauge covariance `Derivation.adConnection_pointGauge_adDerivation`. -/
theorem tangentDeriv_adDerivation (g : WithConv (H →ₐ[R] B))
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.tangentDeriv (adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) x) =
      adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g)
          (D.tangentDeriv x) +
        ⁅D.pointRightLogDeriv g,
          adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) x⁆ := by
  have h := D.adConnection_pointGauge_adDerivation g 0 x
  rw [pointGauge_zero, adConnection_zero, adConnection_apply, neg_lie] at h
  rw [← h, neg_add_cancel_right]

end GaugeCovariance

end Derivation
