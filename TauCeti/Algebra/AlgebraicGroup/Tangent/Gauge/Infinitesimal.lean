/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
sections `ker ∇_ad` (`Derivation.kerAdConnectionMulEquivStabilizer`): the Lie algebra of the
automorphism group of a connection is the kernel of its adjoint connection. For the trivial
connection `A = 0`, or for a commutative group, `∇_ad` is the derivative `x ↦ x′`.

For `B = R⸨t⸩` and `D = d/dt` this is the infinitesimal gauge action `A ↦ [x, A] - x′` of
the loop algebra `𝔤⸨t⸩` on connections `d + A dt` on the punctured formal disc, computed with
coefficients in `R⸨t⸩[ε]`.

## Main definitions

* `Derivation.tangentDeriv D`: the derivative `x ↦ D ∘ x` of tangent vectors along `D`.
* `Derivation.adConnection D A`: the adjoint connection `∇_ad x = x′ + [A, x]` of `D + A`.
* `Derivation.dualNumberPoint x`: the point `1 + ε x` of `G(B[ε])` of a tangent vector `x`.
* `Derivation.kerAdConnectionMulEquivStabilizer D A`: the horizontal sections of `∇_ad` are
  the infinitesimal automorphisms of `D + A`.

## Main results

* `Derivation.tangentDeriv_smul`, `Derivation.adConnection_smul`: the Leibniz rules.
* `Derivation.pointGauge_dualNumberPoint`: the infinitesimal gauge action is `-∇_ad`.
* `Derivation.dualNumberPoint_mem_pointGaugeStabilizer_iff`: `1 + ε x` fixes `A` exactly when
  `∇_ad x = 0`.
* `Derivation.mem_ker_mapValue_fstHom_iff`: the points of `G(B[ε])` over the identity are the
  points `1 + ε x`.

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

section DualNumberPoint

/- In the `simp` calls below, `Bialgebra.CounitAlgebra.algEquivSelf_apply` is removed: it would
erase the identification of the counit algebra with `B` inside dual-number coordinates, after
which the component lemmas such as `TrivSqZeroExt.fst_inr` no longer match. -/

/-- **The dual-number point `1 + ε x`** of a tangent vector `x`: the point of `G(B[ε])` whose
classical part is the identity and whose infinitesimal part is `x`. -/
noncomputable def dualNumberPoint (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    WithConv (H →ₐ[R] B[ε]) :=
  AlgHom.mapValue (Bialgebra.CounitAlgebra.algEquivSelf R H B).toAlgHom.dualNumberMap
    (derivationMulEquivTangentKer R H B (Multiplicative.ofAdd x)).val

/-- The value of `1 + ε x` at `a` is `counit a + ε x a`. -/
@[simp]
theorem dualNumberPoint_apply (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) (a : H) :
    x.dualNumberPoint.ofConv a =
      inl (algebraMap R B (Coalgebra.counit a)) +
        inr (Bialgebra.CounitAlgebra.algEquivSelf R H B (x a)) := by
  ext
  · simp only [dualNumberPoint, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      AlgHom.dualNumberMap_fst, fst_add, fst_inl, fst_inr, add_zero, AlgEquiv.coe_toAlgHom,
      derivationMulEquivTangentKer_apply_fst, Bialgebra.CounitAlgebra.algebraMap_apply]
    exact Bialgebra.CounitAlgebra.algEquivSelf_apply R H B _
  · simp only [dualNumberPoint, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      AlgHom.dualNumberMap_snd, snd_add, snd_inl, snd_inr, zero_add, AlgEquiv.coe_toAlgHom,
      derivationMulEquivTangentKer_apply_snd, toAdd_ofAdd]

/-- The classical part of `1 + ε x` is the counit. -/
theorem fstHom_comp_dualNumberPoint (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (fstHom R B B).toLinearMap ∘ₗ x.dualNumberPoint.ofConv.toLinearMap =
      (1 : WithConv (H →ₗ[R] B)).ofConv := by
  ext a
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- The infinitesimal part of `1 + ε x` is `x`. -/
theorem sndHom_comp_dualNumberPoint (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (sndHom B B).restrictScalars R ∘ₗ x.dualNumberPoint.ofConv.toLinearMap =
      (Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ x.toLinearMap := by
  ext a
  simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- The point `1 + ε 0` is the identity. -/
@[simp]
theorem dualNumberPoint_zero :
    dualNumberPoint (0 : Derivation R H (Bialgebra.CounitAlgebra R H B)) = 1 := by
  rw [dualNumberPoint, ofAdd_zero, map_one, OneMemClass.coe_one, map_one]

/-- **Tangent vectors add as dual-number points multiply**:
`1 + ε (x + y) = (1 + ε x) (1 + ε y)`. -/
@[simp]
theorem dualNumberPoint_add (x y : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (x + y).dualNumberPoint = x.dualNumberPoint * y.dualNumberPoint := by
  simp only [dualNumberPoint, ofAdd_add, map_mul, Subgroup.coe_mul]

/-- A tangent vector is determined by its dual-number point. -/
theorem dualNumberPoint_injective :
    Function.Injective (dualNumberPoint (R := R) (H := H) (B := B)) := by
  intro x y h
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
  have := congrArg (fun g : WithConv (H →ₐ[R] B[ε]) => (g.ofConv a).snd) h
  simpa [-Bialgebra.CounitAlgebra.algEquivSelf_apply] using this

/-- The classical part of `1 + ε x` is the identity point. -/
theorem mapValue_fstHom_dualNumberPoint (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    AlgHom.mapValue (fstHom R B B) x.dualNumberPoint = 1 := by
  refine ofConv_injective (AlgHom.ext fun a => ?_)
  simp [AlgHom.convOne_apply, -Bialgebra.CounitAlgebra.algEquivSelf_apply]

/-- **The points of `G(B[ε])` over the identity are the points `1 + ε x`** of tangent vectors. -/
theorem mem_ker_mapValue_fstHom_iff {g : WithConv (H →ₐ[R] B[ε])} :
    g ∈ (AlgHom.mapValue (H := H) (fstHom R B B)).ker ↔ ∃ x, dualNumberPoint x = g := by
  refine ⟨fun hg => ?_, fun ⟨x, hx⟩ => hx ▸ mapValue_fstHom_dualNumberPoint x⟩
  have hfst (a : H) : (g.ofConv a).fst = algebraMap R B (Coalgebra.counit a) := by
    simpa [AlgHom.convOne_apply] using congrArg (fun f => f.ofConv a) (MonoidHom.mem_ker.mp hg)
  -- Move `g` to the dual numbers of the counit algebra, where the tangent kernel lives.
  set g' :=
    AlgHom.mapValue (Bialgebra.CounitAlgebra.algEquivSelf R H B).symm.toAlgHom.dualNumberMap g
  have hg' : g' ∈ tangentKer R H B := by
    rw [mem_tangentKer_iff]
    ext a
    simp only [g', AlgHom.mapValue_apply, AlgHom.coe_comp, Function.comp_apply, fstHom_apply,
      AlgHom.dualNumberMap_fst, hfst, AlgHom.commutes, IsScalarTower.coe_toAlgHom',
      Bialgebra.CounitAlgebra.algebraMap_apply]
    exact (Bialgebra.CounitAlgebra.algebraMap_base R H B _).symm
  refine ⟨((derivationMulEquivTangentKer R H B).symm ⟨g', hg'⟩).toAdd, ?_⟩
  rw [dualNumberPoint, ofAdd_toAdd, MulEquiv.apply_symm_apply]
  refine ofConv_injective (AlgHom.ext fun a => TrivSqZeroExt.ext ?_ ?_) <;>
    simp [g', -Bialgebra.CounitAlgebra.algEquivSelf_apply,
      -Bialgebra.CounitAlgebra.algEquivSelf_symm_apply]

end DualNumberPoint

section InfinitesimalGauge

/-- A linear map into the dual numbers is determined by its classical and infinitesimal
components. -/
private lemma dualNumber_linearMap_ext {f g : H →ₗ[R] B[ε]}
    (h₁ : (fstHom R B B).toLinearMap ∘ₗ f = (fstHom R B B).toLinearMap ∘ₗ g)
    (h₂ : (sndHom B B).restrictScalars R ∘ₗ f = (sndHom B B).restrictScalars R ∘ₗ g) :
    f = g :=
  LinearMap.ext fun a => TrivSqZeroExt.ext (LinearMap.congr_fun h₁ a) (LinearMap.congr_fun h₂ a)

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

/-- The classical part of `D` extended to `B[ε]` is `D` applied to the classical part. -/
private lemma fstHom_comp_mapCoeffsToDualNumber_comp (f : H →ₗ[R] B[ε]) :
    (fstHom R B B).toLinearMap ∘ₗ (D.mapCoeffsToDualNumber : B[ε] →ₗ[R] B[ε]) ∘ₗ f =
      (D : B →ₗ[R] B) ∘ₗ (fstHom R B B).toLinearMap ∘ₗ f := by
  ext a
  simp

/-- The infinitesimal part of `D` extended to `B[ε]` is `D` applied to the infinitesimal part. -/
private lemma sndHom_comp_mapCoeffsToDualNumber_comp (f : H →ₗ[R] B[ε]) :
    (sndHom B B).restrictScalars R ∘ₗ
        (D.mapCoeffsToDualNumber : B[ε] →ₗ[R] B[ε]) ∘ₗ f =
      (D : B →ₗ[R] B) ∘ₗ (sndHom B B).restrictScalars R ∘ₗ f := by
  ext a
  simp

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
  refine ofConv_injective (dualNumber_linearMap_ext ?_ ?_)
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

/-- **The Lie algebra of the automorphism group of a connection** is the kernel of its adjoint
connection: the automorphisms of `D + A` over `B[ε]` lying over the identity of `G(B)` are the
points `1 + ε x` with `∇_ad x = 0`, and their product corresponds to the sum of the `x`. -/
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

end Derivation
