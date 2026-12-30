/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AffineDual.Basic
import TauCeti.Algebra.Lie.Current.ContinuousCohomology
import TauCeti.LinearAlgebra.PerfectPairing.BaseChange

/-!
# Connections over an algebra and the dual of the affine central extension

Let `L` be a Lie algebra over a commutative ring `k`, let `κ` be an invariant symmetric bilinear
form on `L`, and let `ĝ = L((t)) ⊕ k K` be the central extension of the formal currents of level
`κ`, as in `TauCeti.Algebra.Lie.Current.AffineDual.Basic`. That file identifies the connections
`d + A dt` over `k` with the continuous functionals on `ĝ` of level one. This file does the same for
connections with coefficients in a commutative `k`-algebra `S`.

A connection `d + A dt` with `A ∈ S((t)) ⊗ L` defines the `S`-valued continuous linear functional

`x + a K ↦ Res κ(A, x) dt + a`

of level one on `ĝ` (`TauCeti.CurrentAlgebra.connectionFunctional`), for the `S((t))`-bilinear
extension of `κ`. It is natural in `S`. If this extension identifies `S((t)) ⊗ L` with its dual,
these are all the functionals of level one, each for exactly one connection, for the discrete
topology on `S` (`TauCeti.CurrentAlgebra.connectionFunctionalEquiv`). This holds for every `S` if
`L` is finitely generated and projective and `κ` identifies it with its dual.

## Main definitions

* `TauCeti.CurrentAlgebra.connectionFunctional`: the functional on `ĝ` of a connection over a
  commutative `k`-algebra.
* `TauCeti.CurrentAlgebra.connectionFunctionalEquiv`: if the `S((t))`-bilinear extension of `κ`
  identifies `S((t)) ⊗ L` with its dual, the connections over `S` are the `S`-valued functionals of
  level one.

## Main results

* `TauCeti.CurrentAlgebra.connectionFunctional_map`: the functional is natural in the coefficient
  algebra.
* `TauCeti.CurrentAlgebra.connectionFunctional_injective`: a connection is determined by its
  functional if the extension of `κ` is injective as a map to the dual.
* `TauCeti.CurrentAlgebra.connectionFunctional_bijective_of_bijective`: the connections over every
  `S` are the functionals of level one if `L` is finitely generated and projective and `κ`
  identifies it with its dual.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §8.3.2.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.3.
-/

public section

noncomputable section

open Module LieModule.Cohomology
open LieAlgebra (ofProd)
open LieAlgebra.ofTwoCocycle (centralElement proj inl extendLinearMap extendLinearMap_apply
  isLocallyConstant_extendLinearMap continuousLinearMap_ext)
open scoped TensorProduct LaurentSeries

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] {κ : LinearMap.BilinForm k L}
  (hκ : κ.lieInvariant L) (hκs : κ.IsSymm)

local notation "C" => currentAlgebra k L
local notation "cκ" => twoCocycleOfBilinear k L (-κ) hκ.neg hκs.neg
local notation "ĝ" => LieAlgebra.ofTwoCocycle cκ

variable {S : Type*} [CommRing S] [Algebra k S] [TopologicalSpace S]

/-- The functional of level one on the central extension of a connection `d + A dt` over a
commutative `k`-algebra `S`: it takes `x + a K` to `Res κ(A, x) dt + a`, for the `S((t))`-bilinear
extension of `κ`. For `S = k` it is `TauCeti.CurrentAlgebra.affineFunctional` of the pair `(A, 1)`
(`TauCeti.CurrentAlgebra.connectionFunctional_eq_affineFunctional`). -/
def connectionFunctional (A : S⸨X⸩ ⊗[k] L) : ĝ →L[k] S where
  toLinearMap := extendLinearMap cκ (relativeResidueProductPairing κ S A) 1
  cont := (isLocallyConstant_extendLinearMap cκ
    (isLocallyConstant_relativeResidueProductPairing κ A) 1).continuous

/-- The functional of a connection in terms of the two coordinates of the extension. -/
theorem connectionFunctional_apply (A : S⸨X⸩ ⊗[k] L) (v : ĝ) :
    connectionFunctional hκ hκs A v = relativeResidueProductPairing κ S A (proj cκ v) +
      algebraMap k S (TrivialLieModule.equiv k C k ((ofProd cκ).symm v).2) := by
  simp [connectionFunctional, extendLinearMap_apply, Algebra.algebraMap_eq_smul_one]

/-- The value of the functional of `d + A dt` at `x + a K` is `Res κ(A, x) dt + a`. -/
@[simp]
theorem connectionFunctional_ofProd (A : S⸨X⸩ ⊗[k] L) (x : C) (a : TrivialLieModule k C k) :
    connectionFunctional hκ hκs A (ofProd cκ (x, a)) = relativeResidueProductPairing κ S A x +
      algebraMap k S (TrivialLieModule.equiv k C k a) := by
  simp [connectionFunctional_apply]

/-- The value of the functional of `d + A dt` at the mode `t^n ⊗ x` is the coefficient of order
`-1 - n` of the series `κ(A, x)`. -/
theorem connectionFunctional_ofProd_single_tmul (A : S⸨X⸩ ⊗[k] L) (n : ℤ) (x : L) :
    connectionFunctional hκ hκs A (ofProd cκ (HahnSeries.single n 1 ⊗ₜ x, 0)) =
      (LinearMap.BilinForm.baseChange S⸨X⸩ κ A (1 ⊗ₜ x)).coeff (-1 - n) := by
  simp [relativeResidueProductPairing_single_tmul_right]

/-- The functional of a connection has level one. -/
@[simp]
theorem connectionFunctional_centralElement (A : S⸨X⸩ ⊗[k] L) :
    connectionFunctional hκ hκs A (centralElement cκ) = 1 := by
  simp [connectionFunctional_apply]

/-- Over the base ring the functional of a connection is the functional of the pair `(A, 1)`. -/
theorem connectionFunctional_eq_affineFunctional [TopologicalSpace k] [ContinuousAdd k]
    [ContinuousConstSMul k k] (A : C) :
    connectionFunctional hκ hκs A = affineFunctional hκ hκs (A, 1) := by
  ext v
  simp [connectionFunctional_apply, affineFunctional_apply]

/-- The functional of a connection is natural in the coefficient algebra. -/
@[simp]
theorem connectionFunctional_map {T : Type*} [CommRing T] [Algebra k T] [TopologicalSpace T]
    (g : S →ₐ[k] T) (A : S⸨X⸩ ⊗[k] L) (v : ĝ) :
    connectionFunctional hκ hκs (LieAlgebra.ExtendScalars.map (HahnSeries.mapAlgHom g) LieHom.id A)
      v = g (connectionFunctional hκ hκs A v) := by
  simp [connectionFunctional_apply]

/-- A connection `d + A dt` over a commutative `k`-algebra `S` is determined by its functional if the
`S((t))`-bilinear extension of `κ` is injective as a map to the dual. -/
theorem connectionFunctional_injective
    (hκi : Function.Injective (LinearMap.BilinForm.baseChange S⸨X⸩ κ)) :
    Function.Injective (connectionFunctional (S := S) hκ hκs) := by
  refine fun A B h ↦ hκi (LinearMap.ext_one_tmul fun x ↦ HahnSeries.ext (funext fun j ↦ ?_))
  -- The coefficients of `κ(A, x)` are values of the functional of `A`.
  simpa only [connectionFunctional_ofProd_single_tmul, sub_sub_cancel] using
    DFunLike.congr_fun h (ofProd cκ (HahnSeries.single (-1 - j) 1 ⊗ₜ x, 0))

/-- **Connections are the functionals of level one**, over a commutative `k`-algebra `S`. If the
`S((t))`-bilinear extension of `κ` identifies `S((t)) ⊗ L` with its dual, then the connections
`d + A dt` over `S` correspond to the linear maps of level one from the central extension to `S`
which are continuous for the discrete topology on `S`. The form `κ` need not identify `L` with its
dual, as for `κ(x, y) = 2 x y` on `L = k = ℤ` and `S = ℚ`. -/
theorem connectionFunctional_bijective [DiscreteTopology S]
    (hκb : Function.Bijective (LinearMap.BilinForm.baseChange S⸨X⸩ κ)) :
    Function.Bijective fun A : S⸨X⸩ ⊗[k] L ↦
      (⟨connectionFunctional hκ hκs A, connectionFunctional_centralElement hκ hκs A⟩ :
        {ℓ : ĝ →L[k] S // ℓ (centralElement cκ) = 1}) := by
  refine ⟨fun A B h ↦ connectionFunctional_injective hκ hκs hκb.1 (Subtype.ext_iff.1 h),
    fun ⟨ℓ, hℓ⟩ ↦ ?_⟩
  -- The values of `ℓ` at the modes of `x` are the coefficients of a Laurent series.
  obtain ⟨N, -, hN⟩ := (CurrentAlgebra.hasBasis_nhds_zero k L).mem_iff.1
    ((ℓ.comp (inl cκ)).continuous.continuousAt.preimage_mem_nhds (t := {0})
      (by rw [map_zero]; exact (isOpen_discrete _).mem_nhds rfl))
  have hg (x : L) : BddBelow (Function.support fun j : ℤ ↦
      ℓ.comp (inl cκ) (HahnSeries.single (-1 - j) 1 ⊗ₜ x)) := by
    refine ⟨-1 - N, fun j hj ↦ ?_⟩
    by_contra! hlt
    exact hj (hN (single_tmul_mem_orderSubmodule k L (by omega) 1 _))
  let g : L →ₗ[k] S⸨X⸩ :=
    { toFun x := .ofSuppBddBelow _ (hg x)
      map_add' x y := by ext; simp only [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_add,
        TensorProduct.tmul_add, map_add]
      map_smul' r x := by ext; simp }
  obtain ⟨A, hA⟩ := hκb.2 (g.liftBaseChange S⸨X⸩)
  have h : (connectionFunctional hκ hκs A).comp (inl cκ) = ℓ.comp (inl cκ) :=
    ContinuousLinearMap.coe_injective (linearMap_ext_of_continuous Submodule.span_univ
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) fun m x _ ↦ by
        simp [relativeResidueProductPairing_single_tmul_right, hA, g])
  exact ⟨A, Subtype.ext (continuousLinearMap_ext cκ h (by simp [hℓ]))⟩

/-- **Connections are the functionals of level one**, over every commutative `k`-algebra `S`, if `L`
is finitely generated and projective and `κ` identifies it with its dual. -/
theorem connectionFunctional_bijective_of_bijective [Module.Finite k L] [Module.Projective k L]
    [DiscreteTopology S] (hκb : Function.Bijective κ) :
    Function.Bijective fun A : S⸨X⸩ ⊗[k] L ↦
      (⟨connectionFunctional hκ hκs A, connectionFunctional_centralElement hκ hκs A⟩ :
        {ℓ : ĝ →L[k] S // ℓ (centralElement cκ) = 1}) :=
  connectionFunctional_bijective hκ hκs <| by
    rw [LinearMap.BilinForm.baseChange_eq_baseChangePairing]
    exact LinearMap.bijective_baseChangePairing S⸨X⸩ κ hκb

section Equiv

variable [DiscreteTopology S]
  (hκb : Function.Bijective (LinearMap.BilinForm.baseChange S⸨X⸩ κ))

/-- **Connections are the functionals of level one**, over a commutative `k`-algebra `S` such that
the `S((t))`-bilinear extension of `κ` identifies `S((t)) ⊗ L` with its dual: the identification of
the connections `d + A dt` over `S` with the linear maps of level one from the central extension to
`S` which are continuous for the discrete topology on `S`. If `L` is finitely generated and projective
and `κ` identifies it with its dual, the hypothesis holds for every `S`, by
`LinearMap.bijective_baseChangePairing`. -/
def connectionFunctionalEquiv : S⸨X⸩ ⊗[k] L ≃ {ℓ : ĝ →L[k] S // ℓ (centralElement cκ) = 1} :=
  .ofBijective _ (connectionFunctional_bijective hκ hκs hκb)

/-- The identification sends a connection to its functional. -/
@[simp]
theorem coe_connectionFunctionalEquiv_apply (A : S⸨X⸩ ⊗[k] L) :
    (connectionFunctionalEquiv hκ hκs hκb A : ĝ →L[k] S) = connectionFunctional hκ hκs A :=
  (rfl)

/-- The connection of a functional of level one represents it. -/
@[simp]
theorem connectionFunctional_connectionFunctionalEquiv_symm
    (ℓ : {ℓ : ĝ →L[k] S // ℓ (centralElement cκ) = 1}) :
    connectionFunctional hκ hκs ((connectionFunctionalEquiv hκ hκs hκb).symm ℓ) = ℓ := by
  rw [← coe_connectionFunctionalEquiv_apply hκ hκs hκb, Equiv.apply_symm_apply]

/-- The connection representing the functional of `d + A dt` is `d + A dt`. -/
@[simp]
theorem connectionFunctionalEquiv_symm_mk_connectionFunctional (A : S⸨X⸩ ⊗[k] L)
    (h : connectionFunctional hκ hκs A (centralElement cκ) = 1) :
    (connectionFunctionalEquiv hκ hκs hκb).symm ⟨connectionFunctional hκ hκs A, h⟩ = A :=
  (connectionFunctionalEquiv hκ hκs hκb).symm_apply_eq.2 (Subtype.ext (by simp))

/-- **The connection of a functional of level one** `ℓ` is the `d + A dt` for which the coefficient
of order `n` of `κ(A, x)` is the value of `ℓ` at the mode `t^(-1-n) ⊗ x`. -/
@[simp]
theorem coeff_baseChange_connectionFunctionalEquiv_symm
    (ℓ : {ℓ : ĝ →L[k] S // ℓ (centralElement cκ) = 1}) (n : ℤ) (x : L) :
    (LinearMap.BilinForm.baseChange S⸨X⸩ κ ((connectionFunctionalEquiv hκ hκs hκb).symm ℓ)
      (1 ⊗ₜ x)).coeff n = ℓ.val (ofProd cκ (HahnSeries.single (-1 - n) 1 ⊗ₜ x, 0)) := by
  conv_rhs => rw [← connectionFunctional_connectionFunctionalEquiv_symm hκ hκs hκb ℓ,
    connectionFunctional_ofProd_single_tmul, sub_sub_cancel]

end Equiv

end TauCeti.CurrentAlgebra
