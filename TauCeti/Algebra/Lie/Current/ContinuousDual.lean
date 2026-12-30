/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.ResidueCocycle
public import TauCeti.Algebra.Lie.Current.Topology
public import TauCeti.RingTheory.HahnSeries.TensorProduct
public import TauCeti.RingTheory.LaurentSeries.ContinuousDual.HahnModule
import TauCeti.Algebra.Lie.Current.ContinuousCohomology
import TauCeti.Algebra.Lie.Current.HahnModule
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The continuous dual of the formal currents

Let `V` be a module over a commutative ring `R`, let `Φ` be a bilinear form on `V`, and let `S` be a
commutative `R`-algebra, for instance `R` itself. A current `A ∈ S⸨X⸩ ⊗[R] V` over `S` defines the
`S`-valued linear functional

`u ↦ Res Φ(A, u) dt`

on the currents `V((t)) = R⸨X⸩ ⊗[R] V` over `R`, for the `S⸨X⸩`-bilinear extension of `Φ`. It is
continuous for the order topology and any topology on `S`, being locally constant
(`TauCeti.CurrentAlgebra.residueFunctional`). If the extension of `Φ` identifies `S⸨X⸩ ⊗[R] V` with
its dual and `S` is discrete, then every continuous linear map to `S` has this form for exactly one
`A` (`TauCeti.CurrentAlgebra.residueFunctionalEquiv`). The topology of `S` matters here: for
`V = R = S` the ring of `p`-adic integers with its `p`-adic topology, the functional
`∑ aₙ tⁿ ↦ ∑_(n ≥ 0) pⁿ aₙ` is continuous and is not of this form.

For `S = R` the extension of `Φ` identifies `R⸨X⸩ ⊗[R] V` with its dual if `V` is finitely presented
and `Φ` identifies `V` with its dual (`TauCeti.CurrentAlgebra.bijective_baseChange_of_bijective`),
so that then the currents are their own continuous dual. For finitely generated projective `V` this
holds over every `S`, by `LinearMap.bijective_baseChangePairing`.

For `S = R` the functional of `A` is also given by the duality `HahnModule.residueDual` between
`V((t))` and `V*((t))`: the two are compared in
`TauCeti.CurrentAlgebra.residueDual_tensorProductToHahnModule_baseChange`, which needs no
hypothesis on `Φ`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §8.3.2.
-/

public section

noncomputable section

open Module
open scoped TensorProduct LaurentSeries

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-! ### Perfect forms on the currents -/

section BaseChange

variable {Φ : LinearMap.BilinForm R V}

/-- The `R⸨X⸩`-bilinear extension of a form is injective as a map to the dual if the form is and the
currents are separated, for instance if `V` is projective. -/
theorem injective_baseChange_of_injective [T0Space (currentAlgebra R V)]
    (hΦ : Function.Injective Φ) :
    Function.Injective (LinearMap.BilinForm.baseChange R⸨X⸩ Φ) := by
  refine (injective_iff_map_eq_zero _).2 fun A hA ↦
    (isInducing_tensorProductToHahnModule R V).injective ?_
  ext n
  refine hΦ (LinearMap.ext fun x ↦ ?_)
  simpa [hA] using (coeff_baseChange_one_tmul R V Φ A x n).symm

/-- If `V` is finitely presented and `Φ` identifies it with its dual, then the `R⸨X⸩`-bilinear
extension of `Φ` identifies the currents `R⸨X⸩ ⊗[R] V` with their dual over `R⸨X⸩`. -/
theorem bijective_baseChange_of_bijective [Module.FinitePresentation R V]
    (hΦ : Function.Bijective Φ) :
    Function.Bijective (LinearMap.BilinForm.baseChange R⸨X⸩ Φ) := by
  have : T0Space (currentAlgebra R V) := (Topology.IsEmbedding.mk
    (isInducing_tensorProductToHahnModule R V)
    _root_.HahnModule.tensorProductToHahnModule_bijective.1).t0Space
  refine ⟨injective_baseChange_of_injective hΦ.1, fun g ↦ ?_⟩
  -- The coefficients of `x ↦ g (1 ⊗ x)` are elements of the dual, hence given by elements of `V`.
  let e := LinearEquiv.ofBijective Φ hΦ
  let c (n : ℤ) : Dual R V :=
    HahnSeries.coeff.linearMap n ∘ₗ g.restrictScalars R ∘ₗ TensorProduct.mk R R⸨X⸩ V 1
  have hc : BddBelow (Function.support fun n ↦ e.symm (c n)) := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := V)
    obtain ⟨N, hN⟩ := (s.finite_toSet.image fun v ↦ (g (1 ⊗ₜ v)).order).bddBelow
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra! hlt
    refine hn ((map_eq_zero_iff _ e.symm.injective).2 (LinearMap.ext_on hs fun v hv ↦ ?_))
    exact HahnSeries.coeff_eq_zero_of_lt_order (hlt.trans_le (hN ⟨v, hv, rfl⟩))
  obtain ⟨A, hA⟩ := _root_.HahnModule.tensorProductToHahnModule_surjective
    (_root_.HahnModule.of R (.ofSuppBddBelow _ hc))
  refine ⟨A, LinearMap.ext_one_tmul fun x ↦ HahnSeries.ext (funext fun n ↦ ?_)⟩
  have h : coeff R V n A = e.symm (c n) := by
    rw [← _root_.HahnModule.coeff_tensorProductToHahnModule, hA, Equiv.symm_apply_apply,
      HahnSeries.coeff_ofSuppBddBelow]
  rw [coeff_baseChange_one_tmul, h]
  exact LinearMap.congr_fun (e.apply_symm_apply (c n)) x

end BaseChange

/-! ### The functional of a current -/

section Functional

-- These make the continuous functionals an `S`-module; joint continuity of the multiplication of
-- `S` is not needed.
variable (Φ : LinearMap.BilinForm R V) (S : Type*) [CommRing S] [Algebra R S] [TopologicalSpace S]
  [ContinuousAdd S] [ContinuousConstSMul S S]

/-- The continuous linear functional `u ↦ Res Φ(A, u) dt` on the formal currents over `R` defined by
a current `A` over a commutative `R`-algebra `S`, with values in `S`. -/
def residueFunctional : S⸨X⸩ ⊗[R] V →ₗ[S] (currentAlgebra R V →L[R] S) where
  toFun A := ⟨relativeResidueProductPairing Φ S A,
    (isLocallyConstant_relativeResidueProductPairing Φ A).continuous⟩
  map_add' A B := by ext; simp
  map_smul' r A := by ext; simp

variable {S} in
/-- The value of the functional of `A` at `u` is the residue product pairing `Res Φ(A, u) dt`. -/
@[simp]
theorem residueFunctional_apply (A : S⸨X⸩ ⊗[R] V) (u : currentAlgebra R V) :
    residueFunctional Φ S A u = relativeResidueProductPairing Φ S A u :=
  (rfl)

variable {Φ S} in
/-- A current over `S` is determined by its functional if the `S⸨X⸩`-bilinear extension of the form
is injective as a map to the dual. -/
theorem residueFunctional_injective
    (hΦ : Function.Injective (LinearMap.BilinForm.baseChange S⸨X⸩ Φ)) :
    Function.Injective (residueFunctional Φ S) := by
  refine fun A B h ↦ hΦ (LinearMap.ext_one_tmul fun x ↦ HahnSeries.ext (funext fun j ↦ ?_))
  -- The coefficients of `Φ(A, x)` are the values at the modes of `x`.
  simpa [relativeResidueProductPairing_single_tmul_right] using
    DFunLike.congr_fun h (HahnSeries.single (-1 - j) 1 ⊗ₜ x)

end Functional

/-- **The residue product pairing and the duality of `V((t))` with `V*((t))`.** The pairing
`Res Φ(A, u) dt` of two currents is the contraction-residue pairing of the series `Φ(A, ·)`, with
coefficients in the dual module, with `u`. -/
theorem residueDual_tensorProductToHahnModule_baseChange (Φ : LinearMap.BilinForm R V)
    [TopologicalSpace R] [DiscreteTopology R] (A u : currentAlgebra R V) :
    HahnModule.residueDual (_root_.HahnModule.tensorProductToHahnModule ℤ R (Dual R V)
      (LinearMap.baseChange R⸨X⸩ Φ A)) (_root_.HahnModule.tensorProductToHahnModule ℤ R V u) =
      residueProductPairing R V Φ A u := by
  induction A using TensorProduct.inductionOn with
  | add A B hA hB => simp [hA, hB]
  | tmul f v =>
    induction u using TensorProduct.inductionOn with
    | add u w hu hw => simp_all
    | tmul g w =>
      simp [LaurentSeries.residueDual_smul_single_zero_smul_single_zero,
        LaurentSeries.residueProductPairing_apply]

/-! ### The continuous dual -/

section Dual

variable {Φ : LinearMap.BilinForm R V} {S : Type*} [CommRing S] [Algebra R S] [TopologicalSpace S]
  [DiscreteTopology S] (hΦ : Function.Bijective (LinearMap.BilinForm.baseChange S⸨X⸩ Φ))

include hΦ in
/-- If the `S⸨X⸩`-bilinear extension of `Φ` identifies `S⸨X⸩ ⊗[R] V` with its dual, then every
continuous linear map from the currents over `R` to `S`, for the discrete topology on `S`, is
`u ↦ Res Φ(A, u) dt` for exactly one current `A` over `S`. -/
theorem residueFunctional_bijective : Function.Bijective (residueFunctional Φ S) := by
  refine ⟨residueFunctional_injective hΦ.1, fun ℓ ↦ ?_⟩
  -- The values of `ℓ` at the modes of `x` are the coefficients of a Laurent series.
  obtain ⟨N, -, hN⟩ := (hasBasis_nhds_zero R V).mem_iff.1
    (ℓ.continuous.continuousAt.preimage_mem_nhds (t := {0})
      (by rw [map_zero]; exact (isOpen_discrete _).mem_nhds rfl))
  have hg (x : V) : BddBelow (Function.support fun j : ℤ ↦
      ℓ (HahnSeries.single (-1 - j) 1 ⊗ₜ x)) := by
    refine ⟨-1 - N, fun j hj ↦ ?_⟩
    by_contra! hlt
    exact hj (hN (single_tmul_mem_orderSubmodule R V (by omega) 1 _))
  let g : V →ₗ[R] S⸨X⸩ :=
    { toFun x := .ofSuppBddBelow _ (hg x)
      map_add' x y := by ext; simp only [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_add,
        TensorProduct.tmul_add, map_add]
      map_smul' r x := by ext; simp }
  obtain ⟨A, hA⟩ := hΦ.2 (g.liftBaseChange S⸨X⸩)
  exact ⟨A, ContinuousLinearMap.coe_injective (linearMap_ext_of_continuous Submodule.span_univ
    (residueFunctional Φ S A).continuous ℓ.continuous fun m x _ ↦ by
      simp [relativeResidueProductPairing_single_tmul_right, hA, g])⟩

/-- **The continuous dual of the currents.** If the `S⸨X⸩`-bilinear extension of `Φ` identifies
`S⸨X⸩ ⊗[R] V` with its dual and `S` is discrete, then `A ↦ (u ↦ Res Φ(A, u) dt)` identifies the
currents over `S` with the continuous linear maps from the currents over `R` to `S`. For `S = R` the
hypothesis holds if `V` is finitely presented and `Φ` identifies it with its dual, by
`TauCeti.CurrentAlgebra.bijective_baseChange_of_bijective`. -/
def residueFunctionalEquiv : S⸨X⸩ ⊗[R] V ≃ₗ[S] (currentAlgebra R V →L[R] S) :=
  LinearEquiv.ofBijective _ (residueFunctional_bijective hΦ)

/-- The identification of the currents with the continuous functionals sends `A` to its
functional. -/
@[simp]
theorem residueFunctionalEquiv_apply (A : S⸨X⸩ ⊗[R] V) :
    residueFunctionalEquiv hΦ A = residueFunctional Φ S A :=
  (rfl)

/-- The current representing a continuous functional represents it. -/
@[simp]
theorem residueFunctional_residueFunctionalEquiv_symm (ℓ : currentAlgebra R V →L[R] S) :
    residueFunctional Φ S ((residueFunctionalEquiv hΦ).symm ℓ) = ℓ :=
  (residueFunctionalEquiv hΦ).apply_symm_apply ℓ

/-- The current representing the functional of `A` is `A`. -/
@[simp]
theorem residueFunctionalEquiv_symm_residueFunctional (A : S⸨X⸩ ⊗[R] V) :
    (residueFunctionalEquiv hΦ).symm (residueFunctional Φ S A) = A :=
  (residueFunctionalEquiv hΦ).symm_apply_apply A

/-- **The current representing a continuous functional** `ℓ` is the `A` for which the coefficient of
order `n` of `Φ(A, x)` is the value of `ℓ` at the mode `t^(-1-n) ⊗ x`. -/
@[simp]
theorem coeff_baseChange_residueFunctionalEquiv_symm (ℓ : currentAlgebra R V →L[R] S) (n : ℤ)
    (x : V) :
    (LinearMap.BilinForm.baseChange S⸨X⸩ Φ ((residueFunctionalEquiv hΦ).symm ℓ)
      (1 ⊗ₜ x)).coeff n = ℓ (HahnSeries.single (-1 - n) 1 ⊗ₜ x) := by
  conv_rhs => rw [← residueFunctional_residueFunctionalEquiv_symm hΦ ℓ, residueFunctional_apply,
    relativeResidueProductPairing_single_tmul_right, map_one, one_mul, sub_sub_cancel]

end Dual

end TauCeti.CurrentAlgebra
