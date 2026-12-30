/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.HahnModule
public import TauCeti.Algebra.Lie.Current.ResidueCocycle
public import TauCeti.RingTheory.LaurentSeries.ContinuousDual.HahnModule
import TauCeti.Algebra.Lie.Current.PairingTopology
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

For `S = R` the extension of `Φ` identifies `R⸨X⸩ ⊗[R] V` with its dual if `V` is finitely
generated, the currents are separated and `Φ` identifies `V` with its dual
(`TauCeti.CurrentAlgebra.bijective_baseChange_of_bijective`), so that then the currents are their
own continuous dual. The currents are separated for instance if `V` is finitely presented. For
finitely generated projective `V` this holds over every `S`, by
`LinearMap.bijective_baseChangePairing`, and for symmetric `Φ` it is enough that `V` is projective,
by `LinearMap.BilinForm.IsSymm.bijective_baseChange`.

There is also the duality `HahnModule.residueDual` between the Laurent series with coefficients in
`V` and those with coefficients in `V*`, the elements of `HahnModule ℤ R V` and
`HahnModule ℤ R (Dual R V)`. The map `HahnModule.tensorProductToHahnModule` from the currents to
such series is bijective if `V` is finitely presented, but in general it is neither injective nor
surjective. For `S = R` the pairing `Res Φ(A, u) dt` is the pullback of that duality along the two
maps from currents, with coefficients in `V*` and in `V`, to series: it is the value of the duality
at the images of `Φ(A, ·)` and `u`
(`TauCeti.CurrentAlgebra.residueDual_tensorProductToHahnModule_baseChange`). This needs no
hypothesis on `Φ` or `V`.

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
currents are separated, for instance if `V` is projective or finitely presented. -/
theorem injective_baseChange_of_injective [T0Space (currentAlgebra R V)]
    (hΦ : Function.Injective Φ) :
    Function.Injective (LinearMap.BilinForm.baseChange R⸨X⸩ Φ) := by
  refine (injective_iff_map_eq_zero _).2 fun A hA ↦
    (isInducing_tensorProductToHahnModule R V).injective ?_
  ext n
  refine hΦ (LinearMap.ext fun x ↦ ?_)
  simpa [hA] using (coeff_baseChange_one_tmul R V Φ A x n).symm

/-- If `V` is finitely generated, its currents are separated and `Φ` identifies `V` with its dual,
then the `R⸨X⸩`-bilinear extension of `Φ` identifies the currents `R⸨X⸩ ⊗[R] V` with their dual over
`R⸨X⸩`. The currents are separated if `V` is finitely presented, so then no separate hypothesis is
needed. -/
theorem bijective_baseChange_of_bijective [Module.Finite R V] [T0Space (currentAlgebra R V)]
    (hΦ : Function.Bijective Φ) :
    Function.Bijective (LinearMap.BilinForm.baseChange R⸨X⸩ Φ) := by
  refine ⟨injective_baseChange_of_injective hΦ.1, fun g ↦ ?_⟩
  -- The coefficients of `x ↦ g (1 ⊗ x)` are elements of the dual, hence given by elements of `V`.
  let e := LinearEquiv.ofBijective Φ hΦ
  let c (n : ℤ) : Dual R V :=
    HahnSeries.coeff.linearMap n ∘ₗ g.restrictScalars R ∘ₗ TensorProduct.mk R R⸨X⸩ V 1
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := V)
  obtain ⟨N, hN⟩ := (s.finite_toSet.image fun v ↦ (g (1 ⊗ₜ v)).order).bddBelow
  obtain ⟨A, hA⟩ := exists_forall_coeff_eq R V (fun n ↦ e.symm (c n)) (a := N) fun n hn ↦
    (map_eq_zero_iff _ e.symm.injective).2 <| LinearMap.ext_on hs fun v hv ↦ by
      simpa [c] using HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_le (hN ⟨v, hv, rfl⟩))
  refine ⟨A, LinearMap.ext_one_tmul fun x ↦ HahnSeries.ext (funext fun n ↦ ?_)⟩
  rw [coeff_baseChange_one_tmul, hA, LinearEquiv.apply_ofBijective_symm_apply]
  simp [c]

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

/-- **The residue product pairing and the duality of Laurent series with coefficients in `V` and
`V*`.** The pairing `Res Φ(A, u) dt` of two currents is the contraction-residue pairing
`HahnModule.residueDual` of two series: the image of the current `Φ(A, ·)` with coefficients in the
dual module `V*`, and the image of `u`, under the maps from currents to Laurent series with
coefficients in these modules. -/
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
`TauCeti.CurrentAlgebra.bijective_baseChange_of_bijective`. For every `S` it holds if `V` is
projective and `Φ` is symmetric and identifies it with its dual, by
`LinearMap.BilinForm.IsSymm.bijective_baseChange`. -/
def residueFunctionalEquiv : S⸨X⸩ ⊗[R] V ≃ₗ[S] (currentAlgebra R V →L[R] S) :=
  LinearEquiv.ofBijective _ (residueFunctional_bijective hΦ)

/-- The identification of the currents with the continuous functionals sends `A` to its
functional. -/
@[simp]
theorem residueFunctionalEquiv_apply (A : S⸨X⸩ ⊗[R] V) :
    residueFunctionalEquiv hΦ A = residueFunctional Φ S A := by
  rw [residueFunctionalEquiv, LinearEquiv.ofBijective_apply]

/-- The current representing a continuous functional represents it. -/
@[simp]
theorem residueFunctional_residueFunctionalEquiv_symm (ℓ : currentAlgebra R V →L[R] S) :
    residueFunctional Φ S ((residueFunctionalEquiv hΦ).symm ℓ) = ℓ := by
  rw [← residueFunctionalEquiv_apply hΦ, LinearEquiv.apply_symm_apply]

/-- The current representing the functional of `A` is `A`. -/
@[simp]
theorem residueFunctionalEquiv_symm_residueFunctional (A : S⸨X⸩ ⊗[R] V) :
    (residueFunctionalEquiv hΦ).symm (residueFunctional Φ S A) = A := by
  rw [← residueFunctionalEquiv_apply hΦ, LinearEquiv.symm_apply_apply]

/-- **The current representing a continuous functional** `ℓ` is the `A` for which the coefficient of
order `n` of `Φ(A, x)` is the value of `ℓ` at the mode `t^(-1-n) ⊗ x`. -/
@[simp]
theorem coeff_baseChange_residueFunctionalEquiv_symm (ℓ : currentAlgebra R V →L[R] S) (n : ℤ)
    (x : V) :
    (LinearMap.BilinForm.baseChange S⸨X⸩ Φ ((residueFunctionalEquiv hΦ).symm ℓ)
      (1 ⊗ₜ x)).coeff n = ℓ (HahnSeries.single (-1 - n) 1 ⊗ₜ x) := by
  have h := relativeResidueProductPairing_single_tmul_right Φ ((residueFunctionalEquiv hΦ).symm ℓ)
    (-1 - n) 1 x
  rw [← residueFunctional_apply, residueFunctional_residueFunctionalEquiv_symm] at h
  simpa using h.symm

end Dual

end TauCeti.CurrentAlgebra
