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
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# The continuous dual of the formal currents

Let `V` be a finitely presented module over a commutative ring `R`, for instance a finitely
generated projective one, and let `Φ` be a bilinear form on `V`. A formal current
`A ∈ V((t)) = R⸨X⸩ ⊗[R] V` defines the linear functional

`u ↦ Res Φ(A, u) dt`

on the currents, which is continuous for the order topology and any topology on `R`, being locally
constant (`TauCeti.CurrentAlgebra.residueFunctional`). If `Φ` identifies `V` with its dual
and `R` is discrete, then every continuous functional has this form for exactly one `A`
(`TauCeti.CurrentAlgebra.residueFunctionalEquiv`), so that the currents are their own continuous
dual. The topology of `R` matters here: for `V = R` the ring of `p`-adic integers with its `p`-adic
topology, the functional `∑ aₙ tⁿ ↦ ∑_(n ≥ 0) pⁿ aₙ` is continuous and is not of this form.

The currents `A ∈ S⸨X⸩ ⊗[R] V` over a commutative `R`-algebra `S` define in the same way `S`-valued
functionals on the currents over `R`. If the `S⸨X⸩`-bilinear extension of `Φ` identifies
`S⸨X⸩ ⊗[R] V` with its dual, then every continuous linear map to the discrete module `S` has this
form for exactly one `A`
(`TauCeti.CurrentAlgebra.existsUnique_relativeResidueProductPairing_eq`). Here `V` need not be
finitely presented and `R` needs no topology.

The self-duality of the currents over `R` is the form on currents of the duality
`HahnModule.residueDualEquiv` between `V((t))` and `V*((t))`. The two are compared in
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

/-! ### Functionals with values in an algebra -/

section Relative

variable {S : Type*} [CommRing S] [Algebra R S] {Φ : LinearMap.BilinForm R V}

/-- A current `A` over a commutative `R`-algebra `S` is determined by the values `Res Φ(A, u) dt` at
the currents `u` over `R` if the `S⸨X⸩`-bilinear extension of `Φ` is injective as a map to the
dual. -/
theorem relativeResidueProductPairing_injective
    (hΦ : Function.Injective (LinearMap.BilinForm.baseChange S⸨X⸩ Φ)) :
    Function.Injective (relativeResidueProductPairing Φ S) := by
  refine fun A B h ↦ hΦ (LinearMap.ext_one_tmul fun x ↦ HahnSeries.ext (funext fun j ↦ ?_))
  -- The coefficients of `Φ(A, x)` are the values at the modes of `x`.
  simpa [relativeResidueProductPairing_single_tmul_right] using
    LinearMap.congr_fun h (HahnSeries.single (-1 - j) 1 ⊗ₜ x)

/-- **The continuous functionals with values in an algebra.** If the `S⸨X⸩`-bilinear extension of
`Φ` identifies `S⸨X⸩ ⊗[R] V` with its dual, then every continuous linear map from the currents over
`R` to `S`, for the discrete topology on `S`, is `u ↦ Res Φ(A, u) dt` for exactly one current `A`
over `S`. -/
theorem existsUnique_relativeResidueProductPairing_eq [TopologicalSpace S] [DiscreteTopology S]
    (hΦ : Function.Bijective (LinearMap.BilinForm.baseChange S⸨X⸩ Φ))
    (ℓ : currentAlgebra R V →L[R] S) :
    ∃! A, relativeResidueProductPairing Φ S A = ℓ := by
  refine existsUnique_of_exists_of_unique ?_ fun A B hA hB ↦
    relativeResidueProductPairing_injective hΦ.1 (hA.trans hB.symm)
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
  exact ⟨A, linearMap_ext_of_continuous Submodule.span_univ
    (isLocallyConstant_relativeResidueProductPairing Φ A).continuous ℓ.continuous fun m x _ ↦ by
      simp [relativeResidueProductPairing_single_tmul_right, hA, g]⟩

end Relative

/-! ### The continuous dual -/

variable (Φ : LinearMap.BilinForm R V) [TopologicalSpace R]

section Functional

-- These make the continuous functionals an `R`-module; joint continuity of the multiplication of
-- `R` is not needed.
variable [ContinuousAdd R] [ContinuousConstSMul R R]

/-- The continuous linear functional `u ↦ Res Φ(A, u) dt` on the formal currents defined by a
current `A`. -/
def residueFunctional :
    currentAlgebra R V →ₗ[R] (currentAlgebra R V →L[R] R) where
  toFun A := ⟨residueProductPairing R V Φ A,
    (isLocallyConstant_residueProductPairing R V Φ A).continuous⟩
  map_add' A B := by ext; simp
  map_smul' r A := by ext; simp

/-- The value of the functional of `A` at `u` is the residue product pairing `Res Φ(A, u) dt`. -/
@[simp]
theorem residueFunctional_apply (A u : currentAlgebra R V) :
    residueFunctional Φ A u = residueProductPairing R V Φ A u :=
  (rfl)

variable {Φ} in
/-- A current is determined by its functional if the form is injective as a map to the dual and the
currents are separated, for instance if `V` is projective. -/
theorem residueFunctional_injective [T0Space (currentAlgebra R V)]
    (hΦ : Function.Injective Φ) : Function.Injective (residueFunctional Φ) := by
  refine (injective_iff_map_eq_zero _).2 fun A hA ↦
    (isInducing_tensorProductToHahnModule R V).injective ?_
  ext n
  refine hΦ (LinearMap.ext fun x ↦ ?_)
  simpa [residueProductPairing_single_tmul_right] using
    DFunLike.congr_fun hA (HahnSeries.single (-1 - n) 1 ⊗ₜ x)

end Functional

variable [DiscreteTopology R]

/-- **The residue product pairing and the duality of `V((t))` with `V*((t))`.** The pairing
`Res Φ(A, u) dt` of two currents is the contraction-residue pairing of the series `Φ(A, ·)`, with
coefficients in the dual module, with `u`. -/
theorem residueDual_tensorProductToHahnModule_baseChange (A u : currentAlgebra R V) :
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

variable [Module.FinitePresentation R V] {Φ}

/-- If `V` is finitely presented and `Φ` identifies it with its dual, then every continuous
functional on the formal currents, for the discrete topology on `R`, is `u ↦ Res Φ(A, u) dt` for
exactly one current `A`. -/
theorem residueFunctional_bijective (hΦ : Function.Bijective Φ) :
    Function.Bijective (residueFunctional Φ) := by
  have : Module.FinitePresentation R (Dual R V) := .of_equiv (LinearEquiv.ofBijective Φ hΦ)
  have hb : Function.Bijective (LinearMap.baseChange R⸨X⸩ Φ) := by
    have hΦ' : (LinearEquiv.ofBijective Φ hΦ : V →ₗ[R] Dual R V) = Φ := by ext; simp
    rw [← hΦ', ← LinearEquiv.coe_baseChange]
    exact ((LinearEquiv.ofBijective Φ hΦ).baseChange R R⸨X⸩ _ _).bijective
  let e := (hahnModuleEquiv R V).restrictScalars' R
  have h : ⇑(residueFunctional Φ) = (e.symm.arrowCongrEquiv (.refl R R)) ∘
      HahnModule.residueDualEquiv R V ∘ hahnModuleEquiv R (Dual R V) ∘
        LinearMap.baseChange R⸨X⸩ Φ := by
    ext A u
    simpa [e] using (residueDual_tensorProductToHahnModule_baseChange Φ A u).symm
  rw [h]
  exact (Equiv.bijective _).comp ((LinearEquiv.bijective _).comp
    ((hahnModuleEquiv R _).bijective.comp hb))

/-- **The currents are their own continuous dual.** If `V` is finitely presented, `Φ` identifies it
with its dual and `R` is discrete, then `A ↦ (u ↦ Res Φ(A, u) dt)` identifies the formal currents
with the continuous linear functionals on them. -/
def residueFunctionalEquiv (hΦ : Function.Bijective Φ) :
    currentAlgebra R V ≃ₗ[R] (currentAlgebra R V →L[R] R) :=
  LinearEquiv.ofBijective _ (residueFunctional_bijective hΦ)

/-- The identification of the currents with their continuous dual sends `A` to its functional. -/
@[simp]
theorem residueFunctionalEquiv_apply (hΦ : Function.Bijective Φ) (A : currentAlgebra R V) :
    residueFunctionalEquiv hΦ A = residueFunctional Φ A :=
  (rfl)

/-- The current representing a continuous functional represents it. -/
@[simp]
theorem residueFunctional_residueFunctionalEquiv_symm (hΦ : Function.Bijective Φ)
    (ℓ : currentAlgebra R V →L[R] R) :
    residueFunctional Φ ((residueFunctionalEquiv hΦ).symm ℓ) = ℓ :=
  (residueFunctionalEquiv hΦ).apply_symm_apply ℓ

/-- **The coefficients of the current representing a continuous functional.** The form pairs the
coefficient of `t ^ n` with `x` to the value of the functional at `t ^ (-1 - n) ⊗ x`. -/
@[simp]
theorem coeff_residueFunctionalEquiv_symm (hΦ : Function.Bijective Φ)
    (ℓ : currentAlgebra R V →L[R] R) (n : ℤ) (x : V) :
    Φ (coeff R V n ((residueFunctionalEquiv hΦ).symm ℓ)) x =
      ℓ (HahnSeries.single (-1 - n) 1 ⊗ₜ x) := by
  conv_rhs => rw [← residueFunctional_residueFunctionalEquiv_symm hΦ ℓ, residueFunctional_apply,
    residueProductPairing_single_tmul_right]
  simp

/-- The current representing the functional of `A` is `A`. -/
@[simp]
theorem residueFunctionalEquiv_symm_residueFunctional (hΦ : Function.Bijective Φ)
    (A : currentAlgebra R V) :
    (residueFunctionalEquiv hΦ).symm (residueFunctional Φ A) = A :=
  (residueFunctionalEquiv hΦ).symm_apply_apply A

end TauCeti.CurrentAlgebra
