/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.TwoWeylCocharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Dual
import TauCeti.Algebra.Module.LinearMap.End

/-!
# The oper condition on the trivial torsor

Let `G = Spec H` be an affine group scheme over a commutative ring `R`, let
`π : H →ₐc[R] R[Multiplicative M]` present a homomorphism `T → G` from the split torus with
character lattice `M`, and let `P` be a root datum on `M` with a base `b`. The dynamic parabolic
subgroup `P_G(2ρ^∨)` of the cocharacter `2ρ^∨` has as Lie algebra `𝔟` the sum of the `T`-weight
spaces of the characters pairing nonnegatively with `2ρ^∨`. When every nontrivial adjoint weight of
`T` is a root of `P`, this is `𝔟 = 𝔤_0 ⊕ ⊕_{α > 0} 𝔤_α`, see
`BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_twoWeylCocharacter_toSubmodule`.

Fix a generator `fᵢ` of the weight space `𝔤_{-αᵢ}` for every simple root `αᵢ`. A connection on the
trivial `G`-torsor over an `R`-algebra `B` with a derivation is `D + A` with `A ∈ 𝔤 ⊗ B`, and with
the constant reduction to `P_G(2ρ^∨)` it is called an **oper** here, relative to `π`, `P` and `b`,
when

```text
A = ∑ᵢ ψᵢ fᵢ + v,   ψᵢ ∈ Bˣ,   v ∈ 𝔟 ⊗ B.
```

The condition does not mention the derivation of `B`, so it is stated here for the tangent vector
`A` alone. The family `ψ : b.support → B` in a decomposition `A = ∑ᵢ ψᵢ fᵢ + v` is called the
_symbol_ of `A` here. It is uniquely determined by `A`, over an arbitrary coefficient algebra
`B`, so that `A` is an oper exactly when its symbol consists of units.

## Comparison with opers for a Borel subgroup

Let `G` be split reductive, let `T → G` be the inclusion of a split maximal torus, and let `P` be
the root datum of `(G, T)`. Then `𝔤_0` is the Lie algebra of `T`, the group `P_G(2ρ^∨)` is the Borel
subgroup containing `T` whose roots are the positive ones for `b`, and the condition above is the
usual oper condition for this Borel subgroup.

This file neither assumes nor proves that. Its definitions make sense for every homomorphism `T → G`
and every based root datum on `M`, and then `P_G(2ρ^∨)` need not be a Borel subgroup, even if the
nontrivial adjoint weights of `T` are exactly the roots of `P`. For example, let `T` be the diagonal
torus of the first factor of `SL₂ × SL₂`, with the root datum of `SL₂`. Then `𝔤_0` contains the Lie
algebra of the second factor, and `P_G(2ρ^∨)` is the product of a Borel subgroup of the first factor
with the whole second factor.

## Main declarations

* `Derivation.negSimpleTangent`: the tangent vector `∑ᵢ ψᵢ fᵢ`.
* `Derivation.negSimpleTangent_mem_lieSubalgebra_iff`: it lies in `𝔟 ⊗ B` only for `ψ = 0`.
* `Derivation.HasOperSymbol`: the relation `A ∈ ∑ᵢ ψᵢ fᵢ + 𝔟 ⊗ B`.
* `Derivation.hasOperSymbol_iff_exists_add`: the presentation `A = ∑ᵢ ψᵢ fᵢ + v` with `v ∈ 𝔟 ⊗ B`.
* `Derivation.HasOperSymbol.unique`: the symbol is determined by the connection.
* `Derivation.IsOper`: the oper condition on a connection on the trivial torsor, relative to `π`,
  `P` and `b`.
* `Derivation.isOper_congr_frame`: the oper condition does not depend on the generators `fᵢ`.
* `Derivation.HasOperSymbol.smul` and `Derivation.isOper_units_smul_iff`: rescaling by an element
  of `B`, respectively by a unit.
* `Derivation.HasOperSymbol.mapValue` and `Derivation.IsOper.mapValue`: change of the coefficient
  algebra.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §4.2.1 for the oper condition and §4.2.2, equation (4.2-1), for its form
  on a trivialized torsor.
* A. Beilinson, V. Drinfeld, *Opers*, [arXiv:math/0501398](https://arxiv.org/abs/math/0501398),
  §1.
-/

public section

namespace Derivation

open TauCeti RootPairing WithConv TensorProduct

attribute [local instance] adjointComodule

universe u v w x

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  {P : RootDatum ι M N} {b : P.Base}
  {B : Type*} [CommRing B] [Algebra R B]

section NegSimple

variable (e : ∀ i : b.support,
  R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))))

/-- The tangent vector `∑ᵢ ψᵢ fᵢ` of `G` with coefficients `ψᵢ` in `B`, where `fᵢ = e i 1` is the
chosen generator of the weight space `𝔤_{-αᵢ}` of the negative of the simple root `αᵢ`. The family
`e` has the shape of the root-space part of a pinning, for the opposite simple roots. -/
noncomputable def negSimpleTangent :
    (b.support → B) →ₗ[B] Derivation R H (Bialgebra.CounitAlgebra R H B) :=
  Derivation.tangentScalarExtensionEquiv.toLinearMap ∘ₗ
    Fintype.linearCombination B fun i ↦
      1 ⊗ₜ[R] (e i 1 : Module.Dual R (Bialgebra.CotangentSpace R H))

/-- The tangent vector `∑ᵢ ψᵢ fᵢ` as the image of a tensor in `B ⊗[R] 𝔤`. -/
theorem negSimpleTangent_apply (ψ : b.support → B) :
    negSimpleTangent e ψ = Derivation.tangentScalarExtensionEquiv
      (∑ i, ψ i ⊗ₜ[R] (e i 1 : Module.Dual R (Bialgebra.CotangentSpace R H))) := by
  simp [negSimpleTangent, Fintype.linearCombination_apply, TensorProduct.smul_tmul']

/-- The tangent vector `∑ᵢ ψᵢ fᵢ` is natural in the coefficient algebra. -/
@[simp]
theorem mapValue_negSimpleTangent {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (ψ : b.support → B) :
    Derivation.mapValue φ (negSimpleTangent e ψ) = negSimpleTangent e (φ ∘ ψ) := by
  rw [negSimpleTangent_apply, Derivation.mapValue_tangentScalarExtensionEquiv,
    negSimpleTangent_apply]
  simp

variable [Finite ι]

/-- The coefficient of `fᵢ` is a linear functional on the Lie algebra which vanishes on the other
`fⱼ` and on the filtration step of nonnegative weights of `2ρ^∨`: extend the inverse of `e i` from
`𝔤_{-αᵢ}` by zero on the other weight spaces. -/
private theorem exists_dual_frame (i : b.support) :
    ∃ φ : Module.Dual R (Module.Dual R (Bialgebra.CotangentSpace R H)),
      φ (e i 1) = 1 ∧ (∀ j ≠ i, φ (e j 1) = 0) ∧
      ∀ v ∈ (π.cocharacter (P.twoWeylCocharacter b)).weightFiltration
        (Module.Dual R (Bialgebra.CotangentSpace R H)) 0, φ v = 0 := by
  let V := Module.Dual R (Bialgebra.CotangentSpace R H)
  let _ : Comodule R H (Module.Dual R V) := Comodule.dual R H V
  let α := Multiplicative.ofAdd (P.root i)
  have hα : Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))) =
      DiagonalizableGroup.weightSpace V π.toCoalgHom α⁻¹ := by
    rw [Derivation.adjointWeightSpace_eq_weightSpace, ofAdd_neg]
  let E := (e i).trans (LinearEquiv.ofEq _ _ hα)
  obtain ⟨φ, hφ⟩ := (DiagonalizableGroup.weightSpaceDualEquiv (V := V) π α).surjective
    E.symm.toLinearMap
  have hne {χ : Multiplicative M} (hχ : χ ≠ α⁻¹) {v : V}
      (hv : v ∈ Derivation.adjointWeightSpace π χ) : (φ : Module.Dual R V) v = 0 :=
    (DiagonalizableGroup.mem_weightSpace_dual_iff π).mp φ.property χ hχ v
      ((Derivation.adjointWeightSpace_eq_weightSpace π χ).le hv)
  refine ⟨φ, ?_, fun j hj ↦ hne (fun h ↦ hj ?_) (e j 1).property, fun v hv ↦ ?_⟩
  · have h : (φ : Module.Dual R V) (E 1) = 1 := by
      rw [← DiagonalizableGroup.weightSpaceDualEquiv_apply, hφ]
      exact E.symm_apply_apply 1
    simpa [E] using h
  · rw [← ofAdd_neg] at h
    exact Subtype.ext (P.root.injective (neg_injective (Multiplicative.ofAdd.injective h)))
  · refine (?_ : _ ≤ LinearMap.ker (φ : Module.Dual R V)) hv
    rw [BialgHom.weightFiltration_cocharacter]
    refine iSup₂_le fun χ hχ v hv ↦
      hne ?_ ((Derivation.adjointWeightSpace_eq_weightSpace π χ).ge hv)
    rintro rfl
    rw [← ofAdd_neg, P.pairing_ofAdd_neg_root_twoWeylCocharacter_of_mem_support b i.property] at hχ
    omega

/-- **The span of the negative simple root vectors meets `𝔟` trivially**, over every coefficient
algebra `B`: the tangent vector `∑ᵢ ψᵢ fᵢ` lies in the Lie algebra of `P_G(2ρ^∨)` only when all
`ψᵢ` vanish. -/
theorem negSimpleTangent_mem_lieSubalgebra_iff {ψ : b.support → B} :
    negSimpleTangent e ψ ∈ (Cocharacter.parabolicDefiningHopfIdeal
      (π.cocharacter (P.twoWeylCocharacter b))).lieSubalgebra (B := B) ↔ ψ = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h, map_zero]; exact zero_mem _⟩
  rw [negSimpleTangent_apply,
    BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff] at h
  obtain ⟨φ, hi, hj, hφ⟩ := exists_dual_frame e i
  let Φ := LinearMap.liftBaseChange B (Algebra.linearMap R B ∘ₗ φ)
  have hker : ((π.cocharacter (P.twoWeylCocharacter b)).weightFiltration
      (Module.Dual R (Bialgebra.CotangentSpace R H)) 0).baseChange B ≤ LinearMap.ker Φ := by
    rw [Submodule.baseChange_le_iff_le_comap]
    exact fun v hv ↦ by simp [Φ, hφ v hv]
  have h0 : Φ _ = 0 := hker h
  rw [map_sum, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Φ, hj j hji]) (by simp)] at h0
  simpa [Φ, hi] using h0

/-- The coefficients `ψᵢ` are determined by the tangent vector `∑ᵢ ψᵢ fᵢ`. -/
theorem negSimpleTangent_injective :
    Function.Injective (negSimpleTangent (B := B) e) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun ψ h ↦ (negSimpleTangent_mem_lieSubalgebra_iff e).mp (h ▸ zero_mem _)

end NegSimple

section Oper

variable [Finite ι] (e : ∀ i : b.support,
  R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))))
  {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}

/-- The tangent vector `A` has _symbol_ `ψ` when `A = ∑ᵢ ψᵢ fᵢ + v` with `v` in the Lie algebra
`𝔟 ⊗ B` of the dynamic parabolic subgroup `P_G(2ρ^∨)`. The `ψᵢ` need not be units; see
`Derivation.IsOper` for that condition. -/
def HasOperSymbol (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) (ψ : b.support → B) :
    Prop :=
  A - negSimpleTangent e ψ ∈ (Cocharacter.parabolicDefiningHopfIdeal
    (π.cocharacter (P.twoWeylCocharacter b))).lieSubalgebra (B := B)

/-- The definition of `Derivation.HasOperSymbol`. -/
theorem hasOperSymbol_iff {ψ : b.support → B} :
    HasOperSymbol e A ψ ↔ A - negSimpleTangent e ψ ∈ (Cocharacter.parabolicDefiningHopfIdeal
      (π.cocharacter (P.twoWeylCocharacter b))).lieSubalgebra (B := B) :=
  Iff.rfl

/-- A tangent vector has symbol `ψ` exactly when it is the sum of `∑ᵢ ψᵢ fᵢ` and an element of
`𝔟 ⊗ B`. -/
theorem hasOperSymbol_iff_exists_add {ψ : b.support → B} :
    HasOperSymbol e A ψ ↔ ∃ v ∈ (Cocharacter.parabolicDefiningHopfIdeal
      (π.cocharacter (P.twoWeylCocharacter b))).lieSubalgebra (B := B),
      A = negSimpleTangent e ψ + v :=
  ⟨fun h ↦ ⟨_, (hasOperSymbol_iff e).mp h, (add_sub_cancel _ _).symm⟩, fun ⟨v, hv, h⟩ ↦ by
    rwa [hasOperSymbol_iff, h, add_sub_cancel_left]⟩

/-- The tangent vector `∑ᵢ ψᵢ fᵢ + v` has symbol `ψ` exactly when `v ∈ 𝔟 ⊗ B`. -/
@[simp]
theorem hasOperSymbol_negSimpleTangent_add_iff {ψ : b.support → B}
    {v : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    HasOperSymbol e (negSimpleTangent e ψ + v) ψ ↔
      v ∈ (Cocharacter.parabolicDefiningHopfIdeal
        (π.cocharacter (P.twoWeylCocharacter b))).lieSubalgebra (B := B) := by
  rw [hasOperSymbol_iff, add_sub_cancel_left]

/-- **The oper condition on the trivial torsor**, relative to `π`, `P` and `b`: the connection
`D + A` with its constant reduction to `P_G(2ρ^∨)` is an oper when `A = ∑ᵢ ψᵢ fᵢ + v` with every
`ψᵢ` a unit of `B` and `v ∈ 𝔟 ⊗ B`, where `𝔟` is the Lie algebra of `P_G(2ρ^∨)`. This is the usual
condition for a Borel subgroup when `π` presents a split maximal torus of a split reductive group
and `P` is its root datum; for other `π` the group `P_G(2ρ^∨)` need not be a Borel subgroup.
The choice of the generators `fᵢ` does not matter, see `Derivation.isOper_congr_frame`. -/
def IsOper (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) : Prop :=
  ∃ ψ : b.support → Bˣ, HasOperSymbol e A fun i ↦ ψ i

/-- The definition of `Derivation.IsOper`. -/
theorem isOper_iff : IsOper e A ↔ ∃ ψ : b.support → Bˣ, HasOperSymbol e A fun i ↦ ψ i :=
  Iff.rfl

variable {e}

/-- A tangent vector whose symbol consists of units is an oper. -/
theorem HasOperSymbol.isOper {ψ : b.support → Bˣ} (h : HasOperSymbol e A fun i ↦ ψ i) :
    IsOper e A :=
  (isOper_iff e).mpr ⟨ψ, h⟩

/-- The symbol of `∑ᵢ ψᵢ fᵢ` is `ψ`. -/
@[simp]
theorem hasOperSymbol_negSimpleTangent (ψ : b.support → B) :
    HasOperSymbol e (negSimpleTangent e ψ) ψ := by
  rw [hasOperSymbol_iff, sub_self]
  exact zero_mem _

/-- The tangent vectors with symbol `0` are the elements of `𝔟 ⊗ B`. -/
@[simp]
theorem hasOperSymbol_zero_iff :
    HasOperSymbol e A 0 ↔ A ∈ (Cocharacter.parabolicDefiningHopfIdeal
      (π.cocharacter (P.twoWeylCocharacter b))).lieSubalgebra (B := B) := by
  rw [hasOperSymbol_iff, map_zero, sub_zero]

/-- The symbol of a sum of tangent vectors is the sum of their symbols. -/
theorem HasOperSymbol.add {ψ ψ' : b.support → B} (h : HasOperSymbol e A ψ)
    {A' : Derivation R H (Bialgebra.CounitAlgebra R H B)} (h' : HasOperSymbol e A' ψ') :
    HasOperSymbol e (A + A') (ψ + ψ') := by
  rw [hasOperSymbol_iff] at h h' ⊢
  rw [map_add, add_sub_add_comm]
  exact AddMemClass.add_mem h h'

/-- Adding an element of `𝔟 ⊗ B` does not change the symbol. -/
theorem HasOperSymbol.add_of_mem {ψ : b.support → B} (h : HasOperSymbol e A ψ)
    {v : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hv : v ∈ (Cocharacter.parabolicDefiningHopfIdeal
      (π.cocharacter (P.twoWeylCocharacter b))).lieSubalgebra (B := B)) :
    HasOperSymbol e (A + v) ψ := by
  simpa using h.add ((hasOperSymbol_zero_iff (e := e)).mpr hv)

/-- Rescaling a tangent vector rescales its symbol. -/
theorem HasOperSymbol.smul {ψ : b.support → B} (h : HasOperSymbol e A ψ) (c : B) :
    HasOperSymbol e (c • A) (c • ψ) := by
  rw [hasOperSymbol_iff] at h ⊢
  rw [LinearMap.map_smul, ← smul_sub]
  exact SMulMemClass.smul_mem c h

/-- Rescaling a tangent vector by a unit preserves the oper condition. -/
@[simp]
theorem isOper_units_smul_iff (c : Bˣ) : IsOper e (c • A) ↔ IsOper e A := by
  suffices h : ∀ (c : Bˣ) (A : Derivation R H (Bialgebra.CounitAlgebra R H B)),
      IsOper e A → IsOper e (c • A) from
    ⟨fun hA ↦ by simpa using h c⁻¹ _ hA, h c A⟩
  intro c A hA
  obtain ⟨ψ, hψ⟩ := (isOper_iff e).mp hA
  exact (isOper_iff e).mpr ⟨fun i ↦ c * ψ i, hψ.smul (c : B)⟩

/-- Under a change of the coefficient algebra the symbol is mapped entrywise. -/
theorem HasOperSymbol.mapValue {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    {ψ : b.support → B} (h : HasOperSymbol e A ψ) :
    HasOperSymbol e (Derivation.mapValue φ A) (φ ∘ ψ) := by
  rw [hasOperSymbol_iff] at h ⊢
  rw [← mapValue_negSimpleTangent, ← map_sub]
  exact HopfIdeal.mapValue_mem_lieSubalgebra _ φ h

/-- The oper condition is preserved by every change of the coefficient algebra. -/
theorem IsOper.mapValue {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (h : IsOper e A) : IsOper e (Derivation.mapValue φ A) := by
  obtain ⟨ψ, hψ⟩ := (isOper_iff e).mp h
  refine (isOper_iff e).mpr ⟨fun i ↦ Units.map φ (ψ i), ?_⟩
  simpa [Function.comp_def] using hψ.mapValue φ

/-- Changing the generators `fᵢ` to `fᵢ' = e' i 1` rescales the symbol by the coefficient of `fᵢ`
with respect to `fᵢ'`. -/
theorem HasOperSymbol.change_frame {e' : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
    {ψ : b.support → B} (h : HasOperSymbol e A ψ) :
    HasOperSymbol e' A fun i ↦ ψ i * algebraMap R B ((e' i).symm (e i 1)) := by
  rw [hasOperSymbol_iff] at h ⊢
  convert h using 2
  rw [negSimpleTangent_apply, negSimpleTangent_apply]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  -- The generator `e i 1` is the multiple of `e' i 1` by its coefficient `(e' i).symm (e i 1)`.
  have he : (e i 1 : Module.Dual R (Bialgebra.CotangentSpace R H)) =
      (e' i).symm (e i 1) • (e' i 1 : Module.Dual R (Bialgebra.CotangentSpace R H)) := by
    rw [← Submodule.coe_smul, ← _root_.map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
  conv_rhs => rw [he, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]

variable (e) in
/-- **The oper condition does not depend on the choice of the generators `fᵢ`** of the weight spaces
`𝔤_{-αᵢ}`: two choices differ by units of `R`. -/
theorem isOper_congr_frame (e' : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))) :
    IsOper e A ↔ IsOper e' A := by
  suffices h : ∀ e e' : ∀ i : b.support,
      R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))),
      IsOper e A → IsOper e' A from ⟨h e e', h e' e⟩
  intro e e' h
  obtain ⟨ψ, h⟩ := (isOper_iff e).mp h
  have hu (i : b.support) : IsUnit ((e' i).symm (e i 1)) :=
    ((e i).trans (e' i).symm).isUnit_apply_one
  refine (isOper_iff e').mpr ⟨fun i ↦ ψ i * Units.map (algebraMap R B) (hu i).unit, ?_⟩
  simpa using h.change_frame (e' := e')

/-- **The symbol of a tangent vector is unique.** -/
theorem HasOperSymbol.unique {ψ ψ' : b.support → B} (h : HasOperSymbol e A ψ)
    (h' : HasOperSymbol e A ψ') : ψ = ψ' := by
  rw [hasOperSymbol_iff] at h h'
  have := sub_mem h' h
  rw [sub_sub_sub_cancel_left, ← map_sub, negSimpleTangent_mem_lieSubalgebra_iff] at this
  exact sub_eq_zero.mp this

/-- A tangent vector with a given symbol is an oper exactly when the entries of the symbol are
units. -/
theorem HasOperSymbol.isOper_iff {ψ : b.support → B} (h : HasOperSymbol e A ψ) :
    IsOper e A ↔ ∀ i, IsUnit (ψ i) := by
  refine ⟨fun hA i ↦ ?_, fun hψ ↦
    (Derivation.isOper_iff e).mpr ⟨fun i ↦ (hψ i).unit, by simpa using h⟩⟩
  obtain ⟨ψ', h'⟩ := (Derivation.isOper_iff e).mp hA
  rw [h.unique h']
  exact (ψ' i).isUnit

end Oper

end Derivation
