/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.CongruenceBCHGroup
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Naturality
public import TauCeti.Algebra.Lie.Current.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Naturality
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
import TauCeti.RingTheory.HahnSeries.PowerSeries

/-!
# Tangent vectors of the positive loop group as formal currents

Let `G` be the affine group over a commutative ring `R` with commutative coordinate Hopf algebra
`H`, whose cotangent space at the identity is finite projective, and let `𝔤` be its Lie algebra, the
dual of that cotangent space. There are two models of `t ^ N 𝔤⟦t⟧`:

* the tangent vectors at the identity of `G(R⟦t⟧)`, that is the derivations of `H` with values in
  `R⟦t⟧`, whose values are divisible by `t ^ N` (`TauCeti.Bialgebra.congruenceTangent`); this is the
  Lie algebra of the congruence subgroup `K_N`;
* the formal currents `R((t)) ⊗ 𝔤` of order at least `N`
  (`TauCeti.CurrentAlgebra.orderLieSubalgebra`), which act on modules over the affine Kac–Moody
  algebra.

This file identifies them. The map `TauCeti.CurrentAlgebra.tangentToCurrent` sends a tangent vector
to the current with the same Taylor coefficients: the `n`-th coefficient of the current of `d` is
the functional `a ↦ [tⁿ] d a` on the cotangent space
(`TauCeti.CurrentAlgebra.coeff_tangentToCurrent_apply`). It is an injective homomorphism of Lie
algebras which matches the levels, and it maps the tangent vectors of level `t ^ N` onto the
currents of order at least `N`.

## Main definitions

* `TauCeti.CurrentAlgebra.tangentToCurrent`: the current of a tangent vector with values in `R⟦t⟧`,
  as a homomorphism of Lie algebras.
* `TauCeti.CurrentAlgebra.congruenceTangentEquiv`: the bijection between the tangent vectors of
  level `t ^ N` and the currents of order at least `N`.

## Main results

* `TauCeti.CurrentAlgebra.coeff_tangentToCurrent_apply`: the Taylor coefficients agree.
* `TauCeti.CurrentAlgebra.tangentToCurrent_mem_orderSubmodule_iff`: the current of `d` has order at
  least `N` exactly when `d` has level `t ^ N`.
* `TauCeti.CurrentAlgebra.range_tangentToCurrent`: every current of nonnegative order is the current
  of a tangent vector.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.1.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open PowerSeries HahnSeries TauCeti.Bialgebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable (R H : Type*) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (CotangentSpace R H)] [Module.Projective R (CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (CotangentSpace R H)
local notation "C" => currentAlgebra R 𝔤
local notation "𝔩[" N "]" => congruenceTangent R H (Ideal.span {(X : R⟦X⟧) ^ N})

/-- **The current of a tangent vector.** A tangent vector at the identity of `G(R⟦t⟧)`, read with
values in `R((t))`, is a formal current in the Lie algebra `𝔤` of `G`. This is a homomorphism of Lie
algebras. -/
def tangentToCurrent : Derivation R H (CounitAlgebra R H R⟦X⟧) →ₗ⁅R⁆ C where
  toLinearMap := ((Derivation.tangentScalarExtensionEquiv (R := R) (A := H)
    (B := R⸨X⸩)).symm.toLinearMap.restrictScalars R) ∘ₗ Derivation.mapValue (ofPowerSeriesAlg ℤ R)
  map_lie' {d e} := by
    simpa [Derivation.mapValue_lie] using
      (Derivation.tangentScalarExtensionLieEquiv (R := R) (H := H) (B := R⸨X⸩)).symm.map_lie
        (Derivation.mapValue (ofPowerSeriesAlg ℤ R) d)
        (Derivation.mapValue (ofPowerSeriesAlg ℤ R) e)

variable {R H}

/-- The current of `d`, read as a tangent vector with values in `R((t))`, is `d`. -/
@[simp]
theorem tangentScalarExtensionEquiv_tangentToCurrent
    (d : Derivation R H (CounitAlgebra R H R⟦X⟧)) :
    Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := R⸨X⸩) (tangentToCurrent R H d) =
      Derivation.mapValue (ofPowerSeriesAlg ℤ R) d := by
  rw [← LieHom.coe_toLinearMap]
  simp only [tangentToCurrent, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

/-- The coefficients of a current `u` are read off from the values of the tangent vector with values
in `R((t))` which it represents. -/
theorem coeff_apply_cotangentMap (u : C) (n : ℤ) (a : H) :
    coeff R 𝔤 n u (cotangentMap R H a) = (CounitAlgebra.algEquivSelf R H R⸨X⸩
      (Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := R⸨X⸩) u a)).coeff n := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, _root_.add_apply, hu, hv, HahnSeries.coeff_add]
  | tmul f x =>
    rw [Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply, mul_comm,
      ← Algebra.smul_def]
    simp [coeff_tmul, mul_comm]

/-- The coefficients of the current of `d` in all integer degrees are those of the power series
`d a`, extended by zero to negative degrees. -/
private theorem coeff_tangentToCurrent_apply_eq_ite
    (d : Derivation R H (CounitAlgebra R H R⟦X⟧)) (n : ℤ) (a : H) :
    coeff R 𝔤 n (tangentToCurrent R H d) (cotangentMap R H a) =
      if n < 0 then 0
      else PowerSeries.coeff n.natAbs (CounitAlgebra.algEquivSelf R H R⟦X⟧ (d a)) := by
  rw [coeff_apply_cotangentMap, tangentScalarExtensionEquiv_tangentToCurrent,
    Derivation.mapValue_apply, CounitAlgebra.algEquivSelf_map, coe_ofPowerSeriesAlg,
    PowerSeries.coeff_coe]

/-- **Taylor coefficients.** The `n`-th coefficient of the current of `d` sends the cotangent class
of `a` to the `n`-th coefficient of the power series `d a`. -/
@[simp]
theorem coeff_tangentToCurrent_apply (d : Derivation R H (CounitAlgebra R H R⟦X⟧)) (n : ℕ)
    (a : H) :
    coeff R 𝔤 n (tangentToCurrent R H d) (cotangentMap R H a) =
      PowerSeries.coeff n (CounitAlgebra.algEquivSelf R H R⟦X⟧ (d a)) := by
  simp [coeff_tangentToCurrent_apply_eq_ite]

/-- The current of a tangent vector has no negative coefficients. -/
theorem coeff_tangentToCurrent_of_neg (d : Derivation R H (CounitAlgebra R H R⟦X⟧)) {n : ℤ}
    (hn : n < 0) : coeff R 𝔤 n (tangentToCurrent R H d) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ := cotangentMap_surjective R H x
  simp [coeff_tangentToCurrent_apply_eq_ite, hn]

/-- **The levels match.** The current of a tangent vector `d` has order at least `N` exactly when
`d` has level `t ^ N`. -/
@[simp]
theorem tangentToCurrent_mem_orderSubmodule_iff {d : Derivation R H (CounitAlgebra R H R⟦X⟧)}
    {N : ℕ} : tangentToCurrent R H d ∈ orderSubmodule R 𝔤 N ↔ d ∈ 𝔩[N] := by
  simp only [mem_orderSubmodule_iff, mem_congruenceTangent_span_X_pow_iff, X_pow_dvd_iff]
  refine ⟨fun h a n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · rw [← coeff_tangentToCurrent_apply, h n (by exact_mod_cast hn), LinearMap.zero_apply]
  · rcases lt_or_ge n 0 with hn0 | hn0
    · exact coeff_tangentToCurrent_of_neg d hn0
    lift n to ℕ using hn0
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨a, rfl⟩ := cotangentMap_surjective R H x
    rw [coeff_tangentToCurrent_apply, h a n (by exact_mod_cast hn), LinearMap.zero_apply]

variable (R H) in
/-- A tangent vector is determined by its current. -/
theorem tangentToCurrent_injective : Function.Injective (tangentToCurrent R H) := by
  intro d e h
  refine Derivation.ext fun a ↦ (CounitAlgebra.algEquivSelf R H R⟦X⟧).injective
    (PowerSeries.ext fun n ↦ ?_)
  rw [← coeff_tangentToCurrent_apply, ← coeff_tangentToCurrent_apply, h]

/-- The current of the tangent vector `f ⊗ x`, for a power series `f` and `x ∈ 𝔤`, is `f ⊗ x`. -/
theorem tangentToCurrent_tangentScalarExtensionEquiv_tmul (f : R⟦X⟧) (x : 𝔤) :
    tangentToCurrent R H (Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (f ⊗ₜ x)) =
      (f : R⸨X⸩) ⊗ₜ x := by
  apply (Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := R⸨X⸩)).injective
  rw [tangentScalarExtensionEquiv_tangentToCurrent,
    Derivation.mapValue_tangentScalarExtensionEquiv, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, coe_ofPowerSeriesAlg]

variable (R H) in
/-- **The currents of tangent vectors** with values in `R⟦t⟧` are the currents of nonnegative
order. -/
theorem range_tangentToCurrent :
    LinearMap.range (tangentToCurrent R H).toLinearMap = orderSubmodule R 𝔤 0 := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨d, rfl⟩
    exact (mem_orderSubmodule_iff R 𝔤 0 _).2 fun n hn ↦ coeff_tangentToCurrent_of_neg d hn
  · rw [orderSubmodule_def, Submodule.span_le]
    rintro _ ⟨f, x, hf, rfl⟩
    refine ⟨_, (tangentToCurrent_tangentScalarExtensionEquiv_tmul
      (PowerSeries.mk fun n ↦ f.coeff n) x).trans (congrArg (· ⊗ₜ[R] x) ?_)⟩
    ext n
    rw [PowerSeries.coeff_coe]
    split_ifs with hn
    · exact (HahnSeries.le_orderTop_iff_forall.1 hf n (by exact_mod_cast hn)).symm
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hn)]

variable (R H) in
/-- **The two models of `t ^ N 𝔤⟦t⟧`.** Taking currents is a bijection from the tangent vectors of
level `t ^ N`, the Lie algebra of the congruence subgroup `K_N`, onto the currents of order at least
`N`. It preserves brackets (`TauCeti.CurrentAlgebra.congruenceTangentEquiv_lie`). -/
def congruenceTangentEquiv (N : ℕ) : 𝔩[N] ≃ₗ[R] orderLieSubalgebra R 𝔤 N :=
  LinearEquiv.ofBijective
    { toFun (d : 𝔩[N]) := (⟨tangentToCurrent R H d, (mem_orderLieSubalgebra R 𝔤 N _).2
        (tangentToCurrent_mem_orderSubmodule_iff.2 d.property)⟩ : orderLieSubalgebra R 𝔤 N)
      map_add' d e := Subtype.ext <| by simp
      map_smul' r d := Subtype.ext <| by simp }
    ⟨fun d e h ↦ Subtype.ext (tangentToCurrent_injective R H (congrArg Subtype.val h)), fun u ↦ by
      obtain ⟨d, hd⟩ : (u : C) ∈ LinearMap.range (tangentToCurrent R H).toLinearMap := by
        rw [range_tangentToCurrent]
        exact orderSubmodule_antitone R 𝔤 (Int.natCast_nonneg N)
          ((mem_orderLieSubalgebra R 𝔤 N _).1 u.property)
      exact ⟨⟨d, tangentToCurrent_mem_orderSubmodule_iff.1
        (hd ▸ (mem_orderLieSubalgebra R 𝔤 N _).1 u.property)⟩, Subtype.ext hd⟩⟩

/-- `congruenceTangentEquiv` sends a tangent vector to its current. -/
@[simp]
theorem coe_congruenceTangentEquiv_apply {N : ℕ} (d : 𝔩[N]) :
    (congruenceTangentEquiv R H N d : C) = tangentToCurrent R H d :=
  (rfl)

/-- The current of the tangent vector of a current of order at least `N` is that current. -/
@[simp]
theorem tangentToCurrent_congruenceTangentEquiv_symm {N : ℕ} (u : orderLieSubalgebra R 𝔤 N) :
    tangentToCurrent R H ((congruenceTangentEquiv R H N).symm u : 𝔩[N]) = u := by
  rw [← coe_congruenceTangentEquiv_apply, LinearEquiv.apply_symm_apply]

/-- `congruenceTangentEquiv` preserves brackets. -/
theorem congruenceTangentEquiv_lie {N : ℕ} (d e : 𝔩[N]) :
    congruenceTangentEquiv R H N ⁅d, e⁆ =
      ⁅congruenceTangentEquiv R H N d, congruenceTangentEquiv R H N e⁆ :=
  Subtype.ext <| by
    simp only [LieSubalgebra.coe_bracket, coe_congruenceTangentEquiv_apply,
      LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket, LieHom.map_lie]

end TauCeti.CurrentAlgebra
