/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.CasselsPfister
import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
# The substitution principle

Let `Q` be a quadratic form on `ι → K` over a field `K`, with `ι` finite, and let
`T = (t₁, …, tₙ)`. The substitution principle (Elman--Karpenko--Merkurjev, Corollary 17.7) says
that a value `h` of `Q` over the rational function field `K(T)` specializes to values of `Q`: if
`h` is defined at `x ∈ Kⁿ`, then `h(x)` is a value of `Q`. Scalar extension is the coordinate
extension `QuadraticForm.extendScalars`, which keeps the mixed terms of `Q`, so this holds in every
characteristic, for degenerate and isotropic `Q`, and with no hypothesis on the size of `K`.
Values here are those of `QuadraticMap.Represents`, which include `0`; the value `h(x) = 0` is
the value of the zero vector, so no nonvanishing hypothesis is needed.

The principle gives one implication of the representation theorem
(Elman--Karpenko--Merkurjev, Theorem 17.12): if the generic value `ψ(T)` of a form `ψ` in `m`
variables is a value of `Q` over `K(T)`, then every value of `ψ` over every field extension `E`
of `K` is a value of `Q` over `E`.

## Main results

* `QuadraticForm.represents_eval_of_isFractionRing`: **the substitution principle** for a
  polynomial value `h ∈ K[T]` of `Q` over a model of `K(T)`: `Q` represents `h(x)` for every `x`.
* `QuadraticForm.represents_eval_div_eval_of_isFractionRing`: the substitution principle for a
  rational value `g / k`: `Q` represents `g(x) / k(x)` for every `x`, and this is a value of `Q`
  whenever `k(x) ≠ 0`.
* `QuadraticForm.represents_extendScalars_of_isFractionRing`: if the generic value `ψ(T)` is a
  value of `Q` over `K(T)`, then `Q` represents every value of `ψ` over every field extension.

## Implementation notes

The proof is by induction on the number of variables, as in Elman--Karpenko--Merkurjev. Write
`K[t₀, …, tₙ] = A[t₀]` with `A = K[t₁, …, tₙ]` and let `K' = Frac A`. A value of `Q` over a model
of `K(t₀, …, tₙ)` is mapped into `K'(t₀)`. By the Cassels–Pfister theorem over `K'`, a polynomial
value there is the value of a vector of polynomials in `K'[t₀]`; evaluating it at `t₀ = x₀` makes
`h(x₀, t₁, …, tₙ)` a value of `Q` over `K'`, and induction applies.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Corollary 17.7 and Theorem 17.12.
-/

public section

open QuadraticMap Polynomial

open scoped Polynomial

namespace QuadraticForm

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The base case of the substitution principle: with no variables, a value of `Q` over a model of
the fraction field of `K[∅] = K` is a value of `Q`. -/
private theorem represents_eval_of_isFractionRing_zero (Q : QuadraticForm K (ι → K))
    (L : Type*) [CommRing L] [Algebra K L] [Algebra (MvPolynomial (Fin 0) K) L]
    [IsScalarTower K (MvPolynomial (Fin 0) K) L] [IsFractionRing (MvPolynomial (Fin 0) K) L]
    {h : MvPolynomial (Fin 0) K}
    (hv : ∃ v : ι → L, extendScalars L Q v = algebraMap (MvPolynomial (Fin 0) K) L h)
    (x : Fin 0 → K) : Q.Represents (MvPolynomial.eval x h) := by
  obtain ⟨v, hv⟩ := hv
  have hx : MvPolynomial.aeval x = (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toAlgHom :=
    MvPolynomial.algHom_ext finZeroElim
  have hinj : Function.Injective (MvPolynomial.aeval (R := K) x) := by
    rw [hx]
    exact (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).injective
  let φ : L →ₐ[K] K := IsLocalization.liftAlgHom (M := nonZeroDivisors (MvPolynomial (Fin 0) K))
    fun y ↦ IsFractionRing.isUnit_map_of_injective hinj y
  refine (represents_iff Q _).2 ⟨φ ∘ v, ?_⟩
  rw [← extendScalars_self Q, ← map_extendScalars, hv, IsLocalization.liftAlgHom_apply,
    IsLocalization.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_eq_eval]

/-- The inductive step of the substitution principle: if `h ∈ K[t₀, …, tₙ]` is a value of `Q` over
a model of `K(t₀, …, tₙ)`, then for every `c ∈ K`, `h(c, t₁, …, tₙ)` is a value of `Q` over
`K(t₁, …, tₙ)`. -/
private theorem exists_extendScalars_eq_eval_finSuccEquiv {n : ℕ} (Q : QuadraticForm K (ι → K))
    (L : Type*) [CommRing L] [Algebra K L] [Algebra (MvPolynomial (Fin (n + 1)) K) L]
    [IsScalarTower K (MvPolynomial (Fin (n + 1)) K) L]
    [IsFractionRing (MvPolynomial (Fin (n + 1)) K) L] {h : MvPolynomial (Fin (n + 1)) K}
    (hv : ∃ v : ι → L, extendScalars L Q v = algebraMap (MvPolynomial (Fin (n + 1)) K) L h)
    (c : K) :
    ∃ v : ι → FractionRing (MvPolynomial (Fin n) K),
      extendScalars (FractionRing (MvPolynomial (Fin n) K)) Q v =
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
          ((MvPolynomial.finSuccEquiv K n h).eval (MvPolynomial.C c)) := by
  obtain ⟨v, hv⟩ := hv
  set A := MvPolynomial (Fin n) K
  set K' := FractionRing A
  let ψ : MvPolynomial (Fin (n + 1)) K →ₐ[K] RatFunc K' :=
    (IsScalarTower.toAlgHom K K'[X] (RatFunc K')).comp
      ((mapAlgHom (IsScalarTower.toAlgHom K A K')).comp (MvPolynomial.finSuccEquiv K n).toAlgHom)
  have hψ : Function.Injective ψ :=
    (IsFractionRing.injective K'[X] (RatFunc K')).comp
      ((map_injective _ (IsFractionRing.injective A K')).comp
        (MvPolynomial.finSuccEquiv K n).injective)
  let φ : L →ₐ[K] RatFunc K' :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors (MvPolynomial (Fin (n + 1)) K))
      fun y ↦ IsFractionRing.isUnit_map_of_injective hψ y
  set Q' := extendScalars K' Q
  obtain ⟨w, hw⟩ := exists_extendScalars_polynomial_eq Q'
    (h := (MvPolynomial.finSuccEquiv K n h).map (algebraMap A K')) ⟨φ ∘ v, by
      rw [extendScalars_extendScalars, ← map_extendScalars, hv, IsLocalization.liftAlgHom_apply,
        IsLocalization.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
        AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', coe_mapAlgHom, IsScalarTower.coe_toAlgHom,
        AlgEquiv.coe_toAlgHom]⟩
  refine ⟨aeval (algebraMap K K' c) ∘ w, ?_⟩
  rw [← extendScalars_self Q', ← map_extendScalars, hw, coe_aeval_eq_eval, eval_map,
    IsScalarTower.algebraMap_apply K A K', MvPolynomial.algebraMap_eq, eval₂_hom]

omit [Fintype ι] [DecidableEq ι] in
/-- Substituting `x₀` for `t₀` and then `x₁, …, xₙ` for `t₁, …, tₙ` is substituting `x`. -/
private theorem represents_eval_of_represents_eval_finSuccEquiv {n : ℕ}
    {Q : QuadraticForm K (ι → K)} {h : MvPolynomial (Fin (n + 1)) K} {x : Fin (n + 1) → K}
    (hx : Q.Represents (MvPolynomial.eval (Fin.tail x)
      ((MvPolynomial.finSuccEquiv K n h).eval (MvPolynomial.C (x 0))))) :
    Q.Represents (MvPolynomial.eval x h) := by
  have hcases : (Fin.cases (x 0) (Fin.tail x) : Fin (n + 1) → K) = x := by
    funext i
    cases i using Fin.cases <;> simp [Fin.tail]
  rwa [MvPolynomial.eval_polynomial_eval_finSuccEquiv, MvPolynomial.eval_C, hcases] at hx

/-- The substitution principle for the model `FractionRing K[t₁, …, tₙ]` of `K(t₁, …, tₙ)`. -/
private theorem represents_eval_of_fractionRing (Q : QuadraticForm K (ι → K)) :
    ∀ {n : ℕ} {h : MvPolynomial (Fin n) K},
      (∃ v : ι → FractionRing (MvPolynomial (Fin n) K),
        extendScalars (FractionRing (MvPolynomial (Fin n) K)) Q v =
          algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) h) →
      ∀ x : Fin n → K, Q.Represents (MvPolynomial.eval x h)
  | 0, _, hv, x => represents_eval_of_isFractionRing_zero Q _ hv x
  | _ + 1, _, hv, _ => represents_eval_of_represents_eval_finSuccEquiv
      (represents_eval_of_fractionRing Q (exists_extendScalars_eq_eval_finSuccEquiv Q _ hv _) _)

/-- **The substitution principle** (Elman--Karpenko--Merkurjev, Corollary 17.7), for an arbitrary
quadratic form `Q` over a field, in every characteristic: if a polynomial `h ∈ K[t₁, …, tₙ]` is a
value of `Q` over a model `L` of the rational function field `K(t₁, …, tₙ)`, then `h(x)` is a value
of `Q` for every `x ∈ Kⁿ`. -/
theorem represents_eval_of_isFractionRing {n : ℕ} (Q : QuadraticForm K (ι → K))
    (L : Type*) [CommRing L] [Algebra K L] [Algebra (MvPolynomial (Fin n) K) L]
    [IsScalarTower K (MvPolynomial (Fin n) K) L] [IsFractionRing (MvPolynomial (Fin n) K) L]
    {h : MvPolynomial (Fin n) K}
    (hv : ∃ v : ι → L, extendScalars L Q v = algebraMap (MvPolynomial (Fin n) K) L h)
    (x : Fin n → K) : Q.Represents (MvPolynomial.eval x h) := by
  cases n with
  | zero => exact represents_eval_of_isFractionRing_zero Q L hv x
  | succ n =>
    exact represents_eval_of_represents_eval_finSuccEquiv
      (represents_eval_of_fractionRing Q (exists_extendScalars_eq_eval_finSuccEquiv Q L hv _) _)

/-- **The substitution principle for rational values** (Elman--Karpenko--Merkurjev,
Corollary 17.7): if `g / k`, with `g, k ∈ K[t₁, …, tₙ]`, is a value of `Q` over a model `L` of the
rational function field `K(t₁, …, tₙ)`, then `g(x) / k(x)` is a value of `Q` for every `x ∈ Kⁿ`.
When `k(x) ≠ 0` this is the value at `x` of the rational function `g / k`; when `k(x) = 0` it is
`0`. -/
theorem represents_eval_div_eval_of_isFractionRing {n : ℕ} (Q : QuadraticForm K (ι → K))
    (L : Type*) [Field L] [Algebra K L] [Algebra (MvPolynomial (Fin n) K) L]
    [IsScalarTower K (MvPolynomial (Fin n) K) L] [IsFractionRing (MvPolynomial (Fin n) K) L]
    {g k : MvPolynomial (Fin n) K}
    (hv : ∃ v : ι → L, extendScalars L Q v =
      algebraMap (MvPolynomial (Fin n) K) L g / algebraMap (MvPolynomial (Fin n) K) L k)
    (x : Fin n → K) : Q.Represents (MvPolynomial.eval x g / MvPolynomial.eval x k) := by
  rcases eq_or_ne (MvPolynomial.eval x k) 0 with hk | hk
  · rw [hk, div_zero]
    exact represents_zero Q
  obtain ⟨v, hv⟩ := hv
  have hk' : algebraMap (MvPolynomial (Fin n) K) L k ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    rintro rfl
    exact hk (map_zero _)
  obtain ⟨w, hw⟩ := (represents_iff _ _).1 <| represents_eval_of_isFractionRing Q L (h := g * k)
    ⟨algebraMap (MvPolynomial (Fin n) K) L k • v, by
      rw [QuadraticMap.map_smul, hv, smul_eq_mul, map_mul]
      field_simp⟩ x
  refine (represents_iff _ _).2 ⟨(MvPolynomial.eval x k)⁻¹ • w, ?_⟩
  rw [QuadraticMap.map_smul, hw, map_mul, smul_eq_mul]
  field_simp

/-- **Generic values give all values** (Elman--Karpenko--Merkurjev, Theorem 17.12, the implication
from the generic value to the value sets): let `ψ` be a quadratic form on `Kᵐ` and suppose that its
generic value `ψ(T) ∈ K[t₁, …, tₘ]` is a value of `Q` over a model `L` of `K(t₁, …, tₘ)`. Then for
every field extension `E` of `K`, every value of `ψ` over `E` is a value of `Q` over `E`. -/
theorem represents_extendScalars_of_isFractionRing {m : ℕ} {Q : QuadraticForm K (ι → K)}
    {ψ : QuadraticForm K (Fin m → K)} (L : Type*) [CommRing L] [Algebra K L]
    [Algebra (MvPolynomial (Fin m) K) L] [IsScalarTower K (MvPolynomial (Fin m) K) L]
    [IsFractionRing (MvPolynomial (Fin m) K) L]
    (hψ : ∃ v : ι → L, extendScalars L Q v = algebraMap (MvPolynomial (Fin m) K) L
      (extendScalars (MvPolynomial (Fin m) K) ψ MvPolynomial.X))
    (E : Type*) [Field E] [Algebra K E] (y : Fin m → E) :
    (extendScalars E Q).Represents (extendScalars E ψ y) := by
  obtain ⟨v, hv⟩ := hψ
  set R := MvPolynomial (Fin m) E
  let f : MvPolynomial (Fin m) K →ₐ[K] R := MvPolynomial.mapAlgHom (Algebra.ofId K E)
  have hf : Function.Injective ((IsScalarTower.toAlgHom K R (FractionRing R)).comp f) :=
    (IsFractionRing.injective R (FractionRing R)).comp
      (MvPolynomial.map_injective _ (algebraMap K E).injective)
  let φ : L →ₐ[K] FractionRing R :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors (MvPolynomial (Fin m) K))
      fun y ↦ IsFractionRing.isUnit_map_of_injective hf y
  have hfX : f ∘ MvPolynomial.X = MvPolynomial.X := funext fun i ↦ MvPolynomial.map_X _ i
  have key := represents_eval_of_isFractionRing (extendScalars E Q) (FractionRing R)
    (h := extendScalars R (extendScalars E ψ) MvPolynomial.X) ⟨φ ∘ v, by
      rw [extendScalars_extendScalars, ← map_extendScalars, hv, IsLocalization.liftAlgHom_apply,
        IsLocalization.lift_eq, extendScalars_extendScalars, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.comp_apply, map_extendScalars _ _ f, hfX,
        IsScalarTower.coe_toAlgHom']⟩ y
  have hyX : MvPolynomial.aeval (R := E) y ∘ MvPolynomial.X = y := funext (MvPolynomial.aeval_X y)
  rwa [← MvPolynomial.aeval_eq_eval, map_extendScalars, extendScalars_self, hyX] at key

end QuadraticForm
