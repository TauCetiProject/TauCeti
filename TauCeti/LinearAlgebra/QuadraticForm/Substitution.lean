/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.CasselsPfister
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Algebra.Pi
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection

/-!
# The substitution principle and the representation theorem

Let `Q` be a quadratic form on `ι → K` over a field `K`, with `ι` finite, and let
`T = (t_s)_{s ∈ σ}` be a finite family of variables. The substitution principle
(Elman--Karpenko--Merkurjev, Corollary 17.7) says that a value `h` of `Q` over the rational function
field `K(T)` specializes to values of `Q`: if `h` is defined at `x ∈ K^σ`, then `h(x)` is a value of
`Q`. Scalar extension is the coordinate extension `QuadraticForm.extendScalars`, which keeps the
mixed terms of `Q`, so this holds in every characteristic, for degenerate and isotropic `Q`, and
with no hypothesis on the size of `K`. Values here are those of `QuadraticMap.Represents`, which
include `0`; the value `h(x) = 0` is the value of the zero vector, so no nonvanishing hypothesis is
needed.

The representation theorem (Elman--Karpenko--Merkurjev, Theorem 17.12) characterizes the
subforms of an anisotropic form `Q` by values: for an anisotropic form `ψ` on `K^κ`, `κ` finite,
the following are equivalent:
* `ψ` is isometric to a subform of `Q` (`QuadraticMap.IsRepresentedBy`);
* every nonzero value of `ψ` over every field extension `E` of `K` is a value of `Q` over `E`;
* the generic value `ψ(T) ∈ K[T]`, `T = (t_s)_{s ∈ κ}`, is a value of `Q` over `K(T)`.
In particular a subform has dimension at most that of `Q`. The subform theorem for function fields
of quadrics, and through it the Arason–Pfister Hauptsatz, use it in the generic value form. The
substitution principle gives the implication
from the generic value to the value sets; the theorem itself is proved here in every
characteristic, with `Q` and `ψ` possibly singular, by means of the constrained Cassels–Pfister
theorem.

## Main results

* `QuadraticForm.represents_aeval_of_isFractionRing`: **the substitution principle** for a
  polynomial value `h ∈ K[T]` of `Q` over a model of `K(T)`: for every field extension `E` of `K`
  and every `x ∈ E^σ`, `Q` represents `h(x)` over `E`.
* `QuadraticForm.represents_eval_of_isFractionRing`: the case `E = K`: `Q` represents `h(x)` for
  every `x ∈ K^σ`.
* `QuadraticForm.represents_aeval_div_aeval_of_isFractionRing`: the substitution principle for a
  rational value `g / k`: for every field extension `E` of `K` and every `x ∈ E^σ`, `Q` represents
  `g(x) / k(x)` over `E`; when `k(x) ≠ 0` this is the value of `g / k` at `x`, and otherwise it
  is `0`.
* `QuadraticForm.represents_eval_div_eval_of_isFractionRing`: its case `E = K`.
* `QuadraticForm.represents_extendScalars_of_isFractionRing`: if the generic value `ψ(T)` is a
  value of `Q` over `K(T)`, then `Q` represents every value of `ψ` over every field extension.
* `QuadraticForm.nonempty_isometry_of_isFractionRing`: for anisotropic `Q` and any `ψ`, if the
  generic value `ψ(T)` is a value of `Q` over `K(T)`, then there is an isometry from `ψ` to `Q`.
* `QuadraticForm.isRepresentedBy_iff_represents_isFractionRing`: **the representation theorem**
  for anisotropic `Q` and `ψ`, with the generic value.
* `QuadraticForm.isRepresentedBy_iff_forall_represents_extendScalars`: **the representation
  theorem** for anisotropic `Q` and `ψ`, with the nonzero values over all field extensions.

## Implementation notes

After renaming the variables to `Fin n`, the substitution principle is proved by induction on the
number of variables, as in Elman--Karpenko--Merkurjev. Write `K[t₀, …, tₙ] = A[t₀]` with
`A = K[t₁, …, tₙ]` and let `K' = Frac A`. A value of `Q` over a model of `K(t₀, …, tₙ)` is mapped
into `K'(t₀)`. By the Cassels–Pfister theorem over `K'`, a polynomial value there is the value of a
vector of polynomials in `K'[t₀]`; evaluating it at `t₀ = x₀` makes `h(x₀, t₁, …, tₙ)` a value of
`Q` over `K'`, and induction applies.

The representation theorem is proved by the same induction, for a statement with constraints:
if `Q` takes the generic value `ψ(t₀, …, tₙ)` at a vector whose polar pairings with fixed vectors
`s j` are linear forms `ℓ_j(t₀, …, tₙ)`, then a linear map `f` has `Q ∘ f = ψ` and
`b_Q(s j, f ·) = ℓ_j`. Over `K'(t₀)`, the constrained Cassels–Pfister theorem and the degree count
for anisotropic forms give a vector `w₀ + t₀ w₁` over `K'` with the same value and pairings. The
constant data of `w₁` (its value `ψ(e₀)` and pairings) are realized by a vector `u` with
coordinates in `K`, and the reflection in `w₁ - u`, defined because `Q` stays anisotropic over
`K'`, carries `w₁` to `u` and fixes every `s j`. Induction on `t₁, …, tₙ`, with `u` added to the
constraints, gives the rest of `f`. The constraints make a decomposition of `ψ` into orthogonal
blocks unnecessary.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Corollary 17.7 and Theorem 17.12.
-/

public section

open QuadraticMap Polynomial

open scoped Polynomial

namespace QuadraticForm

universe u w

variable {K : Type u} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The base case of the substitution principle: with no variables, a value of `Q` over a model of
the fraction field of `K[∅] = K` is a value of `Q`. -/
private theorem represents_eval_of_isFractionRing_zero (Q : QuadraticForm K (ι → K))
    (L : Type*) [CommRing L] [Algebra K L] [Algebra (MvPolynomial (Fin 0) K) L]
    [IsScalarTower K (MvPolynomial (Fin 0) K) L] [IsFractionRing (MvPolynomial (Fin 0) K) L]
    {h : MvPolynomial (Fin 0) K}
    (hv : ∃ v : ι → L, extendScalars L Q v = algebraMap (MvPolynomial (Fin 0) K) L h)
    (x : Fin 0 → K) : Q.Represents (MvPolynomial.eval x h) := by
  have hx : MvPolynomial.aeval x = (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toAlgHom :=
    MvPolynomial.algHom_ext finZeroElim
  have hinj : Function.Injective (MvPolynomial.aeval (R := K) x) := by
    rw [hx]
    exact (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).injective
  have hw := ((represents_iff _ _).2 hv).map_of_isFractionRing hinj
  rwa [extendScalars_self, MvPolynomial.aeval_eq_eval] at hw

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
  set A := MvPolynomial (Fin n) K
  set K' := FractionRing A
  let ψ : MvPolynomial (Fin (n + 1)) K →ₐ[K] RatFunc K' :=
    (IsScalarTower.toAlgHom K K'[X] (RatFunc K')).comp
      ((mapAlgHom (IsScalarTower.toAlgHom K A K')).comp (MvPolynomial.finSuccEquiv K n).toAlgHom)
  have hψ : Function.Injective ψ :=
    (IsFractionRing.injective K'[X] (RatFunc K')).comp
      ((map_injective _ (IsFractionRing.injective A K')).comp
        (MvPolynomial.finSuccEquiv K n).injective)
  set Q' := extendScalars K' Q
  obtain ⟨w, hw⟩ := exists_extendScalars_polynomial_eq Q'
    (h := (MvPolynomial.finSuccEquiv K n h).map (algebraMap A K')) (by
      rw [extendScalars_extendScalars]
      exact (represents_iff _ _).1 (((represents_iff _ _).2 hv).map_of_isFractionRing hψ))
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
  -- `Fin.cons a p` is defined as `fun j ↦ Fin.cases a p j`, so this is `Fin.cons_self_tail`.
  have hcases : (Fin.cases (x 0) (Fin.tail x) : Fin (n + 1) → K) = x := Fin.cons_self_tail x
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
quadratic form `Q` over a field, in every characteristic, at points over any field extension: if a
polynomial `h ∈ K[T]` in a finite family of variables `T = (t_s)_{s ∈ σ}` is a value of `Q` over a
model `L` of the rational function field `K(T)`, then for every field extension `E` of `K` and every
`x ∈ E^σ`, `h(x)` is a value of `Q` over `E`. -/
theorem represents_aeval_of_isFractionRing {σ : Type*} [Finite σ] (Q : QuadraticForm K (ι → K))
    (L : Type*) [CommRing L] [Algebra K L] [Algebra (MvPolynomial σ K) L]
    [IsScalarTower K (MvPolynomial σ K) L] [IsFractionRing (MvPolynomial σ K) L]
    {h : MvPolynomial σ K} (hv : (extendScalars L Q).Represents (algebraMap (MvPolynomial σ K) L h))
    (E : Type*) [Field E] [Algebra K E] (x : σ → E) :
    (extendScalars E Q).Represents (MvPolynomial.aeval x h) := by
  let e := Finite.equivFin σ
  set R := MvPolynomial (Fin (Nat.card σ)) E
  let f : MvPolynomial σ K →ₐ[K] FractionRing R :=
    (IsScalarTower.toAlgHom K R (FractionRing R)).comp
      ((MvPolynomial.mapAlgHom (Algebra.ofId K E)).comp (MvPolynomial.rename e))
  have hf : Function.Injective f :=
    (IsFractionRing.injective R (FractionRing R)).comp
      ((MvPolynomial.map_injective _ (algebraMap K E).injective).comp
        (MvPolynomial.rename_injective e e.injective))
  obtain ⟨w, hw⟩ := (represents_iff _ _).1 (hv.map_of_isFractionRing hf)
  have key := represents_eval_of_fractionRing (extendScalars E Q)
    (h := MvPolynomial.map (algebraMap K E) (MvPolynomial.rename e h))
    ⟨w, by rw [extendScalars_extendScalars, hw]; simp [f, R]⟩ (x ∘ e.symm)
  rwa [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, MvPolynomial.aeval_rename,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at key

/-- **The substitution principle** (Elman--Karpenko--Merkurjev, Corollary 17.7), for an arbitrary
quadratic form `Q` over a field, in every characteristic: if a polynomial `h ∈ K[T]` in a finite
family of variables `T = (t_s)_{s ∈ σ}` is a value of `Q` over a model `L` of the rational function
field `K(T)`, then `h(x)` is a value of `Q` for every `x ∈ K^σ`. This is
`represents_aeval_of_isFractionRing` with `E = K`. -/
theorem represents_eval_of_isFractionRing {σ : Type*} [Finite σ] (Q : QuadraticForm K (ι → K))
    (L : Type*) [CommRing L] [Algebra K L] [Algebra (MvPolynomial σ K) L]
    [IsScalarTower K (MvPolynomial σ K) L] [IsFractionRing (MvPolynomial σ K) L]
    {h : MvPolynomial σ K} (hv : (extendScalars L Q).Represents (algebraMap (MvPolynomial σ K) L h))
    (x : σ → K) : Q.Represents (MvPolynomial.eval x h) := by
  simpa only [extendScalars_self, MvPolynomial.aeval_eq_eval] using
    represents_aeval_of_isFractionRing Q L hv K x

/-- **The substitution principle for rational values** (Elman--Karpenko--Merkurjev,
Corollary 17.7), at points over any field extension: if `g / k`, with `g, k ∈ K[T]` in a finite
family of variables `T = (t_s)_{s ∈ σ}`, is a value of `Q` over a model `L` of the rational function
field `K(T)`, then for every field extension `E` of `K` and every `x ∈ E^σ`, `g(x) / k(x)` is a
value of `Q` over `E`. When `k(x) ≠ 0` this is the value at `x` of the rational function `g / k`;
when `k(x) = 0` it is `0`. -/
theorem represents_aeval_div_aeval_of_isFractionRing {σ : Type*} [Finite σ]
    (Q : QuadraticForm K (ι → K)) (L : Type*) [Field L] [Algebra K L] [Algebra (MvPolynomial σ K) L]
    [IsScalarTower K (MvPolynomial σ K) L] [IsFractionRing (MvPolynomial σ K) L]
    {g k : MvPolynomial σ K}
    (hv : (extendScalars L Q).Represents
      (algebraMap (MvPolynomial σ K) L g / algebraMap (MvPolynomial σ K) L k))
    (E : Type*) [Field E] [Algebra K E] (x : σ → E) :
    (extendScalars E Q).Represents (MvPolynomial.aeval x g / MvPolynomial.aeval x k) := by
  rcases eq_or_ne (MvPolynomial.aeval x k) 0 with hk | hk
  · rw [hk, div_zero]
    exact represents_zero _
  have hk' : algebraMap (MvPolynomial σ K) L k ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    rintro rfl
    exact hk (map_zero _)
  have hgk := represents_aeval_of_isFractionRing Q L (h := g * k) (by
    convert hv.smul_mul_self (algebraMap (MvPolynomial σ K) L k) using 1
    rw [smul_eq_mul, map_mul]
    field_simp) E x
  rw [← represents_mul_sq_iff _ _ (Units.mk0 _ hk), Units.val_mk0]
  convert hgk using 1
  rw [map_mul]
  field_simp

/-- **The substitution principle for rational values** (Elman--Karpenko--Merkurjev,
Corollary 17.7): if `g / k`, with `g, k ∈ K[T]` in a finite family of variables
`T = (t_s)_{s ∈ σ}`, is a value of `Q` over a model `L` of the rational function field `K(T)`, then
`g(x) / k(x)` is a value of `Q` for every `x ∈ K^σ`. When `k(x) ≠ 0` this is the value at `x` of the
rational function `g / k`; when `k(x) = 0` it is `0`. This is
`represents_aeval_div_aeval_of_isFractionRing` with `E = K`. -/
theorem represents_eval_div_eval_of_isFractionRing {σ : Type*} [Finite σ]
    (Q : QuadraticForm K (ι → K)) (L : Type*) [Field L] [Algebra K L] [Algebra (MvPolynomial σ K) L]
    [IsScalarTower K (MvPolynomial σ K) L] [IsFractionRing (MvPolynomial σ K) L]
    {g k : MvPolynomial σ K}
    (hv : (extendScalars L Q).Represents
      (algebraMap (MvPolynomial σ K) L g / algebraMap (MvPolynomial σ K) L k))
    (x : σ → K) : Q.Represents (MvPolynomial.eval x g / MvPolynomial.eval x k) := by
  simpa only [extendScalars_self, MvPolynomial.aeval_eq_eval] using
    represents_aeval_div_aeval_of_isFractionRing Q L hv K x

/-- **Generic values give all values** (Elman--Karpenko--Merkurjev, Theorem 17.12, the implication
from the generic value to the value sets): let `ψ` be a quadratic form on `K^κ`, `κ` finite, and
suppose that its generic value `ψ(T) ∈ K[T]`, `T = (t_s)_{s ∈ κ}`, is a value of `Q` over a model
`L` of `K(T)`. Then for every field extension `E` of `K`, every value of `ψ` over `E` is a value of
`Q` over `E`. -/
theorem represents_extendScalars_of_isFractionRing {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : QuadraticForm K (ι → K)} {ψ : QuadraticForm K (κ → K)} (L : Type*) [CommRing L]
    [Algebra K L] [Algebra (MvPolynomial κ K) L] [IsScalarTower K (MvPolynomial κ K) L]
    [IsFractionRing (MvPolynomial κ K) L]
    (hψ : (extendScalars L Q).Represents
      (algebraMap (MvPolynomial κ K) L (extendScalars (MvPolynomial κ K) ψ MvPolynomial.X)))
    (E : Type*) [Field E] [Algebra K E] (y : κ → E) :
    (extendScalars E Q).Represents (extendScalars E ψ y) := by
  have key := represents_aeval_of_isFractionRing Q L hψ E y
  have hyX : MvPolynomial.aeval (R := K) y ∘ MvPolynomial.X = y := funext (MvPolynomial.aeval_X y)
  rwa [map_extendScalars, hyX] at key

/-! ### The representation theorem -/

section Representation

variable {μ : Type*}

/-- The value of the extension of `P` to `K'[t]` at the linear polynomial vector `y₀ + t y₁` with
coefficients in `K'`. -/
private theorem extendScalars_polynomial_algebraMap_add_X_smul {K' : Type*} [CommRing K']
    (P : QuadraticForm K' (ι → K')) (y₀ y₁ : ι → K') :
    extendScalars K'[X] P (algebraMap K' K'[X] ∘ y₀ + (X : K'[X]) • (algebraMap K' K'[X] ∘ y₁)) =
      C (P y₀) + C (polar P y₀ y₁) * X + C (P y₁) * X ^ 2 := by
  rw [QuadraticMap.map_add (extendScalars K'[X] P), QuadraticMap.map_smul, polar_smul_right,
    extendScalars_apply_algebraMap_comp, extendScalars_apply_algebraMap_comp,
    polar_extendScalars_algebraMap_comp]
  simp only [smul_eq_mul, Polynomial.algebraMap_eq]
  ring

/-- The polar pairing of the extension of `P` to `K'[t]` of a vector with coefficients in `K'` and
the linear polynomial vector `y₀ + t y₁`. -/
private theorem polar_extendScalars_polynomial_algebraMap_add_X_smul {K' : Type*} [CommRing K']
    (P : QuadraticForm K' (ι → K')) (s y₀ y₁ : ι → K') :
    polar (extendScalars K'[X] P) (algebraMap K' K'[X] ∘ s)
        (algebraMap K' K'[X] ∘ y₀ + (X : K'[X]) • (algebraMap K' K'[X] ∘ y₁)) =
      C (polar P s y₀) + C (polar P s y₁) * X := by
  rw [polar_add_right, polar_smul_right, polar_extendScalars_algebraMap_comp,
    polar_extendScalars_algebraMap_comp]
  simp only [smul_eq_mul, Polynomial.algebraMap_eq]
  ring

/-- **A quadratic value over `K'(t)` with linear pairings is a value at a linear vector**: if an
anisotropic `P` takes the value `a₀ + a₁ t + a₂ t²` at a vector `v` over a fraction field of
`K'[t]`, with polar pairings `b₀ j + b₁ j t` against vectors `s j` with coordinates in `K'`, then
vectors `w₀, w₁` with coordinates in `K'` have `P(w₀ + t w₁) = a₀ + a₁ t + a₂ t²` and the same
pairings. -/
private theorem exists_eq_of_isFractionRing_polynomial {K' : Type*} [Field K']
    {P : QuadraticForm K' (ι → K')} (hP : P.Anisotropic) (s : μ → ι → K') (L : Type*) [CommRing L]
    [Algebra K' L] [Algebra K'[X] L] [IsScalarTower K' K'[X] L] [IsFractionRing K'[X] L]
    {a₀ a₁ a₂ : K'} {b₀ b₁ : μ → K'} {v : ι → L}
    (hv : extendScalars L P v = algebraMap K'[X] L (C a₀ + C a₁ * X + C a₂ * X ^ 2))
    (hvs : ∀ j, polar (extendScalars L P) (algebraMap K' L ∘ s j) v =
      algebraMap K'[X] L (C (b₀ j) + C (b₁ j) * X)) :
    ∃ w₀ w₁ : ι → K', P w₀ = a₀ ∧ polar P w₀ w₁ = a₁ ∧ P w₁ = a₂ ∧
      ∀ j, polar P (s j) w₀ = b₀ j ∧ polar P (s j) w₁ = b₁ j := by
  obtain ⟨w, hw, hws⟩ := exists_extendScalars_polynomial_eq_and_polar_eq hP s L hv hvs
  -- the value of `P` at `w` has degree at most two, so every coordinate of `w` is linear
  have hdeg (i : ι) : (w i).natDegree ≤ 1 := by
    have h1 := natDegree_extendScalars_polynomial hP w
    have h2 : (C a₀ + C a₁ * X + C a₂ * X ^ 2 : K'[X]).natDegree ≤ 2 := by compute_degree
    have h3 := Finset.le_sup (f := fun i ↦ (w i).natDegree) (Finset.mem_univ i)
    rw [hw] at h1
    omega
  have hw_eq : w = algebraMap K' K'[X] ∘ (fun i ↦ (w i).coeff 0) +
      (X : K'[X]) • (algebraMap K' K'[X] ∘ fun i ↦ (w i).coeff 1) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, Polynomial.algebraMap_eq,
      smul_eq_mul]
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (hdeg i)]
    ring
  rw [hw_eq, extendScalars_polynomial_algebraMap_add_X_smul] at hw
  refine ⟨fun i ↦ (w i).coeff 0, fun i ↦ (w i).coeff 1, ?_, ?_, ?_, fun j ↦ ?_⟩
  · simpa using congrArg (fun p : K'[X] ↦ p.coeff 0) hw
  · simpa using congrArg (fun p : K'[X] ↦ p.coeff 1) hw
  · simpa using congrArg (fun p : K'[X] ↦ p.coeff 2) hw
  · have hj := hws j
    rw [hw_eq, polar_extendScalars_polynomial_algebraMap_add_X_smul] at hj
    exact ⟨by simpa using congrArg (fun p : K'[X] ↦ p.coeff 0) hj,
      by simpa using congrArg (fun p : K'[X] ↦ p.coeff 1) hj⟩

/-- **Transport by a reflection**: if `w₁` and `u` have the same value under an anisotropic form
`P` and the same pairings with every `s j`, then for every `w₀` some vector has the value of `w₀`,
its pairings with every `s j`, and pairing with `u` that of `w₁` with `w₀`. -/
private theorem exists_polar_eq_of_apply_eq {K' V : Type*} [Field K'] [AddCommGroup V]
    [Module K' V] {P : QuadraticForm K' V} (hP : P.Anisotropic) (s : μ → V) {u w₁ : V}
    (hu : P w₁ = P u) (hs : ∀ j, polar P (s j) w₁ = polar P (s j) u) (w₀ : V) :
    ∃ v, P v = P w₀ ∧ (∀ j, polar P (s j) v = polar P (s j) w₀) ∧
      polar P u v = polar P w₁ w₀ := by
  by_cases h : w₁ = u
  · exact ⟨w₀, rfl, fun _ ↦ rfl, by rw [h]⟩
  -- the reflection in `w₁ - u` carries `w₁` to `u` and fixes every `s j`
  have hd : P (w₁ - u) ≠ 0 := fun h0 ↦ h (sub_eq_zero.1 (hP _ h0))
  let _ := invertibleOfNonzero hd
  have hρ := TauCeti.QuadraticMap.reflection_mem_orthogonalGroup P (w₁ - u)
  have hρs (j : μ) : TauCeti.QuadraticMap.reflection P (w₁ - u) (s j) = s j := by
    refine TauCeti.QuadraticMap.reflection_apply_of_polar_eq_zero P _ ?_
    rw [polar_sub_left, polar_comm _ w₁, polar_comm _ u, hs, sub_self]
  have hρu := TauCeti.QuadraticMap.reflection_sub_apply_eq_of_map_eq P w₁ u hu
  refine ⟨TauCeti.QuadraticMap.reflection P (w₁ - u) w₀,
    TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup hρ w₀, fun j ↦ ?_, ?_⟩
  · rw [← TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup hρ (s j) w₀, hρs]
  · rw [← TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup hρ w₁ w₀, hρu]

/-- The linear map `y ↦ (0, y)` from `Fin n → R` to `Fin (n + 1) → R`. -/
private abbrev consZero (R : Type*) [CommRing R] (n : ℕ) : (Fin n → R) →ₗ[R] Fin (n + 1) → R :=
  (0 : (Fin n → R) →ₗ[R] R).vecCons LinearMap.id

/-- Splitting off the first coordinate: the value of the extension of a form `ψ` on
`Fin (n + 1) → K` at `(t, y)` is `t² ψ(e₀) + t ∑ b_ψ(e₀, e_{i+1}) yᵢ + ψ'(y)`, where `ψ'` is the
restriction of `ψ` to the vectors with first coordinate `0`. -/
private theorem extendScalars_cons {n : ℕ} (ψ : QuadraticForm K (Fin (n + 1) → K)) (L : Type*)
    [CommRing L] [Algebra K L] (t : L) (y : Fin n → L) :
    extendScalars L ψ (Fin.cons t y) = t ^ 2 * algebraMap K L (ψ (Pi.single 0 1)) +
      t * ((algebraMap K L ∘ fun i ↦ polar ψ (Pi.single 0 1) (Pi.single i.succ 1)) ⬝ᵥ y) +
      extendScalars L (ψ.comp (consZero K n)) y := by
  have hcons : (Fin.cons t y : Fin (n + 1) → L) =
      t • (algebraMap K L ∘ Pi.single 0 1) + consZero L n y := by
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
  have hcomp : extendScalars L (ψ.comp (consZero K n)) =
      (extendScalars L ψ).comp (consZero L n) := by
    refine ((eq_extendScalars_iff L).2 fun v ↦ ?_).symm
    have hv : (Matrix.vecCons 0 (algebraMap K L ∘ v) : Fin (n + 1) → L) =
        algebraMap K L ∘ Matrix.vecCons 0 v := by
      funext i
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
    simp only [QuadraticMap.comp_apply, LinearMap.vecCons_apply, LinearMap.id_apply,
      LinearMap.zero_apply, hv, extendScalars_apply_algebraMap_comp]
  have hpolar : polar (extendScalars L ψ) (algebraMap K L ∘ Pi.single 0 1) (consZero L n y) =
      (algebraMap K L ∘ fun i ↦ polar ψ (Pi.single 0 1) (Pi.single i.succ 1)) ⬝ᵥ y := by
    rw [polar_extendScalars_algebraMap_comp_left, LinearMap.vecCons_apply, Matrix.dotProduct_cons]
    simp [Matrix.vecTail, Function.comp_def]
  rw [hcons, QuadraticMap.map_add (extendScalars L ψ), extendScalars_apply_smul_algebraMap_comp,
    polar_smul_left, hpolar, hcomp, QuadraticMap.comp_apply, smul_eq_mul]
  ring

/-- The value of the extension of `ψ` to `K'[t]` at `(t, y₀, …, y_{n-1})`, the `yᵢ` in `K'`, is a
polynomial of degree at most two in `t`. -/
private theorem extendScalars_polynomial_cons_X {n : ℕ} (ψ : QuadraticForm K (Fin (n + 1) → K))
    {K' : Type*} [CommRing K'] [Algebra K K'] (y : Fin n → K') :
    extendScalars K'[X] ψ (Fin.cons X (C ∘ y)) =
      C (extendScalars K' (ψ.comp (consZero K n)) y) +
      C ((algebraMap K K' ∘ fun i ↦ polar ψ (Pi.single 0 1) (Pi.single i.succ 1)) ⬝ᵥ y) * X +
      C (algebraMap K K' (ψ (Pi.single 0 1))) * X ^ 2 := by
  have hC : algebraMap K K'[X] = (C : K' →+* K'[X]).comp (algebraMap K K') := rfl
  rw [extendScalars_cons, hC, RingHom.coe_comp, Function.comp_assoc, ← RingHom.map_dotProduct,
    Function.comp_apply, ← extendScalars_extendScalars K'[X] (L := K'),
    ← Polynomial.algebraMap_eq, extendScalars_apply_algebraMap_comp, Polynomial.algebraMap_eq]
  ring

/-- The linear form `∑ γᵢ tᵢ` at `(t, y₀, …, y_{n-1})`, the `yᵢ` in `K'`, is a polynomial of degree
at most one in `t`. -/
private theorem dotProduct_cons_X {n : ℕ} (γ : Fin (n + 1) → K) {K' : Type*} [CommRing K']
    [Algebra K K'] (y : Fin n → K') :
    (algebraMap K K'[X] ∘ γ) ⬝ᵥ Fin.cons X (C ∘ y) =
      C ((algebraMap K K' ∘ Fin.tail γ) ⬝ᵥ y) + C (algebraMap K K' (γ 0)) * X := by
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply,
    Polynomial.algebraMap_apply, map_sum, map_mul, Fin.tail]
  ring

/-- The generic point `(t₀, …, t_{n-1})` of the model `FractionRing K[t₀, …, t_{n-1}]` of the
rational function field `K(t₀, …, t_{n-1})`. -/
private noncomputable abbrev genericPoint (K : Type*) [Field K] (n : ℕ) :
    Fin n → FractionRing (MvPolynomial (Fin n) K) :=
  algebraMap (MvPolynomial (Fin n) K) _ ∘ MvPolynomial.X

/-- Splitting off the variable `t₀`: a value `ψ(t₀, …, tₙ)` of an anisotropic `Q` over
`K(t₀, …, tₙ)`, with pairings `∑ γⱼ(i) tᵢ` against vectors `s j` with coordinates in `K`, gives
vectors `w₀, w₁` over `K(t₁, …, tₙ)` such that `w₀ + t₀ w₁` has the same value and pairings. -/
private theorem exists_eq_of_fractionRing_succ {Q : QuadraticForm K (ι → K)} (hQ : Q.Anisotropic)
    {n : ℕ} (s : μ → ι → K) (ψ : QuadraticForm K (Fin (n + 1) → K)) (γ : μ → Fin (n + 1) → K)
    (v : ι → FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hv : extendScalars _ Q v = extendScalars _ ψ (genericPoint K (n + 1)))
    (hvs : ∀ j, polar (extendScalars _ Q) (algebraMap K _ ∘ s j) v =
      (algebraMap K _ ∘ γ j) ⬝ᵥ genericPoint K (n + 1)) :
    ∃ w₀ w₁ : ι → FractionRing (MvPolynomial (Fin n) K),
      extendScalars _ Q w₀ = extendScalars _ (ψ.comp (consZero K n)) (genericPoint K n) ∧
      polar (extendScalars _ Q) w₀ w₁ = (algebraMap K _ ∘
        fun i ↦ polar ψ (Pi.single 0 1) (Pi.single i.succ 1)) ⬝ᵥ genericPoint K n ∧
      extendScalars _ Q w₁ = algebraMap K _ (ψ (Pi.single 0 1)) ∧
      ∀ j, polar (extendScalars _ Q) (algebraMap K _ ∘ s j) w₀ =
          (algebraMap K _ ∘ Fin.tail (γ j)) ⬝ᵥ genericPoint K n ∧
        polar (extendScalars _ Q) (algebraMap K _ ∘ s j) w₁ = algebraMap K _ (γ j 0) := by
  set A := MvPolynomial (Fin n) K
  set K' := FractionRing A
  set R := RatFunc K'
  -- `K[t₀, …, tₙ] = A[t₀]` embeds in `K'(t₀)`, and so does its fraction field
  let φ : MvPolynomial (Fin (n + 1)) K →ₐ[K] R :=
    (IsScalarTower.toAlgHom K K'[X] R).comp
      ((mapAlgHom (IsScalarTower.toAlgHom K A K')).comp (MvPolynomial.finSuccEquiv K n).toAlgHom)
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective K'[X] R).comp
      ((map_injective _ (IsFractionRing.injective A K')).comp
        (MvPolynomial.finSuccEquiv K n).injective)
  let Φ : FractionRing (MvPolynomial (Fin (n + 1)) K) →ₐ[K] R := IsFractionRing.liftAlgHom hφ
  -- the generic point is `(t₀, t₁, …, tₙ)` with `t₀` the variable of `K'(t₀)`
  set p : Fin (n + 1) → K'[X] := Fin.cons X (C ∘ genericPoint K n) with hp
  have hΦ : Φ ∘ genericPoint K (n + 1) = algebraMap K'[X] R ∘ p := by
    funext i
    simp only [Function.comp_apply, Φ, IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [φ, p, MvPolynomial.finSuccEquiv_X_zero]
    · simp [φ, p, MvPolynomial.finSuccEquiv_X_succ]
      -- the two sides agree up to the abbreviations `A` and `K'`
      rfl
  obtain ⟨w₀, w₁, h₀, h₀₁, h₁, hs⟩ := exists_eq_of_isFractionRing_polynomial
    ((anisotropic_extendScalars_fractionRing_mvPolynomial_iff).2 hQ) (algebraMap K K' ∘ s ·) R
    (v := Φ ∘ v) (by
      rw [extendScalars_extendScalars, ← map_extendScalars, hv, map_extendScalars, hΦ,
        ← IsScalarTower.coe_toAlgHom' K K'[X] R, ← map_extendScalars, hp,
        extendScalars_polynomial_cons_X])
    (fun j ↦ by
      have hs : algebraMap K' R ∘ (algebraMap K K' ∘ s j) = Φ ∘ (algebraMap K _ ∘ s j) := by
        funext i
        simp only [Function.comp_apply, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
      have hγ : Φ ∘ (algebraMap K _ ∘ γ j) = algebraMap K'[X] R ∘ (algebraMap K K'[X] ∘ γ j) := by
        funext i
        simp only [Function.comp_apply, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
      have hΦγ := RingHom.map_dotProduct Φ.toRingHom (algebraMap K _ ∘ γ j)
        (genericPoint K (n + 1))
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hΦγ
      rw [extendScalars_extendScalars, hs, ← map_polar_extendScalars, hvs, hΦγ, hγ, hΦ,
        ← RingHom.map_dotProduct, hp, dotProduct_cons_X])
  exact ⟨w₀, w₁, h₀, h₀₁, h₁, fun j ↦ ⟨(hs j).1, (hs j).2⟩⟩

/-- The representation theorem with linear constraints in `n` variables: if `Q` takes the generic
value `ψ(t₀, …, t_{n-1})` over `K(t₀, …, t_{n-1})` at a vector whose polar pairing with each `s j`
is `∑ γⱼ(i) tᵢ`, then some linear map `f : K^n → K^ι` has `Q ∘ f = ψ` and
`b_Q(s j, f y) = ∑ γⱼ(i) yᵢ`. -/
private def RepresentsConstrained (Q : QuadraticForm K (ι → K)) (n : ℕ) (μ : Type w) : Prop :=
  ∀ (s : μ → ι → K) (ψ : QuadraticForm K (Fin n → K)) (γ : μ → Fin n → K)
    (v : ι → FractionRing (MvPolynomial (Fin n) K)),
    extendScalars _ Q v = extendScalars _ ψ (genericPoint K n) →
    (∀ j, polar (extendScalars _ Q) (algebraMap K _ ∘ s j) v =
      (algebraMap K _ ∘ γ j) ⬝ᵥ genericPoint K n) →
    ∃ f : (Fin n → K) →ₗ[K] ι → K, (∀ y, Q (f y) = ψ y) ∧ ∀ j y, polar Q (s j) (f y) = γ j ⬝ᵥ y

/-- Descent of constant data: granted the constrained representation theorem in `n` variables, a
vector over `K(t₀, …, t_{n-1})` with value `a ∈ K` and pairings `c j ∈ K` with the `s j` may be
replaced by one with coordinates in `K`. -/
private theorem exists_apply_eq_of_fractionRing {Q : QuadraticForm K (ι → K)} {n : ℕ}
    {μ : Type w} (ih : RepresentsConstrained Q n μ) (s : μ → ι → K) {a : K} {c : μ → K}
    {w : ι → FractionRing (MvPolynomial (Fin n) K)} (hw : extendScalars _ Q w = algebraMap K _ a)
    (hws : ∀ j, polar (extendScalars _ Q) (algebraMap K _ ∘ s j) w = algebraMap K _ (c j)) :
    ∃ u : ι → K, Q u = a ∧ ∀ j, polar Q (s j) u = c j := by
  rcases n with _ | n
  · -- without variables `K(∅)` is `K`: map back along `K(∅) →ₐ[K] K`
    let g : FractionRing (MvPolynomial (Fin 0) K) →ₐ[K] K :=
      IsFractionRing.liftAlgHom (g := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toAlgHom)
        (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).injective
    have hg (x : ι → K) : g ∘ (algebraMap K _ ∘ x) = x := funext fun i ↦ g.commutes (x i)
    refine ⟨g ∘ w, ?_, fun j ↦ ?_⟩
    · rw [← extendScalars_self Q, ← map_extendScalars, hw, g.commutes, Algebra.algebraMap_self,
        RingHom.id_apply]
    · rw [← extendScalars_self Q, ← hg (s j), ← map_polar_extendScalars, hws, g.commutes,
        Algebra.algebraMap_self, RingHom.id_apply]
  · -- otherwise use `t₀ w`, a vector with value `a t₀²` and pairings `c j t₀`
    obtain ⟨f, hf, hfs⟩ := ih s (weightedSumSquares K (Pi.single 0 a))
      (fun j ↦ Pi.single 0 (c j)) (genericPoint K (n + 1) 0 • w)
      (by
        rw [QuadraticMap.map_smul, hw, extendScalars_weightedSumSquares, weightedSumSquares_apply,
          Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [hi]) (by simp)]
        simp [smul_eq_mul, mul_comm])
      (fun j ↦ by
        rw [polar_smul_right, hws]
        simp [dotProduct, Pi.single_apply, apply_ite, mul_comm])
    refine ⟨f (Pi.single 0 1), ?_, fun j ↦ ?_⟩
    · simp [hf, weightedSumSquares_apply, Pi.single_apply]
    · simp [hfs]

/-- The inductive step of the constrained representation theorem. -/
private theorem representsConstrained_succ {Q : QuadraticForm K (ι → K)} (hQ : Q.Anisotropic)
    {n : ℕ} (ih : ∀ μ : Type w, RepresentsConstrained Q n μ) (μ : Type w) :
    RepresentsConstrained Q (n + 1) μ := by
  intro s ψ γ v hv hvs
  obtain ⟨w₀, w₁, hw₀, hw₀₁, hw₁, hws⟩ := exists_eq_of_fractionRing_succ hQ s ψ γ v hv hvs
  -- a vector `u` with coordinates in `K` with the value and pairings of `w₁`
  obtain ⟨u, hu, hus⟩ := exists_apply_eq_of_fractionRing (ih μ) s hw₁ fun j ↦ (hws j).2
  -- move `w₁` to `u` by a reflection
  obtain ⟨v', hv', hv's, hv'u⟩ := exists_polar_eq_of_apply_eq
    ((anisotropic_extendScalars_fractionRing_mvPolynomial_iff).2 hQ) (algebraMap K _ ∘ s ·)
    (u := algebraMap K _ ∘ u) (w₁ := w₁)
    (by rw [hw₁, extendScalars_apply_algebraMap_comp, hu])
    (fun j ↦ by rw [(hws j).2, polar_extendScalars_algebraMap_comp, hus]) w₀
  -- the remaining variables, with the extra constraint coming from `u`
  obtain ⟨f', hf', hf's⟩ := ih (Option μ) (fun o ↦ o.elim u s) (ψ.comp (consZero K n))
    (fun o ↦ o.elim (fun i ↦ polar ψ (Pi.single 0 1) (Pi.single i.succ 1)) fun j ↦ Fin.tail (γ j))
    v' (hv'.trans hw₀) (by
      rintro (_ | j)
      · simpa [hv'u, polar_comm _ w₁] using hw₀₁
      · simpa [hv's j] using (hws j).1)
  have htail (y : Fin (n + 1) → K) : LinearMap.funLeft K K Fin.succ y = Fin.tail y := rfl
  refine ⟨(LinearMap.proj 0).smulRight u + f' ∘ₗ LinearMap.funLeft K K Fin.succ, fun y ↦ ?_,
    fun j y ↦ ?_⟩
  · have h := extendScalars_cons ψ K (y 0) (Fin.tail y)
    simp only [Fin.cons_self_tail, extendScalars_self, Algebra.algebraMap_self, RingHom.coe_id,
      Function.id_comp, RingHom.id_apply] at h
    have hfu : ∀ y', polar Q u (f' y') =
        (fun i ↦ polar ψ (Pi.single 0 1) (Pi.single i.succ 1)) ⬝ᵥ y' := hf's none
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      LinearMap.comp_apply, htail]
    rw [h, QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_smul_left, hu, hf', hfu,
      smul_eq_mul, smul_eq_mul]
    ring
  · have hfs : ∀ y', polar Q (s j) (f' y') = Fin.tail (γ j) ⬝ᵥ y' := hf's (some j)
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      LinearMap.comp_apply, htail, polar_add_right, polar_smul_right, hus, hfs, smul_eq_mul]
    simp [dotProduct, Fin.sum_univ_succ, Fin.tail, mul_comm]

/-- **The constrained representation theorem**, by induction on the number of variables. -/
private theorem representsConstrained {Q : QuadraticForm K (ι → K)} (hQ : Q.Anisotropic)
    (n : ℕ) (μ : Type w) : RepresentsConstrained Q n μ := by
  induction n generalizing μ with
  | zero =>
    intro s ψ γ v _ _
    refine ⟨0, fun y ↦ ?_, fun j y ↦ ?_⟩
    · rw [Subsingleton.elim y 0, map_zero, QuadraticMap.map_zero, QuadraticMap.map_zero]
    · simp
  | succ n ih => exact representsConstrained_succ hQ ih μ

/-- The representation theorem in coordinates relabelled along `Fintype.equivFin`: if `Q` is
anisotropic and represents `ψ(t ∘ e)` over `K(t₀, …, t_{N-1})`, `N = card κ`, then there is an
isometry from `ψ` to `Q`. -/
private theorem nonempty_isometry_of_represents_fractionRing {κ : Type*} [Fintype κ]
    [DecidableEq κ] {Q : QuadraticForm K (ι → K)} (hQ : Q.Anisotropic)
    {ψ : QuadraticForm K (κ → K)}
    (h : (extendScalars _ Q).Represents
      (extendScalars _ ψ (genericPoint K (Fintype.card κ) ∘ Fintype.equivFin κ))) :
    Nonempty (ψ →qᵢ Q) := by
  set e := Fintype.equivFin κ
  obtain ⟨v, hv⟩ := (represents_iff _ _).1 h
  obtain ⟨f, hf, -⟩ := representsConstrained hQ _ Empty Empty.elim
    (ψ.comp (LinearEquiv.funCongrLeft K K e).toLinearMap) Empty.elim v
    -- `funCongrLeft e x` is `x ∘ e` by definition
    (by rw [hv, extendScalars_comp_funCongrLeft]; rfl) Empty.rec
  exact ⟨(QuadraticMap.Isometry.mk f hf).comp
    (ψ.isometryEquivOfCompLinearEquiv (LinearEquiv.funCongrLeft K K e)).toIsometry⟩

/-- **Generic values give isometries** (Elman--Karpenko--Merkurjev, Theorem 17.12, the implication
from the generic value to the subform): let `Q` be anisotropic and `ψ` any quadratic form on
`K^κ`, `κ` finite. If the generic value `ψ(T) ∈ K[T]`, `T = (t_s)_{s ∈ κ}`, is a value of `Q` over a
model `L` of `K(T)`, then there is an isometry from `ψ` to `Q`. It is injective when `ψ` is
anisotropic (`QuadraticForm.isRepresentedBy_iff_represents_isFractionRing`). -/
theorem nonempty_isometry_of_isFractionRing {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : QuadraticForm K (ι → K)} (hQ : Q.Anisotropic) {ψ : QuadraticForm K (κ → K)} (L : Type*)
    [CommRing L] [Algebra K L] [Algebra (MvPolynomial κ K) L]
    [IsScalarTower K (MvPolynomial κ K) L] [IsFractionRing (MvPolynomial κ K) L]
    (hψ : (extendScalars L Q).Represents
      (algebraMap (MvPolynomial κ K) L (extendScalars (MvPolynomial κ K) ψ MvPolynomial.X))) :
    Nonempty (ψ →qᵢ Q) := by
  set e := Fintype.equivFin κ
  set M := FractionRing (MvPolynomial (Fin (Fintype.card κ)) K)
  let ρ : MvPolynomial κ K →ₐ[K] M :=
    (IsScalarTower.toAlgHom K (MvPolynomial (Fin (Fintype.card κ)) K) M).comp
      (MvPolynomial.rename e)
  have hρ : Function.Injective ρ :=
    (IsFractionRing.injective _ M).comp (MvPolynomial.rename_injective e e.injective)
  have h := hψ.map_of_isFractionRing hρ
  rw [map_extendScalars] at h
  refine nonempty_isometry_of_represents_fractionRing hQ ?_
  convert h using 2
  funext k
  simp [ρ, genericPoint, e]
  -- the two sides agree up to the abbreviation `M`
  rfl

/-- **The representation theorem, generic value form** (Elman--Karpenko--Merkurjev,
Theorem 17.12), in every characteristic: for anisotropic quadratic forms `Q` on `K^ι` and `ψ` on
`K^κ`, `ι` and `κ` finite, `ψ` is isometric to a subform of `Q` exactly when the generic value
`ψ(T) ∈ K[T]`, `T = (t_s)_{s ∈ κ}`, is a value of `Q` over a model `L` of `K(T)`. In particular
`ψ` then has dimension at most that of `Q` (`QuadraticMap.IsRepresentedBy.finrank_le`). -/
theorem isRepresentedBy_iff_represents_isFractionRing {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : QuadraticForm K (ι → K)} (hQ : Q.Anisotropic) {ψ : QuadraticForm K (κ → K)}
    (hψ : ψ.Anisotropic) (L : Type*) [CommRing L] [Algebra K L] [Algebra (MvPolynomial κ K) L]
    [IsScalarTower K (MvPolynomial κ K) L] [IsFractionRing (MvPolynomial κ K) L] :
    ψ.IsRepresentedBy Q ↔ (extendScalars L Q).Represents
      (algebraMap (MvPolynomial κ K) L (extendScalars (MvPolynomial κ K) ψ MvPolynomial.X)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨f, -, hf⟩ := (isRepresentedBy_iff _ _).1 h
    rw [← IsScalarTower.coe_toAlgHom' K (MvPolynomial κ K) L, map_extendScalars]
    exact (QuadraticMap.Isometry.mk f hf).represents_extendScalars L _
  · obtain ⟨f⟩ := nonempty_isometry_of_isFractionRing hQ L h
    exact (isRepresentedBy_iff _ _).2
      ⟨f.toLinearMap, f.injective_of_radical_eq_bot hψ.radical_eq_bot, f.map_app⟩

/-- **The representation theorem** (Elman--Karpenko--Merkurjev, Theorem 17.12), in every
characteristic: for anisotropic quadratic forms `ψ` on `K^κ` and `Q` on `K^ι`, `κ` and `ι` finite,
`ψ` is isometric to a subform of `Q` exactly when every nonzero value of `ψ` over every field
extension `E` of `K` is a value of `Q` over `E`. The zero-dimensional `ψ` satisfies both sides. -/
theorem isRepresentedBy_iff_forall_represents_extendScalars {κ : Type*} [Fintype κ]
    [DecidableEq κ] {ψ : QuadraticForm K (κ → K)} {Q : QuadraticForm K (ι → K)}
    (hψ : ψ.Anisotropic) (hQ : Q.Anisotropic) :
    ψ.IsRepresentedBy Q ↔ ∀ (E : Type u) [Field E] [Algebra K E] (c : E), c ≠ 0 →
      (extendScalars E ψ).Represents c → (extendScalars E Q).Represents c := by
  refine ⟨fun h E _ _ c _ hc ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨f, -, hf⟩ := (isRepresentedBy_iff _ _).1 h
    obtain ⟨y, rfl⟩ := (represents_iff _ _).1 hc
    exact (QuadraticMap.Isometry.mk f hf).represents_extendScalars E y
  -- the generic value over `K(t₀, …, t_{N-1})`, `N = card κ`, in coordinates relabelled to `Fin N`
  obtain ⟨f⟩ := nonempty_isometry_of_represents_fractionRing hQ (ψ := ψ) (by
    by_cases hc : extendScalars _ ψ (genericPoint K (Fintype.card κ) ∘ Fintype.equivFin κ) = 0
    · rw [hc]
      exact represents_zero _
    · exact h _ _ hc ((represents_iff _ _).2 (Set.mem_range_self _)))
  exact (isRepresentedBy_iff _ _).2
    ⟨f.toLinearMap, f.injective_of_radical_eq_bot hψ.radical_eq_bot, f.map_app⟩

end Representation

end QuadraticForm
