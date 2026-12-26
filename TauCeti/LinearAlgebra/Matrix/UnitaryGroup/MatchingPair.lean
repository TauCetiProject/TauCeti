/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Algebra.Algebra.IdempotentCut
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Splitting
public import TauCeti.Algebra.Star.RootQuotient
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Map
public import Mathlib.RingTheory.Norm.Defs
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Star.RootQuotient.Charpoly
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Norm.NonZeroDivisors

/-!
# Norm roots, matching pairs and split cocycles for unitary matrices

Let `R` be a commutative ring with involution, `σ` a ring endomorphism of `R` commuting with
`star`, `q` a length and `u : R`. On the unitary group of `Matrix n n R`, `σ` acts entrywise
(`Matrix.unitaryMap`), and `N` denotes the twisted norm of length `q` of this action. An element of
twisted norm `γ` is produced as a root quotient `a * z(γ)ᴴ = z(γ)` (`Polynomial.IsRootQuotient`)
of a polynomial `z` attached to the characteristic polynomial of `γ`; the element `u` records where
this is required, with the conditions multiplied by `u` or by `1 - u`.

## Main definitions

* `Matrix.IsNormRoot n σ q u D P z`: `z` is a norm root for `P`: `(1 - u) • z = (1 - u) • 1`, and
  for every unitary `γ` with characteristic polynomial `P`, the determinant of `z(B)` lies in
  `D ≤ Rˣ` at every square matrix root `B` of `P`, and `1 + u • (γ - 1)` is a root quotient at `γ`
  of the twisted norm of `z` under `σ` on coefficients.
* `Matrix.IsMatchingPair hσ q u D j K f φ`: the functions `f` on `A` and `φ` on the unitary group
  match: `φ` is invariant under the twisted conjugation `δ ↦ k⁻¹ * δ * σ(k)` by `K`, and every
  `σ`-fixed characteristic polynomial of some `j g` with `f g ≠ 0` or of some `N δ` with
  `φ δ ≠ 0` has a norm root `z` such that the unitary root quotients `a` of `u • z` at each
  unitary `γ` with that characteristic polynomial compare `f` and `φ`.
* `Matrix.unitaryCuts hu`: the cuts `IsIdempotentElem.cut` at `u` (index `true`) and at `1 - u`
  (index `false`) of a unitary matrix, where the cut of `g` at `e` is `e • g + (1 - e) • 1`, which
  is `g` where `e` is `1` and `1` where `e` is `0`. The cocycles of a subgroup `K` split on the
  support of `u` when
  `MonoidHom.TwistedCocycleSplitsOn (unitaryCuts hu) (unitaryMap σ hσ) q {true} K`, which
  `Matrix.twistedCocycleSplitsOn_unitaryCuts_iff` unfolds.

## Main results

* `Matrix.isNormRoot_iff`, `Matrix.isMatchingPair_iff`: the defining conditions of norm roots and
  matching pairs, with projections such as `Matrix.IsNormRoot.isRootQuotient` and
  `Matrix.IsMatchingPair.invariant`.
* `Matrix.IsMatchingPair.of_support_subset`: functions `f`, `φ` supported in the supports of a
  matching pair `f₀`, `φ₀`, with `φ` invariant under twisted conjugation by `K`, and agreeing where
  `j g` is the twisted norm of `a` and `f₀ g = φ₀ a ≠ 0`, form a matching pair.
* `Matrix.IsNormRoot.dvd_sub_pow`: for a norm root `z` with `u = 1` and a unitary `γ` with
  characteristic polynomial `P`, `P` divides a power of `X * N'(v) - N`, where `N` is the twisted
  norm of `z`, `N'` has conjugated coefficients and `v(γ) = γ⁻¹`.
* `Matrix.IsNormRoot.exists_mem_eq_norm_aeval`, `Matrix.IsNormRoot.isCoprime`,
  `Matrix.IsNormRoot.isUnit_aeval`: for a norm root `z` for `P`, if some unitary `γ` has
  characteristic polynomial `P`, then at a root `a` of `P` in a finite free algebra the norm of
  `z(a)` lies in `D`; so `z` is coprime to `P`, and `z(a)` is a unit at a root `a` of `P` in any
  algebra.
* `Matrix.unitaryCuts_unitaryMap`: if `σ` fixes `u`, the cuts at `u` and at `1 - u` commute with
  the entrywise action of `σ`.
* `Matrix.twistedCocycleSplitsOn_unitaryCuts_iff`: for a monoid endomorphism `τ` of the unitary
  group, `MonoidHom.TwistedCocycleSplitsOn (unitaryCuts hu) τ q {true} K` holds exactly when every
  `s ∈ K` with `τ.twistedNorm q s = 1` has `t ∈ K` with `(1 - u) • t = (1 - u) • 1` and
  `u • (t⁻¹ * s * τ t) = u • 1`.
* `Matrix.isNormRoot_X_add_one`: `X + 1` is a norm root, with `q = 1`, `u = 1` and `D = ⊤`, for
  every `P` coprime to `X + 1`.
* `Matrix.isMatchingPair_id_self`: with `q = 1`, `u = 1`, `D = ⊤` and `j = id`, a function `φ`
  invariant under the twisted conjugation by `K`, supported on unitaries whose characteristic
  polynomial is coprime to `X + 1`, forms a matching pair with itself.

## Provenance

Ported from `New.IsNormRoot`, `New.IsMatchingPair` and `New.CocyclesSplit` in
`src/Lib/GaloisRep/BaseChange/Defs.lean` of the Riemann Hypothesis repository
(<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0,
descended from <https://github.com/lsernau/grh-lean>). Here the unitary group is `unitary` of the
matrix ring, the values of `f` and `φ` lie in any type with a zero, and the split cocycles are an
instance of `MonoidHom.TwistedCocycleSplitsOn`.

`Matrix.IsNormRoot.dvd_sub_pow` and `Matrix.IsNormRoot.exists_mem_eq_norm_aeval` are adapted from
`New.IsNormRoot.dvd_pow_of_charpoly_eq` and `exists_mem_coe_eq_norm_aeval_of_forall_det_aeval_mem`
in `src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of the same repository and commit;
`Matrix.IsNormRoot.isCoprime` and `Matrix.IsNormRoot.isUnit_aeval` are a step of
`New.exists_global_root` there. `Matrix.IsMatchingPair.of_support_subset` is a step of
`New.isMatchingPairAbove_inflateConj` in `src/Lib/GaloisRep/BaseChange/ShintaniLift.lean` of the
same repository and commit.
-/

public section

open Polynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]

variable (n) in
/-- `z` is a **norm root** for `P`, with `σ`, the length `q`, `u` and `D ≤ Rˣ`, if
`(1 - u) • z = (1 - u) • 1`, and every unitary `γ` with characteristic polynomial `P` has:
`det z(B)` is the value of a unit in `D` for every square matrix `B` with `P(B) = 0`, and
`1 + u • (γ - 1)` is a root quotient at `γ` of the twisted norm of length `q` of `z` under `σ` on
coefficients. -/
def IsNormRoot (σ : R →+* R) (q : ℕ) (u : R) (D : Subgroup Rˣ) (P z : R[X]) : Prop :=
  (1 - u) • z = (1 - u) • 1 ∧
  ∀ γ : unitary (Matrix n n R), (γ : Matrix n n R).charpoly = P →
    (∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) R), aeval B P = 0 →
      ∃ d ∈ D, (d : R) = (aeval B z).det) ∧
    IsRootQuotient (MonoidHom.twistedNorm (mapRingHom σ : R[X] →* R[X]) q z)
      (γ : Matrix n n R) (1 + u • ((γ : Matrix n n R) - 1))

/-- The defining conditions of a norm root. -/
theorem isNormRoot_iff {σ : R →+* R} {q : ℕ} {u : R} {D : Subgroup Rˣ} {P z : R[X]} :
    IsNormRoot n σ q u D P z ↔
      (1 - u) • z = (1 - u) • 1 ∧
      ∀ γ : unitary (Matrix n n R), (γ : Matrix n n R).charpoly = P →
        (∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) R), aeval B P = 0 →
          ∃ d ∈ D, (d : R) = (aeval B z).det) ∧
        IsRootQuotient (MonoidHom.twistedNorm (mapRingHom σ : R[X] →* R[X]) q z)
          (γ : Matrix n n R) (1 + u • ((γ : Matrix n n R) - 1)) :=
  Iff.rfl

namespace IsNormRoot

variable {σ : R →+* R} {q : ℕ} {u : R} {D : Subgroup Rˣ} {P z : R[X]}

/-- A norm root `z` satisfies `(1 - u) • z = (1 - u) • 1`. -/
theorem one_sub_smul_eq (hz : IsNormRoot n σ q u D P z) : (1 - u) • z = (1 - u) • 1 :=
  hz.1

/-- If some unitary matrix has characteristic polynomial `P`, then for a norm root `z` for `P`,
`det z(B)` is the value of a unit in `D` at every square matrix root `B` of `P`. -/
theorem exists_mem_eq_det (hz : IsNormRoot n σ q u D P z) {γ : unitary (Matrix n n R)}
    (hγ : (γ : Matrix n n R).charpoly = P) {k : ℕ} {B : Matrix (Fin k) (Fin k) R}
    (hB : aeval B P = 0) : ∃ d ∈ D, (d : R) = (aeval B z).det :=
  (hz.2 γ hγ).1 k B hB

/-- For a norm root `z` for `P` and a unitary `γ` with characteristic polynomial `P`,
`1 + u • (γ - 1)` is a root quotient at `γ` of the twisted norm of `z`. -/
theorem isRootQuotient (hz : IsNormRoot n σ q u D P z) {γ : unitary (Matrix n n R)}
    (hγ : (γ : Matrix n n R).charpoly = P) :
    IsRootQuotient (MonoidHom.twistedNorm (mapRingHom σ : R[X] →* R[X]) q z)
      (γ : Matrix n n R) (1 + u • ((γ : Matrix n n R) - 1)) :=
  (hz.2 γ hγ).2

/-- Let `z` be a norm root for `P` with `u = 1`, `γ` a unitary matrix with characteristic
polynomial `P`, and `v(γ) = γ⁻¹`. Then `P` divides a power of `X * N'(v) - N`, where `N` is the
twisted norm of `z` and `N'` is `N` with conjugated coefficients. -/
theorem dvd_sub_pow (hz : IsNormRoot n σ q 1 D P z) {γ : unitary (Matrix n n R)}
    (hγ : (γ : Matrix n n R).charpoly = P) {v : R[X]}
    (hv : aeval (γ : Matrix n n R) v * γ = 1) :
    P ∣ (X * ((MonoidHom.twistedNorm (mapRingHom σ : R[X] →* R[X]) q z).map
      (starRingEnd R)).comp v - MonoidHom.twistedNorm (mapRingHom σ : R[X] →* R[X]) q z) ^
        Fintype.card n := by
  rw [← hγ]
  refine IsRootQuotient.charpoly_dvd_pow ?_ hv (by simpa using hz.isRootQuotient hγ)
  simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem γ.prop

/-- Let `z` be a norm root for `P` and `γ` a unitary matrix with characteristic polynomial `P`.
For a finite free algebra `A` over `R` and `a ∈ A` with `P(a) = 0`, the norm of `z(a)` from `A`
to `R` lies in `D`. -/
theorem exists_mem_eq_norm_aeval {A : Type*} [Ring A] [Algebra R A]
    [Module.Free R A] [Module.Finite R A] (hz : IsNormRoot n σ q u D P z)
    {γ : unitary (Matrix n n R)} (hγ : (γ : Matrix n n R).charpoly = P) {a : A}
    (ha : aeval a P = 0) : ∃ d ∈ D, (d : R) = Algebra.norm R (aeval a z) := by
  cases subsingleton_or_nontrivial R
  · exact ⟨1, D.one_mem, Subsingleton.elim _ _⟩
  -- Apply the condition on determinants to the matrix of multiplication by `a`.
  let b := Module.finBasis R A
  obtain ⟨d, hd, hd_det⟩ := hz.exists_mem_eq_det hγ (B := Algebra.leftMulMatrix b a)
    (by rw [aeval_algHom_apply, ha, map_zero])
  refine ⟨d, hd, ?_⟩
  rw [Algebra.norm_eq_matrix_det b, ← aeval_algHom_apply]
  exact hd_det

/-- Let `z` be a norm root for `P` and `γ` a unitary matrix with characteristic polynomial `P`.
Then `z` and `P` are coprime. -/
theorem isCoprime (hz : IsNormRoot n σ q u D P z) {γ : unitary (Matrix n n R)}
    (hγ : (γ : Matrix n n R).charpoly = P) : IsCoprime z P := by
  -- `P` is monic, so `R[X]/(P)` is finite free and the norm of `z` at its root is a unit.
  have hP : P.Monic := hγ ▸ charpoly_monic _
  have := hP.free_adjoinRoot
  have := hP.finite_adjoinRoot
  obtain ⟨d, -, hd⟩ := hz.exists_mem_eq_norm_aeval hγ (a := AdjoinRoot.root P)
    (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  have hu := Algebra.isUnit_norm_iff.mp (hd ▸ d.isUnit)
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.isUnit_mk_iff_isCoprime] at hu
  exact hu.symm

/-- Let `z` be a norm root for `P` and `γ` a unitary matrix with characteristic polynomial `P`.
For an algebra `A` over `R` and `a ∈ A` with `P(a) = 0`, `z(a)` is a unit. -/
theorem isUnit_aeval {A : Type*} [Semiring A] [Algebra R A] (hz : IsNormRoot n σ q u D P z)
    {γ : unitary (Matrix n n R)} (hγ : (γ : Matrix n n R).charpoly = P) {a : A}
    (ha : aeval a P = 0) : IsUnit (aeval a z) :=
  isUnit_aeval_of_isCoprime ha (hz.isCoprime hγ).symm

end IsNormRoot

/-- The functions `f` on `A` and `φ` on the unitary group form a **matching pair**, for
`j : A → unitary (Matrix n n R)`, a subgroup `K`, the twisted norm `N` of length `q` of
`unitaryMap σ hσ`, `u` and `D`, if `φ` is invariant under `δ ↦ k⁻¹ * δ * σ(k)` for `k ∈ K`, and
every `σ`-fixed characteristic polynomial `P` of some `j g` with `f g ≠ 0` or of some `N δ` with
`φ δ ≠ 0` has a norm root `z` (`Matrix.IsNormRoot`) such that for all unitary `γ` with
characteristic polynomial `P` and every unitary root quotient `a` of `u • z` at `γ`: `f g = φ a`
whenever `j g = γ = N a`, and `a⁻¹ * δ ∈ K` whenever `N δ = γ` and `φ δ ≠ 0`. -/
def IsMatchingPair {σ : R →+* R} (hσ : ∀ x, σ (star x) = star (σ x)) (q : ℕ) (u : R)
    (D : Subgroup Rˣ) {A M : Type*} [Zero M] (j : A → unitary (Matrix n n R))
    (K : Subgroup (unitary (Matrix n n R))) (f : A → M) (φ : unitary (Matrix n n R) → M) :
    Prop :=
  (∀ k ∈ K, ∀ δ, φ (k⁻¹ * δ * unitaryMap σ hσ k) = φ δ) ∧
  ∀ P ∈ (fun g : unitary (Matrix n n R) ↦ (g : Matrix n n R).charpoly) ''
      (j '' Function.support f ∪ (unitaryMap σ hσ).twistedNorm q '' Function.support φ),
    P.map σ = P → ∃ z : R[X], IsNormRoot n σ q u D P z ∧
      ∀ γ a : unitary (Matrix n n R), (γ : Matrix n n R).charpoly = P →
        IsRootQuotient (u • z) (γ : Matrix n n R) (a : Matrix n n R) →
        (∀ g, j g = γ → (unitaryMap σ hσ).twistedNorm q a = γ → f g = φ a) ∧
        ∀ δ, (unitaryMap σ hσ).twistedNorm q δ = γ → φ δ ≠ 0 → a⁻¹ * δ ∈ K

/-- The defining conditions of a matching pair. -/
theorem isMatchingPair_iff {σ : R →+* R} {hσ : ∀ x, σ (star x) = star (σ x)} {q : ℕ} {u : R}
    {D : Subgroup Rˣ} {A M : Type*} [Zero M] {j : A → unitary (Matrix n n R)}
    {K : Subgroup (unitary (Matrix n n R))} {f : A → M} {φ : unitary (Matrix n n R) → M} :
    IsMatchingPair hσ q u D j K f φ ↔
      (∀ k ∈ K, ∀ δ, φ (k⁻¹ * δ * unitaryMap σ hσ k) = φ δ) ∧
      ∀ P ∈ (fun g : unitary (Matrix n n R) ↦ (g : Matrix n n R).charpoly) ''
          (j '' Function.support f ∪ (unitaryMap σ hσ).twistedNorm q '' Function.support φ),
        P.map σ = P → ∃ z : R[X], IsNormRoot n σ q u D P z ∧
          ∀ γ a : unitary (Matrix n n R), (γ : Matrix n n R).charpoly = P →
            IsRootQuotient (u • z) (γ : Matrix n n R) (a : Matrix n n R) →
            (∀ g, j g = γ → (unitaryMap σ hσ).twistedNorm q a = γ → f g = φ a) ∧
            ∀ δ, (unitaryMap σ hσ).twistedNorm q δ = γ → φ δ ≠ 0 → a⁻¹ * δ ∈ K :=
  Iff.rfl

namespace IsMatchingPair

variable {σ : R →+* R} {hσ : ∀ x, σ (star x) = star (σ x)} {q : ℕ} {u : R} {D : Subgroup Rˣ}
  {A M : Type*} [Zero M] {j : A → unitary (Matrix n n R)} {K : Subgroup (unitary (Matrix n n R))}
  {f : A → M} {φ : unitary (Matrix n n R) → M}

/-- In a matching pair, `φ` is invariant under the twisted conjugation `δ ↦ k⁻¹ * δ * σ(k)` by
`k ∈ K`. -/
theorem invariant (h : IsMatchingPair hσ q u D j K f φ) {k : unitary (Matrix n n R)} (hk : k ∈ K)
    (δ : unitary (Matrix n n R)) : φ (k⁻¹ * δ * unitaryMap σ hσ k) = φ δ :=
  h.1 k hk δ

/-- In a matching pair, every `σ`-fixed characteristic polynomial `P` of some `j g` with
`f g ≠ 0` or of some `N δ` with `φ δ ≠ 0` has a norm root `z` such that the unitary root
quotients `a` of `u • z` at each unitary `γ` with characteristic polynomial `P` compare `f` and
`φ`. -/
theorem exists_isNormRoot (h : IsMatchingPair hσ q u D j K f φ) {P : R[X]}
    (hP : P ∈ (fun g : unitary (Matrix n n R) ↦ (g : Matrix n n R).charpoly) ''
      (j '' Function.support f ∪ (unitaryMap σ hσ).twistedNorm q '' Function.support φ))
    (hPσ : P.map σ = P) :
    ∃ z : R[X], IsNormRoot n σ q u D P z ∧
      ∀ γ a : unitary (Matrix n n R), (γ : Matrix n n R).charpoly = P →
        IsRootQuotient (u • z) (γ : Matrix n n R) (a : Matrix n n R) →
        (∀ g, j g = γ → (unitaryMap σ hσ).twistedNorm q a = γ → f g = φ a) ∧
        ∀ δ, (unitaryMap σ hσ).twistedNorm q δ = γ → φ δ ≠ 0 → a⁻¹ * δ ∈ K :=
  h.2 P hP hPσ

/-- **Matching pairs with smaller supports.** Let `f₀`, `φ₀` be a matching pair and let `f`, `φ`
be supported in the supports of `f₀` and `φ₀`, with `φ` invariant under twisted conjugation by
`K`. If `f g = φ a` whenever `j g` is the twisted norm of `a` and `f₀ g = φ₀ a ≠ 0`, then `f`, `φ`
form a matching pair: the norm roots of `f₀`, `φ₀` serve. -/
theorem of_support_subset {M₀ : Type*} [Zero M₀] {f₀ : A → M₀} {φ₀ : unitary (Matrix n n R) → M₀}
    (h : IsMatchingPair hσ q u D j K f₀ φ₀)
    (hf : Function.support f ⊆ Function.support f₀)
    (hφ : Function.support φ ⊆ Function.support φ₀)
    (hinv : ∀ k ∈ K, ∀ δ, φ (k⁻¹ * δ * unitaryMap σ hσ k) = φ δ)
    (hval : ∀ g a, j g = (unitaryMap σ hσ).twistedNorm q a → f₀ g = φ₀ a → f₀ g ≠ 0 →
      f g = φ a) :
    IsMatchingPair hσ q u D j K f φ := by
  refine isMatchingPair_iff.2 ⟨hinv, fun P hP hPσ ↦ ?_⟩
  obtain ⟨z, hz, hz'⟩ := h.exists_isNormRoot ((Set.image_mono (Set.union_subset_union
    (Set.image_mono hf) (Set.image_mono hφ))) hP) hPσ
  refine ⟨z, hz, fun γ a hγ ha ↦ ⟨fun g hg hga ↦ ?_, fun δ hδ hφδ ↦ (hz' γ a hγ ha).2 δ hδ
    (hφ hφδ)⟩⟩
  have h₀ := (hz' γ a hγ ha).1 g hg hga
  by_cases hf₀ : f₀ g = 0
  · rw [Function.notMem_support.1 fun h ↦ hf h hf₀,
      Function.notMem_support.1 fun h ↦ hφ h (h₀ ▸ hf₀)]
  · exact hval g a (hg.trans hga.symm) h₀ hf₀

end IsMatchingPair

/-- `X + 1` is a norm root, with `q = 1`, `u = 1` and `D = ⊤`, for every `P` coprime to `X + 1`
(equivalently, `P(-1)` is a unit, by `Polynomial.isCoprime_X_sub_C_iff_isUnit_eval`). -/
theorem isNormRoot_X_add_one (σ : R →+* R) {P : R[X]} (hP : IsCoprime P (X + 1)) :
    IsNormRoot n σ 1 1 ⊤ P (X + 1) := by
  refine isNormRoot_iff.2 ⟨by simp, fun γ _ ↦ ⟨fun k B hB ↦ ?_, ?_⟩⟩
  · obtain ⟨d, hd⟩ := (isUnit_iff_isUnit_det _).1 (isUnit_aeval_of_isCoprime hB hP)
    exact ⟨d, Subgroup.mem_top d, hd⟩
  · simp only [MonoidHom.twistedNorm_succ, MonoidHom.twistedNorm_zero, map_one, mul_one,
      one_smul, add_sub_cancel, isRootQuotient_iff, map_add, aeval_X, star_add, star_one,
      mul_add, add_comm]
    rw [Unitary.mul_star_self_of_mem γ.property]

/-- With `q = 1`, `u = 1`, `D = ⊤` and `j = id`, a function `φ` on the unitary group forms a
matching pair with itself if it is invariant under the twisted conjugation by `K` and the
characteristic polynomial of every `δ` with `φ δ ≠ 0` is coprime to `X + 1`. -/
theorem isMatchingPair_id_self {σ : R →+* R} (hσ : ∀ x, σ (star x) = star (σ x)) {M : Type*}
    [Zero M] {K : Subgroup (unitary (Matrix n n R))} {φ : unitary (Matrix n n R) → M}
    (hK : ∀ k ∈ K, ∀ δ, φ (k⁻¹ * δ * unitaryMap σ hσ k) = φ δ)
    (hφ : ∀ δ, φ δ ≠ 0 → IsCoprime (δ : Matrix n n R).charpoly (X + 1)) :
    IsMatchingPair hσ 1 1 ⊤ id K φ φ := by
  have hN : ∀ δ : unitary (Matrix n n R), (unitaryMap σ hσ).twistedNorm 1 δ = δ := fun δ ↦ by
    simp
  refine isMatchingPair_iff.2 ⟨hK, ?_⟩
  rintro P hPmem -
  simp only [Set.image_id, hN, Set.image_id', Set.union_self, Set.mem_image] at hPmem
  obtain ⟨δ, hδ, rfl⟩ := hPmem
  have hz := isNormRoot_X_add_one (n := n) σ (hφ δ hδ)
  refine ⟨X + 1, hz, fun γ a hγ ha ↦ ?_⟩
  have hu : IsUnit (aeval (γ : Matrix n n R) (X + 1 : R[X])) :=
    isUnit_aeval_of_isCoprime (by rw [← hγ]; exact aeval_self_charpoly _) (hφ δ hδ)
  have hγa : a = γ := Subtype.ext <| IsRootQuotient.eq_of_isUnit hu (by simpa using ha)
    (by simpa using hz.isRootQuotient hγ)
  subst hγa
  simp

/-- The cuts of a unitary matrix at the idempotent `u` (index `true`) and at `1 - u` (index
`false`). -/
def unitaryCuts {u : R} (hu : IsIdempotentElem u) (b : Bool) :
    unitary (Matrix n n R) →* Matrix n n R :=
  (cond b hu.cut hu.one_sub.cut).comp (Submonoid.subtype _)

/-- The cut of a unitary matrix `g` at index `true` is its cut `IsIdempotentElem.cut` at `u`. -/
@[simp]
theorem unitaryCuts_true_apply {u : R} (hu : IsIdempotentElem u) (g : unitary (Matrix n n R)) :
    unitaryCuts hu true g = hu.cut (g : Matrix n n R) :=
  (rfl)

/-- The cut of a unitary matrix `g` at index `false` is its cut `IsIdempotentElem.cut` at
`1 - u`. -/
@[simp]
theorem unitaryCuts_false_apply {u : R} (hu : IsIdempotentElem u) (g : unitary (Matrix n n R)) :
    unitaryCuts hu false g = hu.one_sub.cut (g : Matrix n n R) :=
  (rfl)

/-- If `σ` fixes the idempotent `u`, the cuts of a unitary matrix at `u` and at `1 - u` commute
with the entrywise action of `σ`. -/
theorem unitaryCuts_unitaryMap {u : R} (hu : IsIdempotentElem u) {σ : R →+* R}
    (hσ : ∀ x, σ (star x) = star (σ x)) (hσu : σ u = u) (b : Bool) (x : unitary (Matrix n n R)) :
    unitaryCuts hu b (unitaryMap σ hσ x) = (unitaryCuts hu b x).map σ := by
  have hf (r : R) (M : Matrix n n R) : (r • M).map σ = σ r • M.map σ :=
    Matrix.map_smul' _ _ _ (map_mul σ)
  cases b
  · simpa using (hu.one_sub.map_cut hu.one_sub (φ := σ) (by simp [hσu]) σ.mapMatrix hf x.val).symm
  · simpa using (hu.map_cut hu hσu σ.mapMatrix hf x.val).symm

/-- `MonoidHom.TwistedCocycleSplitsOn (unitaryCuts hu) τ q {true} K` holds exactly when every
`s ∈ K` with `τ.twistedNorm q s = 1` has some `t ∈ K` with `(1 - u) • t = (1 - u) • 1` and
`u • (t⁻¹ * s * τ t) = u • 1`. For `τ = unitaryMap σ hσ`, this says that the cocycles of `K`
**split on the support of the idempotent `u`**: `t` is `1` off the support of `u`, and
`t⁻¹ * s * σ(t) = 1` on it. -/
theorem twistedCocycleSplitsOn_unitaryCuts_iff {u : R} (hu : IsIdempotentElem u)
    {τ : unitary (Matrix n n R) →* unitary (Matrix n n R)} {q : ℕ}
    {K : Subgroup (unitary (Matrix n n R))} :
    MonoidHom.TwistedCocycleSplitsOn (unitaryCuts hu) τ q {true} K ↔
      ∀ s ∈ K, τ.twistedNorm q s = 1 → ∃ t ∈ K,
        (1 - u) • (t : Matrix n n R) = (1 - u) • 1 ∧
        u • ((t⁻¹ * s * τ t : unitary (Matrix n n R)) : Matrix n n R) = u • 1 := by
  have h_compl : ({true}ᶜ : Set Bool) = {false} := by ext b; cases b <;> simp
  simp only [MonoidHom.twistedCocycleSplitsOn_iff, MonoidHom.mem_kerOn, h_compl,
    Set.mem_singleton_iff, forall_eq, unitaryCuts_true_apply, unitaryCuts_false_apply,
    IsIdempotentElem.cut_eq_one_iff]

end Matrix
