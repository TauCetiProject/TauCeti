/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points

/-!
# A character at the values of a cocharacter

Let `G` be an affine monoid scheme over a commutative ring `R`, with a character `χ : G → 𝔾_m` and a
cocharacter `s : 𝔾_m → G`, given on coordinate rings by bialgebra homomorphisms
`χ : R[T;T⁻¹] → H` and `s : H → R[T;T⁻¹]`. The composite `χ ∘ s` is an endomorphism of `𝔾_m`. This
file shows that it is `c ↦ cⁿ` on points exactly when `s(χ(T)) = Tⁿ` in coordinates, and that then
`s(c)` lies in the kernel of `χ` exactly when `c` is an `n`-th root of unity.

## Main results

* `TauCeti.MultiplicativeGroup.mapDomain_pointsHom_eq_pow` and
  `TauCeti.MultiplicativeGroup.apply_apply_T_of_mapDomain_pointsHom_eq_pow`: the condition
  `χ(s(c)) = cⁿ` on points is the condition `s(χ(T)) = Tⁿ` in coordinates.
* `TauCeti.MultiplicativeGroup.mapDomain_pointsHom_eq_one_iff`: `s(c)` is in the kernel of `χ`
  exactly when `cⁿ = 1`.
-/

public section

open WithConv LaurentPolynomial
open scoped LaurentPolynomial

namespace TauCeti.MultiplicativeGroup

universe u v w

variable {R : Type u} [CommRing R] {H : Type v} [Semiring H] [Bialgebra R H]
  (χ : R[T;T⁻¹] →ₐc[R] H) (s : H →ₐc[R] R[T;T⁻¹]) {n : ℕ}

/-- If `s(χ(T)) = Tⁿ` in coordinates, then `χ(s(c)) = cⁿ` for the units `c` of every algebra. -/
theorem mapDomain_pointsHom_eq_pow (h : s (χ (T 1)) = T n) {A : Type w} [CommRing A] [Algebra R A]
    (c : Aˣ) :
    BialgHom.mapDomain χ (Cocharacter.pointsHom A s c) =
      (pointsMulEquiv (R := R)).symm (c ^ n) := by
  rw [MulEquiv.eq_symm_apply]
  refine Units.ext ?_
  rw [← ofConv_T_one, BialgHom.mapDomain_apply_apply, Cocharacter.pointsHom_apply,
    BialgHom.mapDomain_apply_apply, ofConv_toConv, h, laurentEval_T, zpow_natCast]

/-- If `χ(s(c)) = cⁿ` for the units `c` of every algebra, then `s(χ(T)) = Tⁿ` in coordinates. This
is the converse of `mapDomain_pointsHom_eq_pow`, and algebras in the universe of `R` are enough. -/
theorem apply_apply_T_of_mapDomain_pointsHom_eq_pow
    (hpow : ∀ (A : Type u) [CommRing A] [Algebra R A] (c : Aˣ),
      BialgHom.mapDomain χ (Cocharacter.pointsHom A s c) =
        (pointsMulEquiv (R := R)).symm (c ^ n)) :
    s (χ (T 1)) = T n := by
  -- Evaluate at the universal unit, the unit of the identity point of `𝔾_m`, which is `T`.
  set u : R[T;T⁻¹]ˣ := pointsMulEquiv (toConv (AlgHom.id R R[T;T⁻¹])) with hu
  have hT : (u : R[T;T⁻¹]) = T 1 := by
    rw [hu, ← ofConv_T_one, ofConv_toConv, AlgHom.id_apply]
  calc s (χ (T 1)) = (BialgHom.mapDomain χ (Cocharacter.pointsHom _ s u)).ofConv (T 1) := by
        simp only [hu, Cocharacter.pointsHom_pointsMulEquiv, BialgHom.mapDomain_apply_apply,
          AlgHom.id_apply]
    _ = ((u ^ n : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) := by
        rw [hpow, ofConv_T_one, MulEquiv.apply_symm_apply]
    _ = T n := by rw [Units.val_pow_eq_pow_val, hT, T_pow, mul_one]

/-- The value `s(c)` lies in the kernel of `χ` exactly when `cⁿ = 1`. -/
theorem mapDomain_pointsHom_eq_one_iff (h : s (χ (T 1)) = T n) {A : Type w} [CommRing A]
    [Algebra R A] (c : Aˣ) :
    BialgHom.mapDomain χ (Cocharacter.pointsHom A s c) = 1 ↔ c ∈ rootsOfUnity n A := by
  rw [mapDomain_pointsHom_eq_pow χ s h, map_eq_one_iff _ (MulEquiv.injective _), mem_rootsOfUnity]

end TauCeti.MultiplicativeGroup
