/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.NatCast
public import TauCeti.NumberTheory.Cyclotomic.ExtendedCyclotomicNumber
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Naturality

import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Torsion

/-!
# Kummer classes of the `p`-extended cyclotomic numbers

Fix a compatible cyclotomic tower `(ζ_m)_m` in a field `Ω`, a subfield `K` of `Ω` and a prime `p`.
The `p`-extended cyclotomic numbers `c_m = N_{K(ζ_{mp})/K(ζ_m)}(1 - ζ_{mp})` and their real
counterparts `c_m^+` (`TauCeti.CompatibleCyclotomicTower.extendedCyclotomicNumber`,
`TauCeti.CompatibleCyclotomicTower.realExtendedCyclotomicNumber`) are nonzero, so they have
classes in the `p`-adic completions `A(F) = lim_N Fˣ/(Fˣ)^(p^N)` of the multiplicative groups
(`TauCeti.padicCompletionUnits`) of `F = K(ζ_m)` and `F = K(ζ_m + ζ_m⁻¹)`. When `p` is invertible
in `K`, the limit Kummer isomorphism `TauCeti.padicKummerEquiv` identifies `A(F)` with
`lim_N H¹(G_F, μ_{p^N})`, and the classes become the Kummer classes `κ(c_m)` and `κ(c_m^+)`. Their
`N`-th coordinates are the finite-level Kummer classes `κ_N(c_m) ∈ H¹(G_{K(ζ_m)}, μ_{p^N})`; these
are compatible in `N`, and `κ_N(c_m)` vanishes exactly when `c_m` is a `p^N`-th power.

Over `K = ℚ`, with `H¹(ℚ(μ_m), ℤ_p(1))` read as `lim_N H¹(ℚ(μ_m), μ_{p^N})`, these are the classes
from which Rubin builds the Euler system of cyclotomic units for `ℤ_p(1)`. Since the completed norm
corresponds to corestriction (`TauCeti.kummerH1LimitCor_padicKummerMap`) and the action of
`Gal(K(ζ_m)/K)` on `A(K(ζ_m))` is induced by its action on units
(`TauCeti.padicCompletionUnitsAut_of`), the norm relations of `c` and `c^+` become the Euler-system
relations of the classes, with Euler polynomial `1 - X`. For `m, ℓ ≥ 1`, when the relevant
cyclotomic polynomials are irreducible over `K`:

* `Cor κ(c_{mℓ}) = κ(c_m)` if `ℓ ∣ mp`; for `ℓ = p` this is the corestriction compatibility in the
  `p`-direction;
* `Cor κ(c_{mℓ}) = (1 - σ_ℓ⁻¹) κ(c_m)` if `ℓ` is a prime not dividing `mp`, where `σ_ℓ` is the
  arithmetic Frobenius `ζ_m ↦ ζ_m ^ ℓ` and `σ_ℓ⁻¹` acts through the
  `ℤ_p[Gal(K(ζ_m)/K)]`-module structure of `A(K(ζ_m))`;
* the same relations for `c^+`, with `σ_ℓ` restricted to the real field;
* `Cor κ(c_m) = κ(c_m^+)` from `K(ζ_m)` down to its real field.

For odd `p` the sign in Rubin's normalization `N(ζ_{mp} - 1) = ±c_m` is invisible in `A(K(ζ_m))`,
since `-1` is a root of unity of order prime to `p`; so Rubin's numbers and the numbers `c_m` have
the same classes.

## Main definitions

* `TauCeti.CompatibleCyclotomicTower.extendedCyclotomicClass`: the class of `c_m` in
  `A(K(ζ_m))`.
* `TauCeti.CompatibleCyclotomicTower.realExtendedCyclotomicClass`: the class of `c_m^+` in
  `A(K(ζ_m + ζ_m⁻¹))`.
* `TauCeti.CompatibleCyclotomicTower.extendedCyclotomicKummerClass`: the Kummer class `κ(c_m)` in
  `lim_N H¹(G_{K(ζ_m)}, μ_{p^N})`.
* `TauCeti.CompatibleCyclotomicTower.realExtendedCyclotomicKummerClass`: the Kummer class
  `κ(c_m^+)` in `lim_N H¹(G_{K(ζ_m + ζ_m⁻¹)}, μ_{p^N})`.

## Main results

In the namespace `TauCeti.CompatibleCyclotomicTower`:

* `extendedCyclotomicKummerClass_val` and `extendedCyclotomicKummerClass_val_eq_zero_iff`: the
  `N`-th coordinate of `κ(c_m)` is the Kummer class of `c_m` in `H¹(G_{K(ζ_m)}, μ_{p^N})`, which
  vanishes exactly when `c_m` is a `p^N`-th power; likewise for `κ(c_m^+)`.
* `extendedCyclotomicKummerClass_one_ne_zero_rat`: over `ℚ`, `κ(c_1) = κ(p)` is nonzero.
* `padicCompletionUnitsOf_norm_zeta_mul_sub_one`: for odd `p`, Rubin's number `N(ζ_{mp} - 1)` has
  the same class as `c_m`.
* `padicCompletionUnitsNorm_extendedCyclotomicClass_mul_of_dvd`,
  `padicCompletionUnitsNorm_extendedCyclotomicClass_mul_self` and
  `padicCompletionUnitsNorm_extendedCyclotomicClass_mul_of_coprime`: the completed norm relations
  of the classes of `c`, and their real counterparts.
* `kummerH1LimitCor_extendedCyclotomicKummerClass_mul_of_dvd`,
  `kummerH1LimitCor_extendedCyclotomicKummerClass_mul_self` and
  `kummerH1LimitCor_extendedCyclotomicKummerClass_mul_of_coprime`: the corestriction relations of
  the Kummer classes `κ(c)`, and their real counterparts.
* `padicCompletionUnitsNorm_extendedCyclotomicClass` and
  `kummerH1LimitCor_extendedCyclotomicKummerClass`: the class of `c_m` has norm, and `κ(c_m)` has
  corestriction, the corresponding class of `c_m^+`.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Chapter III, §2.1, display (1),
  and Chapter II, Definition 1.1 and Remark 1.3.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  arXiv:2309.15692v2, §10.5.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti.CompatibleCyclotomicTower

variable {Ω : Type*} [Field Ω] (T : CompatibleCyclotomicTower Ω)
variable (K : Type*) [Field K] [Algebra K Ω] (p : ℕ) [Fact p.Prime]
variable (m : ℕ) [NeZero m]

omit [NeZero m] in
/-- For a prime `p`, the product `m * p` is never `1`. -/
private theorem mul_ne_one : m * p ≠ 1 :=
  fun h ↦ (Fact.out : p.Prime).ne_one (Nat.eq_one_of_mul_eq_one_left h)

/-! ### The classes and their Kummer classes -/

/-- The **class of the `p`-extended cyclotomic number** `c_m` in the `p`-adic completion
`A(K(ζ_m)) = lim_N K(ζ_m)ˣ/(K(ζ_m)ˣ)^(p^N)` of the multiplicative group of `K(ζ_m)`. Over
`K = ℚ`, this is `c_m` read in `(ℚ(μ_m)ˣ)^ = H¹(ℚ(μ_m), ℤ_p(1))`, as in Rubin's construction of the
Euler system of cyclotomic units. -/
def extendedCyclotomicClass : Additive (padicCompletionUnits p (T.field K m)) :=
  Additive.ofMul (padicCompletionUnitsOf p (T.field K m)
    (Units.mk0 _ (T.extendedCyclotomicNumber_ne_zero K p m (mul_ne_one p m))))

/-- The class of `c_m` is the class of any unit of `K(ζ_m)` with value `c_m`. -/
theorem extendedCyclotomicClass_eq {u : (T.field K m)ˣ}
    (hu : (u : T.field K m) = T.extendedCyclotomicNumber K p m) :
    T.extendedCyclotomicClass K p m =
      Additive.ofMul (padicCompletionUnitsOf p (T.field K m) u) := by
  rw [extendedCyclotomicClass]
  congr 2
  exact Units.ext hu.symm

/-- The **class of the real `p`-extended cyclotomic number** `c_m^+` in the `p`-adic completion
`A(K(ζ_m + ζ_m⁻¹))` of the multiplicative group of the real field of the tower. -/
def realExtendedCyclotomicClass : Additive (padicCompletionUnits p (T.realField K m)) :=
  Additive.ofMul (padicCompletionUnitsOf p (T.realField K m)
    (Units.mk0 _ (T.realExtendedCyclotomicNumber_ne_zero K m (mul_ne_one p m))))

/-- The class of `c_m^+` is the class of any unit of `K(ζ_m + ζ_m⁻¹)` with value `c_m^+`. -/
theorem realExtendedCyclotomicClass_eq {u : (T.realField K m)ˣ}
    (hu : (u : T.realField K m) = T.realExtendedCyclotomicNumber K p m) :
    T.realExtendedCyclotomicClass K p m =
      Additive.ofMul (padicCompletionUnitsOf p (T.realField K m) u) := by
  rw [realExtendedCyclotomicClass]
  congr 2
  exact Units.ext hu.symm

/-- The **Kummer class** `κ(c_m)` of the `p`-extended cyclotomic number, in
`lim_N H¹(G_{K(ζ_m)}, μ_{p^N})`, for `p` invertible in `K`: the image of the class of `c_m` under
the limit Kummer isomorphism. Its `N`-th coordinate is the Kummer class of `c_m` in
`H¹(G_{K(ζ_m)}, μ_{p^N})`
(`TauCeti.CompatibleCyclotomicTower.extendedCyclotomicKummerClass_val`). -/
def extendedCyclotomicKummerClass (hp : IsUnit (p : K)) : kummerH1Limit p (T.field K m) :=
  padicKummerEquiv p (T.field K m) hp.natCast_of_algebra
    (T.extendedCyclotomicClass K p m)

/-- The **Kummer class** `κ(c_m^+)` of the real `p`-extended cyclotomic number, in
`lim_N H¹(G_{K(ζ_m + ζ_m⁻¹)}, μ_{p^N})`, for `p` invertible in `K`. -/
def realExtendedCyclotomicKummerClass (hp : IsUnit (p : K)) :
    kummerH1Limit p (T.realField K m) :=
  padicKummerEquiv p (T.realField K m) hp.natCast_of_algebra
    (T.realExtendedCyclotomicClass K p m)

variable {K p}

/-- `κ(c_m)` is the image of the class of `c_m` under the limit Kummer isomorphism. -/
theorem extendedCyclotomicKummerClass_def (hp : IsUnit (p : K)) :
    T.extendedCyclotomicKummerClass K p m hp =
      padicKummerEquiv p (T.field K m) hp.natCast_of_algebra
        (T.extendedCyclotomicClass K p m) :=
  (rfl)

/-- `κ(c_m^+)` is the image of the class of `c_m^+` under the limit Kummer isomorphism. -/
theorem realExtendedCyclotomicKummerClass_def (hp : IsUnit (p : K)) :
    T.realExtendedCyclotomicKummerClass K p m hp =
      padicKummerEquiv p (T.realField K m) hp.natCast_of_algebra
        (T.realExtendedCyclotomicClass K p m) :=
  (rfl)

/-- **The finite-level Kummer classes of `c_m`.** The `N`-th coordinate of `κ(c_m)` is the Kummer
class in `H¹(G_{K(ζ_m)}, μ_{p^N})` of any unit with value `c_m`. -/
theorem extendedCyclotomicKummerClass_val (hp : IsUnit (p : K)) (N : ℕ) {u : (T.field K m)ˣ}
    (hu : (u : T.field K m) = T.extendedCyclotomicNumber K p m) :
    (T.extendedCyclotomicKummerClass K p m hp).val N =
      (ContCohomology.discreteH1Equiv _ _).symm (Multiplicative.toAdd
        (kummerMap (T.field K m) (p ^ N)
          (hp.natCast_of_algebra.natCast_pow N) u)) := by
  rw [extendedCyclotomicKummerClass_def, T.extendedCyclotomicClass_eq K p m hu,
    padicKummerEquiv_apply, padicKummerMap_padicCompletionUnitsOf]

/-- **The finite-level Kummer classes of `c_m^+`.** The `N`-th coordinate of `κ(c_m^+)` is the
Kummer class in `H¹(G_{K(ζ_m + ζ_m⁻¹)}, μ_{p^N})` of any unit with value `c_m^+`. -/
theorem realExtendedCyclotomicKummerClass_val (hp : IsUnit (p : K)) (N : ℕ)
    {u : (T.realField K m)ˣ} (hu : (u : T.realField K m) = T.realExtendedCyclotomicNumber K p m) :
    (T.realExtendedCyclotomicKummerClass K p m hp).val N =
      (ContCohomology.discreteH1Equiv _ _).symm (Multiplicative.toAdd
        (kummerMap (T.realField K m) (p ^ N)
          (hp.natCast_of_algebra.natCast_pow N) u)) := by
  rw [realExtendedCyclotomicKummerClass_def, T.realExtendedCyclotomicClass_eq K p m hu,
    padicKummerEquiv_apply, padicKummerMap_padicCompletionUnitsOf]

/-- **`κ_N(c_m)` vanishes exactly when `c_m` is a `p^N`-th power** in `K(ζ_m)`. -/
theorem extendedCyclotomicKummerClass_val_eq_zero_iff (hp : IsUnit (p : K)) (N : ℕ) :
    (T.extendedCyclotomicKummerClass K p m hp).val N = 0 ↔
      ∃ y : T.field K m, y ^ p ^ N = T.extendedCyclotomicNumber K p m := by
  rw [extendedCyclotomicKummerClass_def, extendedCyclotomicClass, padicKummerEquiv_apply,
    padicKummerMap_padicCompletionUnitsOf_val_eq_zero_iff, Units.val_mk0]

/-- **`κ_N(c_m^+)` vanishes exactly when `c_m^+` is a `p^N`-th power** in `K(ζ_m + ζ_m⁻¹)`. -/
theorem realExtendedCyclotomicKummerClass_val_eq_zero_iff (hp : IsUnit (p : K)) (N : ℕ) :
    (T.realExtendedCyclotomicKummerClass K p m hp).val N = 0 ↔
      ∃ y : T.realField K m, y ^ p ^ N = T.realExtendedCyclotomicNumber K p m := by
  rw [realExtendedCyclotomicKummerClass_def, realExtendedCyclotomicClass, padicKummerEquiv_apply,
    padicKummerMap_padicCompletionUnitsOf_val_eq_zero_iff, Units.val_mk0]

/-- **The finite-level Kummer classes at conductor one**: when `Φ_p` is irreducible over `K`,
`c_1 = p`, so `κ_N(c_1)` vanishes exactly when `p` is a `p^N`-th power in `K`. -/
theorem extendedCyclotomicKummerClass_one_val_eq_zero_iff (hp : IsUnit (p : K))
    (hirr : Irreducible (cyclotomic p K)) (N : ℕ) :
    (T.extendedCyclotomicKummerClass K p 1 hp).val N = 0 ↔ ∃ y : K, y ^ p ^ N = p := by
  rw [extendedCyclotomicKummerClass_val_eq_zero_iff, T.extendedCyclotomicNumber_one K hirr]
  constructor
  · rintro ⟨y, hy⟩
    -- `K(ζ_1) = K`, so `y` is the image of an element of `K`.
    obtain ⟨a, ha⟩ : (y : Ω) ∈ (⊥ : IntermediateField K Ω) := T.field_one K ▸ y.property
    refine ⟨a, (algebraMap K (T.field K 1)).injective ?_⟩
    rw [map_pow, map_natCast, ← hy]
    exact congrArg (· ^ p ^ N) (Subtype.ext ha)
  · rintro ⟨a, ha⟩
    exact ⟨algebraMap K (T.field K 1) a, by rw [← map_pow, ha, map_natCast]⟩

/-- **Rubin's normalization is invisible for odd `p`.** For odd `p`, Rubin's number
`N_{K(ζ_{mp})/K(ζ_m)}(ζ_{mp} - 1) = ±c_m` has the same class in `A(K(ζ_m))` as `c_m`, since `-1`
is a root of unity of order prime to `p`. -/
theorem padicCompletionUnitsOf_norm_zeta_mul_sub_one (hp : p ≠ 2) {v : (T.field K m)ˣ}
    (hv : letI := T.fieldAlgebra K (dvd_mul_right m p)
      (v : T.field K m) = Algebra.norm (T.field K m) (T.zeta K (m * p) - 1)) :
    Additive.ofMul (padicCompletionUnitsOf p (T.field K m) v) =
      T.extendedCyclotomicClass K p m := by
  let _ := T.fieldAlgebra K (dvd_mul_right m p)
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  let u := Units.mk0 _ (T.extendedCyclotomicNumber_ne_zero K p m (mul_ne_one p m))
  have hvu : v = (-1) ^ Module.finrank (T.field K m) (T.field K (m * p)) * u :=
    Units.ext (by simpa [u] using hv.trans (T.norm_zeta_mul_sub_one K p m))
  rw [T.extendedCyclotomicClass_eq K p m (u := u) rfl, hvu, map_mul, map_pow,
    padicCompletionUnitsOf_neg p _ hodd, map_one, one_pow, one_mul]

/-! ### Norm and corestriction relations

The completed norm `A(K(ζ_{mℓ})) → A(K(ζ_m))` sends the class of a unit to the class of its norm
(`TauCeti.padicCompletionUnitsNorm_of`), and the limit Kummer isomorphism carries it to
corestriction (`TauCeti.kummerH1LimitCor_padicKummerMap`). So the norm relations of `c` and `c^+`
become relations between their classes and between their Kummer classes. -/

section Relations

variable (K)

/-- **The completed norm relation when `ℓ ∣ mp`**: if `ℓ` divides `m * p`, then the completed norm
`A(K(ζ_{mℓ})) → A(K(ζ_m))` sends the class of `c_{mℓ}` to the class of `c_m`, provided `Φ_{mℓp}` is
irreducible over `K`. -/
theorem padicCompletionUnitsNorm_extendedCyclotomicClass_mul_of_dvd {ℓ : ℕ} [NeZero ℓ]
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : ℓ ∣ m * p) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    haveI := T.finite_fieldAlgebra K (dvd_mul_right m ℓ)
    padicCompletionUnitsNorm p (T.field K m) (T.field K (m * ℓ))
        (T.extendedCyclotomicClass K p (m * ℓ)) = T.extendedCyclotomicClass K p m := by
  let _ := T.fieldAlgebra K (dvd_mul_right m ℓ)
  have := T.finite_fieldAlgebra K (dvd_mul_right m ℓ)
  rw [extendedCyclotomicClass, padicCompletionUnitsNorm_of]
  refine (T.extendedCyclotomicClass_eq K p m ?_).symm
  rw [Algebra.coe_normUnits, Units.val_mk0, T.norm_extendedCyclotomicNumber_mul_of_dvd K m hirr h]

/-- **The completed tower relation**: the completed norm `A(K(ζ_{mp})) → A(K(ζ_m))` sends the
class of `c_{mp}` to the class of `c_m`, provided `Φ_{mp²}` is irreducible over `K`. -/
theorem padicCompletionUnitsNorm_extendedCyclotomicClass_mul_self
    (hirr : Irreducible (cyclotomic (m * p * p) K)) :
    letI := T.fieldAlgebra K (dvd_mul_right m p)
    haveI := T.finite_fieldAlgebra K (dvd_mul_right m p)
    padicCompletionUnitsNorm p (T.field K m) (T.field K (m * p))
        (T.extendedCyclotomicClass K p (m * p)) = T.extendedCyclotomicClass K p m :=
  T.padicCompletionUnitsNorm_extendedCyclotomicClass_mul_of_dvd K m hirr (dvd_mul_left p m)

/-- **The completed auxiliary-prime relation**: for a prime `ℓ` coprime to `m` and to `p`, the
completed norm `A(K(ζ_{mℓ})) → A(K(ζ_m))` sends the class of `c_{mℓ}` to `(1 - σ_ℓ⁻¹)` times the
class of `c_m`, for the `ℤ_p[Gal(K(ζ_m)/K)]`-module structure of `A(K(ζ_m))`, provided `Φ_{mℓp}`
and `Φ_m` are irreducible over `K`. Here `σ_ℓ` is the arithmetic Frobenius `ζ_m ↦ ζ_m ^ ℓ`, so the
Euler factor is `P(σ_ℓ⁻¹)` for the Euler polynomial `P(X) = 1 - X`. -/
theorem padicCompletionUnitsNorm_extendedCyclotomicClass_mul_of_coprime {ℓ : ℕ}
    [Fact ℓ.Prime]
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : Irreducible (cyclotomic m K))
    (hcop : ℓ.Coprime m) (hℓp : ℓ.Coprime p) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    haveI := T.finite_fieldAlgebra K (dvd_mul_right m ℓ)
    padicCompletionUnitsNorm p (T.field K m) (T.field K (m * ℓ))
        (T.extendedCyclotomicClass K p (m * ℓ)) =
      (1 - MonoidAlgebra.single ((IsCyclotomicExtension.autEquivPow (T.field K m) h).symm
        (ZMod.unitOfCoprime ℓ hcop)⁻¹) (1 : ℤ_[p])) • T.extendedCyclotomicClass K p m := by
  let _ := T.fieldAlgebra K (dvd_mul_right m ℓ)
  have := T.finite_fieldAlgebra K (dvd_mul_right m ℓ)
  set σ := (IsCyclotomicExtension.autEquivPow (T.field K m) h).symm (ZMod.unitOfCoprime ℓ hcop)⁻¹
  set u := Units.mk0 _ (T.extendedCyclotomicNumber_ne_zero K p m (mul_ne_one p m))
  have key : Algebra.normUnits (T.field K m)
        (Units.mk0 _ (T.extendedCyclotomicNumber_ne_zero K p (m * ℓ) (mul_ne_one p (m * ℓ)))) *
      Units.map σ.toRingEquiv.toMonoidHom u = u :=
    Units.ext (by
      rw [Units.val_mul, Algebra.coe_normUnits, Units.coe_map]
      exact T.norm_extendedCyclotomicNumber_mul_mul_autEquivPow_symm_inv_apply K m hirr h hcop hℓp)
  rw [T.extendedCyclotomicClass_eq K p m (u := u) rfl, extendedCyclotomicClass,
    padicCompletionUnitsNorm_of, sub_smul, one_smul, padicCompletionUnits_single_smul, one_smul,
    padicCompletionUnitsAut_of, eq_sub_iff_add_eq, ← ofMul_mul, ← map_mul, key]

/-- **The completed real relation when `ℓ ∣ mp`**: if `ℓ` divides `m * p`, then the completed norm
`A(K(ζ_{mℓ} + ζ_{mℓ}⁻¹)) → A(K(ζ_m + ζ_m⁻¹))` sends the class of `c_{mℓ}^+` to the class of
`c_m^+`, provided `Φ_{mℓp}` is irreducible over `K`. -/
theorem padicCompletionUnitsNorm_realExtendedCyclotomicClass_mul_of_dvd {ℓ : ℕ} [NeZero ℓ]
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : ℓ ∣ m * p) :
    letI := T.realFieldAlgebra K (dvd_mul_right m ℓ)
    haveI := T.finite_realFieldAlgebra K (dvd_mul_right m ℓ)
    padicCompletionUnitsNorm p (T.realField K m) (T.realField K (m * ℓ))
        (T.realExtendedCyclotomicClass K p (m * ℓ)) = T.realExtendedCyclotomicClass K p m := by
  let _ := T.realFieldAlgebra K (dvd_mul_right m ℓ)
  have := T.finite_realFieldAlgebra K (dvd_mul_right m ℓ)
  rw [realExtendedCyclotomicClass, padicCompletionUnitsNorm_of]
  refine (T.realExtendedCyclotomicClass_eq K p m ?_).symm
  rw [Algebra.coe_normUnits, Units.val_mk0,
    T.norm_realExtendedCyclotomicNumber_mul_of_dvd K m hirr h]

/-- **The completed real tower relation**: the completed norm
`A(K(ζ_{mp} + ζ_{mp}⁻¹)) → A(K(ζ_m + ζ_m⁻¹))` sends the class of `c_{mp}^+` to the class of
`c_m^+`, provided `Φ_{mp²}` is irreducible over `K`. -/
theorem padicCompletionUnitsNorm_realExtendedCyclotomicClass_mul_self
    (hirr : Irreducible (cyclotomic (m * p * p) K)) :
    letI := T.realFieldAlgebra K (dvd_mul_right m p)
    haveI := T.finite_realFieldAlgebra K (dvd_mul_right m p)
    padicCompletionUnitsNorm p (T.realField K m) (T.realField K (m * p))
        (T.realExtendedCyclotomicClass K p (m * p)) = T.realExtendedCyclotomicClass K p m :=
  T.padicCompletionUnitsNorm_realExtendedCyclotomicClass_mul_of_dvd K m hirr (dvd_mul_left p m)

/-- **The completed real auxiliary-prime relation**: for a prime `ℓ` coprime to `m` and to `p`, the
completed norm `A(K(ζ_{mℓ} + ζ_{mℓ}⁻¹)) → A(K(ζ_m + ζ_m⁻¹))` sends the class of `c_{mℓ}^+` to
`(1 - σ_ℓ⁻¹)` times the class of `c_m^+`, where `σ_ℓ⁻¹` is the restriction to the real field of the
inverse arithmetic Frobenius of `K(ζ_m)`, provided `Φ_{mℓp}` and `Φ_m` are irreducible over `K`. -/
theorem padicCompletionUnitsNorm_realExtendedCyclotomicClass_mul_of_coprime {ℓ : ℕ}
    [Fact ℓ.Prime]
    (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : Irreducible (cyclotomic m K))
    (hcop : ℓ.Coprime m) (hℓp : ℓ.Coprime p) :
    letI := T.realFieldAlgebra K (dvd_mul_right m ℓ)
    haveI := T.finite_realFieldAlgebra K (dvd_mul_right m ℓ)
    padicCompletionUnitsNorm p (T.realField K m) (T.realField K (m * ℓ))
        (T.realExtendedCyclotomicClass K p (m * ℓ)) =
      (1 - MonoidAlgebra.single (((IsCyclotomicExtension.autEquivPow (T.field K m) h).symm
        (ZMod.unitOfCoprime ℓ hcop)⁻¹).restrictNormal (T.realField K m)) (1 : ℤ_[p])) •
        T.realExtendedCyclotomicClass K p m := by
  let _ := T.realFieldAlgebra K (dvd_mul_right m ℓ)
  have := T.finite_realFieldAlgebra K (dvd_mul_right m ℓ)
  set σ := ((IsCyclotomicExtension.autEquivPow (T.field K m) h).symm
    (ZMod.unitOfCoprime ℓ hcop)⁻¹).restrictNormal (T.realField K m)
  set u := Units.mk0 _ (T.realExtendedCyclotomicNumber_ne_zero K m (mul_ne_one p m))
  have key : Algebra.normUnits (T.realField K m)
        (Units.mk0 _ (T.realExtendedCyclotomicNumber_ne_zero K (m * ℓ) (mul_ne_one p (m * ℓ)))) *
      Units.map σ.toRingEquiv.toMonoidHom u = u :=
    Units.ext (by
      rw [Units.val_mul, Algebra.coe_normUnits, Units.coe_map]
      exact T.norm_realExtendedCyclotomicNumber_mul_mul_restrictNormal_apply K m hirr h hcop hℓp)
  rw [T.realExtendedCyclotomicClass_eq K p m (u := u) rfl, realExtendedCyclotomicClass,
    padicCompletionUnitsNorm_of, sub_smul, one_smul, padicCompletionUnits_single_smul, one_smul,
    padicCompletionUnitsAut_of, eq_sub_iff_add_eq, ← ofMul_mul, ← map_mul, key]

/-- **From `K(ζ_m)` to its real field**: the completed norm `A(K(ζ_m)) → A(K(ζ_m + ζ_m⁻¹))`
sends the class of `c_m` to the class of `c_m^+`. This relates the classes attached to the
conductors `m∞` and `m`. -/
theorem padicCompletionUnitsNorm_extendedCyclotomicClass :
    padicCompletionUnitsNorm p (T.realField K m) (T.field K m)
        (T.extendedCyclotomicClass K p m) = T.realExtendedCyclotomicClass K p m := by
  rw [extendedCyclotomicClass, padicCompletionUnitsNorm_of]
  refine (T.realExtendedCyclotomicClass_eq K p m ?_).symm
  rw [Algebra.coe_normUnits, Units.val_mk0, realExtendedCyclotomicNumber_def]

/-! The corestriction relations of the Kummer classes follow, through the limit Kummer
isomorphism, which carries the completed norm to corestriction. Corestriction is taken along any
embedding of the larger field into a separable closure of the smaller one. -/

variable {K}

/-- **The corestriction relation when `ℓ ∣ mp`**: if `ℓ` divides `m * p`, then corestriction from
`K(ζ_{mℓ})` to `K(ζ_m)` sends `κ(c_{mℓ})` to `κ(c_m)`, provided `Φ_{mℓp}` is irreducible over
`K`. -/
theorem kummerH1LimitCor_extendedCyclotomicKummerClass_mul_of_dvd (hp : IsUnit (p : K))
    {ℓ : ℕ} [NeZero ℓ] (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : ℓ ∣ m * p)
    (σ : letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
      T.field K (m * ℓ) →ₐ[T.field K m] SeparableClosure (T.field K m)) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    haveI := T.finite_fieldAlgebra K (dvd_mul_right m ℓ)
    kummerH1LimitCor p (T.field K m) (T.field K (m * ℓ)) σ
        (T.extendedCyclotomicKummerClass K p (m * ℓ) hp) =
      T.extendedCyclotomicKummerClass K p m hp := by
  let _ := T.fieldAlgebra K (dvd_mul_right m ℓ)
  have := T.finite_fieldAlgebra K (dvd_mul_right m ℓ)
  rw [extendedCyclotomicKummerClass_def, padicKummerEquiv_apply,
    kummerH1LimitCor_padicKummerMap _ _ _ _ hp.natCast_ne_zero_of_algebra,
    T.padicCompletionUnitsNorm_extendedCyclotomicClass_mul_of_dvd K m hirr h,
    extendedCyclotomicKummerClass_def, padicKummerEquiv_apply]

/-- **The corestriction tower relation**: corestriction from `K(ζ_{mp})` to `K(ζ_m)` sends
`κ(c_{mp})` to `κ(c_m)`, provided `Φ_{mp²}` is irreducible over `K`. -/
theorem kummerH1LimitCor_extendedCyclotomicKummerClass_mul_self (hp : IsUnit (p : K))
    (hirr : Irreducible (cyclotomic (m * p * p) K))
    (σ : letI := T.fieldAlgebra K (dvd_mul_right m p)
      T.field K (m * p) →ₐ[T.field K m] SeparableClosure (T.field K m)) :
    letI := T.fieldAlgebra K (dvd_mul_right m p)
    haveI := T.finite_fieldAlgebra K (dvd_mul_right m p)
    kummerH1LimitCor p (T.field K m) (T.field K (m * p)) σ
        (T.extendedCyclotomicKummerClass K p (m * p) hp) =
      T.extendedCyclotomicKummerClass K p m hp :=
  T.kummerH1LimitCor_extendedCyclotomicKummerClass_mul_of_dvd m hp hirr (dvd_mul_left p m) σ

/-- **The corestriction auxiliary-prime relation**: for a prime `ℓ` coprime to `m` and to `p`,
corestriction from `K(ζ_{mℓ})` to `K(ζ_m)` sends `κ(c_{mℓ})` to the Kummer class of
`(1 - σ_ℓ⁻¹)` times the class of `c_m`, provided `Φ_{mℓp}` and `Φ_m` are irreducible over `K`. In
terms of Kummer classes of units this is `κ(c_m) - κ(σ_ℓ⁻¹ c_m)`
(`TauCeti.padicKummerMap_padicCompletionUnitsOf`, `TauCeti.padicCompletionUnitsAut_of`). -/
theorem kummerH1LimitCor_extendedCyclotomicKummerClass_mul_of_coprime (hp : IsUnit (p : K))
    {ℓ : ℕ} [Fact ℓ.Prime] (hirr : Irreducible (cyclotomic (m * ℓ * p) K))
    (h : Irreducible (cyclotomic m K)) (hcop : ℓ.Coprime m) (hℓp : ℓ.Coprime p)
    (σ : letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
      T.field K (m * ℓ) →ₐ[T.field K m] SeparableClosure (T.field K m)) :
    letI := T.fieldAlgebra K (dvd_mul_right m ℓ)
    haveI := T.finite_fieldAlgebra K (dvd_mul_right m ℓ)
    kummerH1LimitCor p (T.field K m) (T.field K (m * ℓ)) σ
        (T.extendedCyclotomicKummerClass K p (m * ℓ) hp) =
      padicKummerEquiv p (T.field K m) hp.natCast_of_algebra
        ((1 - MonoidAlgebra.single ((IsCyclotomicExtension.autEquivPow (T.field K m) h).symm
          (ZMod.unitOfCoprime ℓ hcop)⁻¹) (1 : ℤ_[p])) • T.extendedCyclotomicClass K p m) := by
  let _ := T.fieldAlgebra K (dvd_mul_right m ℓ)
  have := T.finite_fieldAlgebra K (dvd_mul_right m ℓ)
  rw [extendedCyclotomicKummerClass_def, padicKummerEquiv_apply,
    kummerH1LimitCor_padicKummerMap _ _ _ _ hp.natCast_ne_zero_of_algebra,
    T.padicCompletionUnitsNorm_extendedCyclotomicClass_mul_of_coprime K m hirr h hcop hℓp,
    padicKummerEquiv_apply]

/-- **The real corestriction relation when `ℓ ∣ mp`**: if `ℓ` divides `m * p`, then corestriction
from `K(ζ_{mℓ} + ζ_{mℓ}⁻¹)` to `K(ζ_m + ζ_m⁻¹)` sends `κ(c_{mℓ}^+)` to `κ(c_m^+)`, provided
`Φ_{mℓp}` is irreducible over `K`. -/
theorem kummerH1LimitCor_realExtendedCyclotomicKummerClass_mul_of_dvd (hp : IsUnit (p : K))
    {ℓ : ℕ} [NeZero ℓ] (hirr : Irreducible (cyclotomic (m * ℓ * p) K)) (h : ℓ ∣ m * p)
    (σ : letI := T.realFieldAlgebra K (dvd_mul_right m ℓ)
      T.realField K (m * ℓ) →ₐ[T.realField K m] SeparableClosure (T.realField K m)) :
    letI := T.realFieldAlgebra K (dvd_mul_right m ℓ)
    haveI := T.finite_realFieldAlgebra K (dvd_mul_right m ℓ)
    kummerH1LimitCor p (T.realField K m) (T.realField K (m * ℓ)) σ
        (T.realExtendedCyclotomicKummerClass K p (m * ℓ) hp) =
      T.realExtendedCyclotomicKummerClass K p m hp := by
  let _ := T.realFieldAlgebra K (dvd_mul_right m ℓ)
  have := T.finite_realFieldAlgebra K (dvd_mul_right m ℓ)
  rw [realExtendedCyclotomicKummerClass_def, padicKummerEquiv_apply,
    kummerH1LimitCor_padicKummerMap _ _ _ _ hp.natCast_ne_zero_of_algebra,
    T.padicCompletionUnitsNorm_realExtendedCyclotomicClass_mul_of_dvd K m hirr h,
    realExtendedCyclotomicKummerClass_def, padicKummerEquiv_apply]

/-- **The real corestriction tower relation**: corestriction from `K(ζ_{mp} + ζ_{mp}⁻¹)` to
`K(ζ_m + ζ_m⁻¹)` sends `κ(c_{mp}^+)` to `κ(c_m^+)`, provided `Φ_{mp²}` is irreducible over `K`. -/
theorem kummerH1LimitCor_realExtendedCyclotomicKummerClass_mul_self (hp : IsUnit (p : K))
    (hirr : Irreducible (cyclotomic (m * p * p) K))
    (σ : letI := T.realFieldAlgebra K (dvd_mul_right m p)
      T.realField K (m * p) →ₐ[T.realField K m] SeparableClosure (T.realField K m)) :
    letI := T.realFieldAlgebra K (dvd_mul_right m p)
    haveI := T.finite_realFieldAlgebra K (dvd_mul_right m p)
    kummerH1LimitCor p (T.realField K m) (T.realField K (m * p)) σ
        (T.realExtendedCyclotomicKummerClass K p (m * p) hp) =
      T.realExtendedCyclotomicKummerClass K p m hp :=
  T.kummerH1LimitCor_realExtendedCyclotomicKummerClass_mul_of_dvd m hp hirr (dvd_mul_left p m) σ

/-- **The real corestriction auxiliary-prime relation**: for a prime `ℓ` coprime to `m` and to
`p`, corestriction from `K(ζ_{mℓ} + ζ_{mℓ}⁻¹)` to `K(ζ_m + ζ_m⁻¹)` sends `κ(c_{mℓ}^+)` to the
Kummer class of `(1 - σ_ℓ⁻¹)` times the class of `c_m^+`, with `σ_ℓ⁻¹` restricted to the real
field, provided `Φ_{mℓp}` and `Φ_m` are irreducible over `K`. -/
theorem kummerH1LimitCor_realExtendedCyclotomicKummerClass_mul_of_coprime
    (hp : IsUnit (p : K)) {ℓ : ℕ} [Fact ℓ.Prime] (hirr : Irreducible (cyclotomic (m * ℓ * p) K))
    (h : Irreducible (cyclotomic m K)) (hcop : ℓ.Coprime m) (hℓp : ℓ.Coprime p)
    (σ : letI := T.realFieldAlgebra K (dvd_mul_right m ℓ)
      T.realField K (m * ℓ) →ₐ[T.realField K m] SeparableClosure (T.realField K m)) :
    letI := T.realFieldAlgebra K (dvd_mul_right m ℓ)
    haveI := T.finite_realFieldAlgebra K (dvd_mul_right m ℓ)
    kummerH1LimitCor p (T.realField K m) (T.realField K (m * ℓ)) σ
        (T.realExtendedCyclotomicKummerClass K p (m * ℓ) hp) =
      padicKummerEquiv p (T.realField K m) hp.natCast_of_algebra
        ((1 - MonoidAlgebra.single (((IsCyclotomicExtension.autEquivPow (T.field K m) h).symm
          (ZMod.unitOfCoprime ℓ hcop)⁻¹).restrictNormal (T.realField K m)) (1 : ℤ_[p])) •
          T.realExtendedCyclotomicClass K p m) := by
  let _ := T.realFieldAlgebra K (dvd_mul_right m ℓ)
  have := T.finite_realFieldAlgebra K (dvd_mul_right m ℓ)
  rw [realExtendedCyclotomicKummerClass_def, padicKummerEquiv_apply,
    kummerH1LimitCor_padicKummerMap _ _ _ _ hp.natCast_ne_zero_of_algebra,
    T.padicCompletionUnitsNorm_realExtendedCyclotomicClass_mul_of_coprime K m hirr h hcop hℓp,
    padicKummerEquiv_apply]

/-- **Corestriction to the real field**: corestriction from `K(ζ_m)` to `K(ζ_m + ζ_m⁻¹)` sends
`κ(c_m)` to `κ(c_m^+)`. -/
theorem kummerH1LimitCor_extendedCyclotomicKummerClass (hp : IsUnit (p : K))
    (σ : T.field K m →ₐ[T.realField K m] SeparableClosure (T.realField K m)) :
    kummerH1LimitCor p (T.realField K m) (T.field K m) σ
        (T.extendedCyclotomicKummerClass K p m hp) =
      T.realExtendedCyclotomicKummerClass K p m hp := by
  rw [extendedCyclotomicKummerClass_def, padicKummerEquiv_apply,
    kummerH1LimitCor_padicKummerMap _ _ _ _ hp.natCast_ne_zero_of_algebra,
    T.padicCompletionUnitsNorm_extendedCyclotomicClass K m,
    realExtendedCyclotomicKummerClass_def, padicKummerEquiv_apply]

end Relations

end TauCeti.CompatibleCyclotomicTower

namespace TauCeti.CompatibleCyclotomicTower

/-! ### The Kummer class of `c_1 = p` over `ℚ` -/

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω] (T : CompatibleCyclotomicTower Ω) {p : ℕ}
  [Fact p.Prime]

/-- **Over `ℚ`, the Kummer class of `c_1 = p` is nonzero at every level `N ≥ 1`**: `p` is not a
`p^N`-th power in `ℚ`, since its `p`-adic valuation `1` is not divisible by `p^N`. In particular the
classes `κ(c_m)` are not all zero. -/
theorem extendedCyclotomicKummerClass_one_val_ne_zero_rat (hp : IsUnit (p : ℚ)) {N : ℕ}
    (hN : N ≠ 0) : (T.extendedCyclotomicKummerClass ℚ p 1 hp).val N ≠ 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [ne_eq, T.extendedCyclotomicKummerClass_one_val_eq_zero_iff hp
    (cyclotomic.irreducible_rat (by omega))]
  rintro ⟨y, hy⟩
  -- Comparing `p`-adic valuations gives `p ^ N * v_p(y) = 1`.
  have hv := congrArg (padicValRat p) hy
  rw [padicValRat.pow, padicValRat.self hp1] at hv
  have hunit : IsUnit ((p ^ N : ℕ) : ℤ) := IsUnit.of_mul_eq_one _ hv
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast, Nat.pow_eq_one] at hunit
  omega

/-- **Over `ℚ`, the Kummer class `κ(c_1) = κ(p)` is nonzero.** -/
theorem extendedCyclotomicKummerClass_one_ne_zero_rat (hp : IsUnit (p : ℚ)) :
    T.extendedCyclotomicKummerClass ℚ p 1 hp ≠ 0 := fun h ↦
  T.extendedCyclotomicKummerClass_one_val_ne_zero_rat hp one_ne_zero (by simp [h])

end TauCeti.CompatibleCyclotomicTower
