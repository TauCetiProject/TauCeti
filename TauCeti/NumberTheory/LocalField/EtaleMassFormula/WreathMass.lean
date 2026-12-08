/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.GaloisSet.Wreath
public import TauCeti.NumberTheory.LocalField.EtaleMassFormula.Mass

/-!
# The wreath mass of a local field

For a nonarchimedean local field `K` with residue field of cardinality `q`, a wreath Galois set
`ρ : TauCeti.WreathGaloisSet K m n` is the Galois-set model of a tower `M / L / K` of étale algebras
with `[L : K] = n` and `[M : L] = m`. Its discriminant exponent `d(X)` is the orbit discriminant
exponent of its action on `X = Fin n × Fin m`, the valuation of the discriminant of `M / K`, and
its base has the discriminant exponent `d(Y)` of `L / K`, for `Y = Fin n`. The **counting function**
of [Wood 2008, (4)–(5)] is
`c(ρ) = d(X) - (m - 1) · d(Y)`,
and the **wreath mass** is
`W_{m,n}(K) = (1 / ((m!)^n n!)) ∑_ρ q ^ (-c(ρ))`,
summed over all wreath Galois sets in `ℝ≥0∞`, with Kedlaya's normalization dividing by the order
of `S_m ≀ S_n`. Orbit by orbit of the base, with `L_i` the fixed field of a base stabilizer and
`M_i / L_i` the étale algebra on its fibre, the tower law for discriminants gives
`c(ρ) = ∑ d(L_i / K) + f(L_i / K) · d(M_i / L_i)`, the valuation of the discriminant of `L / K`
times the norm of the discriminant of `M / L`; this is not the discriminant of `M / K`, and that
decomposition is not proved in this file. For `m = 2` it is
the Artin conductor of the signed permutation representation of the hyperoctahedral group
`W(B_n) = S_2 ≀ S_n` ([Kedlaya 2007, Lemma 8.4]). Kedlaya's formula for `W(B_n)` and Wood's for
`S_m ≀ S_n` evaluate `W_{m,n}(K)`.

The degenerate wreath products reduce to Bhargava's étale mass `M_n(K)`: for `m = 1` the
wreath product is `S_n`, the counting function is the discriminant exponent of the base, and
`W_{1,n}(K) = M_n(K)` (`TauCeti.wreathMass_one_left`); for `n = 1` it is `S_m`, the base has
weight zero, and `W_{m,1}(K) = M_m(K)` (`TauCeti.wreathMass_one_right`); for `n = 0` there is one
wreath Galois set and `W_{m,0}(K) = 1` (`TauCeti.wreathMass_zero_right`).

## Main definitions and results

* `TauCeti.WreathGaloisSet.discriminantExponent`: the discriminant exponent `d(X)` of the action.
* `TauCeti.WreathGaloisSet.conductor`: the counting function `c(ρ) = d(X) - (m - 1) · d(Y)`.
* `TauCeti.wreathMass`: the wreath mass `W_{m,n}(K)`.
* `TauCeti.wreathMass_zero_right`, `TauCeti.wreathMass_one_left` and
  `TauCeti.wreathMass_one_right`: the degenerate cases.

## References

* K. S. Kedlaya, *Mass formulas for local Galois representations*, IMRN 2007, rnm021, §8.
* M. M. Wood, *Mass formulas for local Galois representations to wreath products and cross
  products*, Algebra & Number Theory **2** (2008), 391–405, §2.
-/

public section

noncomputable section

open ValuativeRel
open scoped ENNReal

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {m n : ℕ}

namespace WreathGaloisSet

/-- The discriminant exponent `d(X)` of a wreath Galois set: the orbit discriminant exponent of
its action on `X = Fin n × Fin m`, that is, the discriminant exponent of the top algebra `M` of the
tower over `K`. -/
def discriminantExponent (ρ : WreathGaloisSet K m n) : ℕ :=
  letI := ρ.mulAction
  orbitDiscriminantExponent K (Fin n × Fin m)

/-- The discriminant exponent of a wreath Galois set is the orbit discriminant exponent of its
action. -/
theorem discriminantExponent_def (ρ : WreathGaloisSet K m n) :
    ρ.discriminantExponent =
      (letI := ρ.mulAction; orbitDiscriminantExponent K (Fin n × Fin m)) :=
  (rfl)

/-- The trivial wreath Galois set has discriminant exponent zero. -/
@[simp]
theorem discriminantExponent_trivial : (trivial K m n).discriminantExponent = 0 := by
  let := (trivial K m n).mulAction
  exact orbitDiscriminantExponent_of_trivial K fun σ x ↦ trivial_val_apply σ x

/-- For `m = 1`, `Prod.fst` identifies the action with its base, so the discriminant exponent is
that of the base. -/
theorem discriminantExponent_eq_base (ρ : WreathGaloisSet K 1 n) :
    ρ.discriminantExponent = ρ.base.discriminantExponent := by
  let := ρ.mulAction
  let := ρ.base.mulAction
  rw [discriminantExponent_def, GaloisSet.discriminantExponent_def]
  exact orbitDiscriminantExponent_eq_of_equiv K (Equiv.prodUnique (Fin n) (Fin 1))
    fun σ x ↦ fst_val_apply ρ σ x

/-- For `n = 1`, `Prod.snd` identifies the action with the action on the only fibre, so the
discriminant exponent is that of `fibreEquiv ρ`. -/
theorem discriminantExponent_eq_fibreEquiv (ρ : WreathGaloisSet K m 1) :
    ρ.discriminantExponent = (fibreEquiv ρ).discriminantExponent := by
  let := ρ.mulAction
  let := (fibreEquiv ρ).mulAction
  rw [discriminantExponent_def, GaloisSet.discriminantExponent_def]
  refine orbitDiscriminantExponent_eq_of_equiv K (Equiv.uniqueProd (Fin m) (Fin 1))
    fun σ ⟨i, j⟩ ↦ ?_
  obtain rfl := Subsingleton.elim i 0
  simp

variable [NeZero m]

/-- The **counting function** of a wreath Galois set ([Wood 2008, (4)–(5)]):
`c(ρ) = d(X) - (m - 1) · d(Y)` for the action on `X = Fin n × Fin m` and its base on `Y = Fin n`.
For the Galois set of a tower `M / L / K` it is the valuation of
`Disc(L / K) · N_{L/K}(Disc(M / L))` by the tower law for discriminants, which also makes the
truncated subtraction exact; neither fact is proved in this file. For `m = 2` it is the Artin
conductor of the signed permutation representation of `W(B_n)` ([Kedlaya 2007, Lemma 8.4]). -/
def conductor (ρ : WreathGaloisSet K m n) : ℕ :=
  ρ.discriminantExponent - (m - 1) * ρ.base.discriminantExponent

/-- The counting function is `d(X) - (m - 1) · d(Y)`. -/
theorem conductor_def (ρ : WreathGaloisSet K m n) :
    ρ.conductor = ρ.discriminantExponent - (m - 1) * ρ.base.discriminantExponent :=
  (rfl)

/-- The trivial wreath Galois set has counting function zero. -/
@[simp]
theorem conductor_trivial : (trivial K m n).conductor = 0 := by
  simp [conductor_def]

end WreathGaloisSet

/-- For `m = 1` the counting function of a wreath Galois set is the discriminant exponent of its
base. -/
theorem WreathGaloisSet.conductor_eq_base (ρ : WreathGaloisSet K 1 n) :
    ρ.conductor = ρ.base.discriminantExponent := by
  rw [conductor_def, discriminantExponent_eq_base, Nat.sub_self, zero_mul, Nat.sub_zero]

/-- For `n = 1` the base has weight zero, so the counting function of a wreath Galois set is the
discriminant exponent of its action on the only fibre. -/
theorem WreathGaloisSet.conductor_eq_fibreEquiv [NeZero m] (ρ : WreathGaloisSet K m 1) :
    ρ.conductor = (fibreEquiv ρ).discriminantExponent := by
  rw [conductor_def, discriminantExponent_eq_fibreEquiv,
    GaloisSet.discriminantExponent_of_subsingleton ρ.base, mul_zero, Nat.sub_zero]

variable (K) in
/-- The **wreath mass** `W_{m,n}(K) = (1 / ((m!)^n n!)) ∑_ρ q ^ (-c(ρ))` of a nonarchimedean local
field `K`, summed over the wreath Galois sets for `S_m ≀ S_n`, where `q` is the residue cardinality
of `K` and `c` the counting function. This is Kedlaya's total mass of `(K, S_m ≀ S_n)`
([Kedlaya 2007, Def. 2.2]), which divides by the order `(m!)^n n!` of the group; [Wood 2008] does
not divide. -/
def wreathMass (m n : ℕ) [NeZero m] : ℝ≥0∞ :=
  ((m.factorial : ℝ≥0∞) ^ n * n.factorial)⁻¹ *
    ∑' ρ : WreathGaloisSet K m n, 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ ρ.conductor

variable (K) in
/-- The wreath mass is `1 / ((m!)^n n!)` times the sum of `q ^ (-c(ρ))` over the wreath Galois
sets. -/
theorem wreathMass_def (m n : ℕ) [NeZero m] :
    wreathMass K m n = ((m.factorial : ℝ≥0∞) ^ n * n.factorial)⁻¹ *
      ∑' ρ : WreathGaloisSet K m n, 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ ρ.conductor :=
  (rfl)

variable (K) in
/-- The wreath mass for `n = 0` is `1`, from the single wreath Galois set on the empty set. -/
@[simp]
theorem wreathMass_zero_right (m : ℕ) [NeZero m] : wreathMass K m 0 = 1 := by
  rw [wreathMass_def, tsum_eq_single (WreathGaloisSet.trivial K m 0)
    fun ρ hρ ↦ (hρ (Subsingleton.elim _ _)).elim]
  simp

variable (K) in
/-- **The wreath product over one point is the symmetric group**: `S_1 ≀ S_n = S_n`, and the
wreath mass for `m = 1` is the étale mass, `W_{1,n}(K) = M_n(K)`. -/
@[simp]
theorem wreathMass_one_left (n : ℕ) : wreathMass K 1 n = etaleMass K n := by
  rw [wreathMass_def, etaleMass_def, Nat.factorial_one, Nat.cast_one, one_pow, one_mul,
    ← WreathGaloisSet.baseEquiv.tsum_eq]
  simp [WreathGaloisSet.conductor_eq_base]

variable (K) in
/-- **The wreath product over one fibre is the symmetric group**: `S_m ≀ S_1 = S_m`, and the
wreath mass for `n = 1` is the étale mass, `W_{m,1}(K) = M_m(K)`. -/
@[simp]
theorem wreathMass_one_right (m : ℕ) [NeZero m] : wreathMass K m 1 = etaleMass K m := by
  rw [wreathMass_def, etaleMass_def, pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
    ← WreathGaloisSet.fibreEquiv.tsum_eq]
  simp [WreathGaloisSet.conductor_eq_fibreEquiv]

end TauCeti
