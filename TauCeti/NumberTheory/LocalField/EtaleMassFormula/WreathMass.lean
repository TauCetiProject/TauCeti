/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.GaloisSet.Wreath
public import TauCeti.NumberTheory.LocalField.EtaleMassFormula.Mass
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum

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
decomposition is not proved in this file. What is proved is the bound `m · d(Y) ≤ d(X)`
(`TauCeti.WreathGaloisSet.mul_base_discriminantExponent_le`), so the truncated subtraction in `c`
is exact. For `m = 2` it is
the Artin conductor of the signed permutation representation of the hyperoctahedral group
`W(B_n) = S_2 ≀ S_n` ([Kedlaya 2007, Lemma 8.4]). Kedlaya's formula for `W(B_n)` and Wood's for
`S_m ≀ S_n` evaluate `W_{m,n}(K)`.

The degenerate wreath products reduce to Bhargava's étale mass `M_n(K)`: for `m = 1` the
wreath product is `S_n`, the counting function is the discriminant exponent of the base, and
`W_{1,n}(K) = M_n(K)` (`TauCeti.wreathMass_one_left`); for `n = 1` it is `S_m`, the base has
weight zero, and `W_{m,1}(K) = M_m(K)` (`TauCeti.wreathMass_one_right`); for `n = 0` there is one
wreath Galois set and `W_{m,0}(K) = 1` (`TauCeti.wreathMass_zero_right`).

The discriminant exponents `d(X)` and `d(Y)`, and hence the counting function, add over disjoint
unions of wreath Galois sets (`TauCeti.WreathGaloisSet.conductor_sum`). Splitting off the fibres
over the base orbit of a label, the **transitive wreath mass** `T_{m,k}(K)` of the wreath Galois
sets with transitive base determines the wreath mass through the **orbit recursion**
`n · W_{m,n} = ∑_{k=1}^{n} k · T_{m,k} · W_{m,n-k}` (`TauCeti.wreathMass_recursion`), the
exponential formula in recursion form. For `m = 1` it is a recursion for Bhargava's étale mass.

## Main definitions and results

* `TauCeti.WreathGaloisSet.discriminantExponent`: the discriminant exponent `d(X)` of the action.
* `TauCeti.WreathGaloisSet.conductor`: the counting function `c(ρ) = d(X) - (m - 1) · d(Y)`.
* `TauCeti.wreathMass`: the wreath mass `W_{m,n}(K)`.
* `TauCeti.wreathMass_zero_right`, `TauCeti.wreathMass_one_left` and
  `TauCeti.wreathMass_one_right`: the degenerate cases.
* `TauCeti.WreathGaloisSet.mul_base_discriminantExponent_le`: the tower bound `m · d(Y) ≤ d(X)`.
* `TauCeti.WreathGaloisSet.conductor_sum`: the counting function adds over disjoint unions.
* `TauCeti.wreathTransitiveMass`: the transitive wreath mass `T_{m,n}(K)`.
* `TauCeti.wreathMass_recursion`: the orbit recursion `n · W_{m,n} = ∑_k k · T_{m,k} · W_{m,n-k}`.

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
  [IsNonarchimedeanLocalField K] {m n k l : ℕ}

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
  exact orbitDiscriminantExponent_of_trivial K fun σ x ↦ by simp

/-- For `m = 1`, `Prod.fst` identifies the action with its base, so the discriminant exponent is
that of the base. -/
theorem discriminantExponent_eq_base (ρ : WreathGaloisSet K 1 n) :
    ρ.discriminantExponent = ρ.base.discriminantExponent := by
  let := ρ.mulAction
  let := ρ.base.mulAction
  rw [discriminantExponent_def, GaloisSet.discriminantExponent_def]
  exact orbitDiscriminantExponent_eq_of_equiv K (Equiv.prodUnique (Fin n) (Fin 1))
    fun σ x ↦ by simp

/-- For `n = 1`, `Prod.snd` identifies the action with the action on the only fibre, so the
discriminant exponent is that of `fiberEquiv ρ`. -/
theorem discriminantExponent_eq_fiberEquiv (ρ : WreathGaloisSet K m 1) :
    ρ.discriminantExponent = (fiberEquiv ρ).discriminantExponent := by
  let := ρ.mulAction
  let := (fiberEquiv ρ).mulAction
  rw [discriminantExponent_def, GaloisSet.discriminantExponent_def]
  refine orbitDiscriminantExponent_eq_of_equiv K (Equiv.uniqueProd (Fin m) (Fin 1))
    fun σ ⟨i, j⟩ ↦ ?_
  obtain rfl := Subsingleton.elim i 0
  simp

/-- The discriminant exponent of a disjoint union of two wreath Galois sets is the sum of their
discriminant exponents. -/
@[simp]
theorem discriminantExponent_sum (ρ₁ : WreathGaloisSet K m k) (ρ₂ : WreathGaloisSet K m l)
    (e : Fin k ⊕ Fin l ≃ Fin n) :
    (sum ρ₁ ρ₂ e).discriminantExponent = ρ₁.discriminantExponent + ρ₂.discriminantExponent := by
  let := ρ₁.mulAction
  let := ρ₂.mulAction
  let := (sum ρ₁ ρ₂ e).mulAction
  let E := (Equiv.sumProdDistrib (Fin k) (Fin l) (Fin m)).symm.trans
    (e.prodCongr (Equiv.refl (Fin m)))
  rw [discriminantExponent_def, ← orbitDiscriminantExponent_eq_of_equiv K E
    (fun σ x ↦ by rcases x with ⟨i, a⟩ | ⟨j, a⟩ <;> simp [E])]
  exact orbitDiscriminantExponent_sum K

variable [NeZero m]

/-- The **counting function** of a wreath Galois set ([Wood 2008, (4)–(5)]):
`c(ρ) = d(X) - (m - 1) · d(Y)` for the action on `X = Fin n × Fin m` and its base on `Y = Fin n`.
For the Galois set of a tower `M / L / K` it is the valuation of
`Disc(L / K) · N_{L/K}(Disc(M / L))` by the tower law for discriminants, which is not proved in
this file. The truncated subtraction is exact
(`TauCeti.WreathGaloisSet.conductor_add_mul_base_discriminantExponent`). For `m = 2` it is the Artin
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

/-- **The tower bound for wreath Galois sets**: `m · d(Y) ≤ d(X)` for the action on
`X = Fin n × Fin m` and its base on `Y = Fin n`. For a tower `M / L / K` of étale algebras with
`[M : L] = m` this is `m · d(L / K) ≤ d(M / K)`. -/
theorem mul_base_discriminantExponent_le (ρ : WreathGaloisSet K m n) :
    m * ρ.base.discriminantExponent ≤ ρ.discriminantExponent := by
  let := ρ.mulAction
  let := ρ.base.mulAction
  rw [discriminantExponent_def, GaloisSet.discriminantExponent_def]
  refine mul_orbitDiscriminantExponent_le K Prod.fst (fun σ x ↦ ρ.fst_val_apply σ x)
    (fun x ↦ Subgroup.isOpen_mono (fun σ hσ ↦ ?_) ρ.isOpen_ker) fun i ↦ ?_
  · rw [MonoidHom.mem_ker] at hσ
    simp [MulAction.mem_stabilizer_iff, hσ]
  · simpa using Nat.card_le_card_of_injective (fun a : Fin m ↦ (⟨(i, a), rfl⟩ : {x // x.1 = i}))
      fun a b h ↦ by simpa using congrArg (fun x ↦ x.val.2) h

/-- The truncated subtraction in the counting function is exact:
`c(ρ) + (m - 1) · d(Y) = d(X)`. -/
theorem conductor_add_mul_base_discriminantExponent (ρ : WreathGaloisSet K m n) :
    ρ.conductor + (m - 1) * ρ.base.discriminantExponent = ρ.discriminantExponent :=
  Nat.sub_add_cancel <| (Nat.mul_le_mul_right _ (Nat.sub_le m 1)).trans
    ρ.mul_base_discriminantExponent_le

/-- The counting function of a disjoint union of two wreath Galois sets is the sum of their
counting functions. -/
@[simp]
theorem conductor_sum (ρ₁ : WreathGaloisSet K m k) (ρ₂ : WreathGaloisSet K m l)
    (e : Fin k ⊕ Fin l ≃ Fin n) :
    (sum ρ₁ ρ₂ e).conductor = ρ₁.conductor + ρ₂.conductor := by
  have h₁ := ρ₁.conductor_add_mul_base_discriminantExponent
  have h₂ := ρ₂.conductor_add_mul_base_discriminantExponent
  have h := (sum ρ₁ ρ₂ e).conductor_add_mul_base_discriminantExponent
  rw [discriminantExponent_sum, base_sum, GaloisSet.discriminantExponent_sum, mul_add] at h
  omega

end WreathGaloisSet

/-- For `m = 1` the counting function of a wreath Galois set is the discriminant exponent of its
base. -/
theorem WreathGaloisSet.conductor_eq_base (ρ : WreathGaloisSet K 1 n) :
    ρ.conductor = ρ.base.discriminantExponent := by
  simp [conductor_def, discriminantExponent_eq_base]

/-- For `n = 1` the base has weight zero, so the counting function of a wreath Galois set is the
discriminant exponent of its action on the only fibre. -/
theorem WreathGaloisSet.conductor_eq_fiberEquiv [NeZero m] (ρ : WreathGaloisSet K m 1) :
    ρ.conductor = (fiberEquiv ρ).discriminantExponent := by
  simp [conductor_def, discriminantExponent_eq_fiberEquiv]

variable (K) in
/-- The **wreath mass** `W_{m,n}(K) = (1 / ((m!)^n n!)) ∑_ρ q ^ (-c(ρ))` of a nonarchimedean local
field `K`, summed over the wreath Galois sets for `S_m ≀ S_n`, where `q` is the residue cardinality
of `K` and `c` Wood's counting function. It uses Kedlaya's normalization
([Kedlaya 2007, Def. 2.2]), dividing by the order `|S_m ≀ S_n| = (m!)^n n!` of the group, which
[Wood 2008] does not divide by. For `m = 2`, `c` is the Artin conductor of the signed permutation
representation, so `W_{2,n}(K)` is Kedlaya's total mass of `(K, W(B_n))`
([Kedlaya 2007, Lemma 8.4]). -/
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
  rw [wreathMass_def, etaleMass_def, ← WreathGaloisSet.baseEquiv.tsum_eq]
  simp [WreathGaloisSet.conductor_eq_base]

variable (K) in
/-- **The wreath product over one fibre is the symmetric group**: `S_m ≀ S_1 = S_m`, and the
wreath mass for `n = 1` is the étale mass, `W_{m,1}(K) = M_m(K)`. -/
@[simp]
theorem wreathMass_one_right (m : ℕ) [NeZero m] : wreathMass K m 1 = etaleMass K m := by
  rw [wreathMass_def, etaleMass_def, ← WreathGaloisSet.fiberEquiv.tsum_eq]
  simp [WreathGaloisSet.conductor_eq_fiberEquiv]

variable (K) in
/-- The **transitive wreath mass** `T_{m,n}(K)`: the part of the wreath mass `W_{m,n}(K)` coming
from the wreath Galois sets whose base is transitive, `(1 / ((m!)^n n!)) ∑_ρ q ^ (-c(ρ))`. These
are the towers `M / L / K` in which `L` is a field. -/
def wreathTransitiveMass (m n : ℕ) [NeZero m] : ℝ≥0∞ :=
  ((m.factorial : ℝ≥0∞) ^ n * n.factorial)⁻¹ *
    ∑' ρ : {ρ : WreathGaloisSet K m n // ρ.base.IsTransitive},
      1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ ρ.val.conductor

variable (K) in
/-- The transitive wreath mass is `1 / ((m!)^n n!)` times the sum of `q ^ (-c(ρ))` over the wreath
Galois sets with transitive base. -/
theorem wreathTransitiveMass_def (m n : ℕ) [NeZero m] :
    wreathTransitiveMass K m n = ((m.factorial : ℝ≥0∞) ^ n * n.factorial)⁻¹ *
      ∑' ρ : {ρ : WreathGaloisSet K m n // ρ.base.IsTransitive},
        1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ ρ.val.conductor :=
  (rfl)

section Recursion

variable [NeZero m]

variable (K m) in
/-- The unnormalized wreath mass `∑_ρ q ^ (-c(ρ))` over the wreath Galois sets of size `n`. -/
private def wreathSum (n : ℕ) : ℝ≥0∞ :=
  ∑' ρ : WreathGaloisSet K m n, 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ ρ.conductor

variable (K m) in
/-- The unnormalized transitive wreath mass: `∑_ρ q ^ (-c(ρ))` over the wreath Galois sets of
size `n` with transitive base. -/
private def wreathTransitiveSum (n : ℕ) : ℝ≥0∞ :=
  ∑' ρ : {ρ : WreathGaloisSet K m n // ρ.base.IsTransitive},
    1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ ρ.val.conductor

variable (K m) in
/-- The wreath mass is the normalized `wreathSum`. -/
private theorem wreathMass_eq_mul_wreathSum (n : ℕ) :
    wreathMass K m n = ((m.factorial : ℝ≥0∞) ^ n * n.factorial)⁻¹ * wreathSum K m n := by
  rw [wreathMass_def, wreathSum]

variable (K m) in
/-- The transitive wreath mass is the normalized `wreathTransitiveSum`. -/
private theorem wreathTransitiveMass_eq_mul_wreathTransitiveSum (n : ℕ) :
    wreathTransitiveMass K m n =
      ((m.factorial : ℝ≥0∞) ^ n * n.factorial)⁻¹ * wreathTransitiveSum K m n := by
  rw [wreathTransitiveMass_def, wreathTransitiveSum]

/-- The wreath Galois sets in which `i₀` has base orbit `s` contribute the product of the
transitive sum of size `#s` and the full sum of size `n - #s`. -/
private theorem tsum_orbit_eq {i₀ : Fin n} {s : Finset (Fin n)} (hi₀ : i₀ ∈ s) :
    ∑' ρ : {ρ : WreathGaloisSet K m n //
        letI := ρ.base.mulAction; MulAction.orbit Gal(SeparableClosure K/K) i₀ = s},
      1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ ρ.val.conductor =
      wreathTransitiveSum K m s.card * wreathSum K m (n - s.card) := by
  classical
  have hcard : Fintype.card {j : Fin n // j ∉ (s : Set (Fin n))} = n - s.card := by
    simp [Fintype.card_subtype_compl]
  let e₁ : Fin s.card ≃ (s : Set (Fin n)) :=
    s.equivFin.symm.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe.symm)
  let e₂ : Fin (n - s.card) ≃ {j : Fin n // j ∉ (s : Set (Fin n))} :=
    (Fintype.equivFinOfCardEq hcard).symm
  rw [wreathTransitiveSum, wreathSum, ← (WreathGaloisSet.orbitSumEquiv hi₀ e₁ e₂).tsum_eq,
    tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ρ₁ ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun ρ₂ ↦ ?_
  rw [WreathGaloisSet.coe_orbitSumEquiv_apply, WreathGaloisSet.conductor_sum, pow_add,
    one_div, ENNReal.mul_inv (.inr (by simp)) (.inl (by simp)), one_div, one_div]

/-- Splitting the wreath Galois sets of size `n` by the base orbit `s` of a label `i₀`. -/
private theorem wreathSum_eq_sum_orbit (i₀ : Fin n) :
    wreathSum K m n =
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))) with i₀ ∈ s,
        wreathTransitiveSum K m s.card * wreathSum K m (n - s.card) := by
  classical
  -- The base orbit of `i₀`, as a finset.
  let F (ρ : WreathGaloisSet K m n) : Finset (Fin n) :=
    {j | j ∈ (letI := ρ.base.mulAction; MulAction.orbit Gal(SeparableClosure K/K) i₀)}
  have hF (ρ : WreathGaloisSet K m n) (s : Finset (Fin n)) :
      F ρ = s ↔ (letI := ρ.base.mulAction; MulAction.orbit Gal(SeparableClosure K/K) i₀) = s := by
    rw [← Finset.coe_inj, Finset.coe_filter_univ, Set.ofPred_mem_eq]
  rw [wreathSum, ← tsum_fiberwise (fun ρ : WreathGaloisSet K m n ↦
      1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ ρ.conductor) F, tsum_fintype,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (i₀ ∈ ·),
    Finset.sum_eq_zero (s := {s | i₀ ∉ s}) fun s hs ↦ ?_, add_zero]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← tsum_orbit_eq (Finset.mem_filter.1 hs).2]
    exact (Equiv.subtypeEquivRight fun ρ ↦ hF ρ s).tsum_eq
      fun ρ ↦ 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ ρ.val.conductor
  · refine tsum_eq_zero_iff.2 fun ρ ↦ ((Finset.mem_filter.1 hs).2 ?_).elim
    have hρ : F ρ = s := ρ.property
    rw [← hρ]
    let := ρ.val.base.mulAction
    simp [F]

/-- `(1 / ((m!)^n n!)) · C(n, k)` splits into the normalizations in sizes `k` and `n - k`. -/
private theorem inv_mul_choose (m : ℕ) (hk : k ≤ n) :
    ((m.factorial : ℝ≥0∞) ^ n * n.factorial)⁻¹ * n.choose k =
      ((m.factorial : ℝ≥0∞) ^ k * k.factorial)⁻¹ *
        ((m.factorial : ℝ≥0∞) ^ (n - k) * (n - k).factorial)⁻¹ := by
  have hn : m.factorial ^ n * n.factorial = n.choose k *
      ((m.factorial ^ k * k.factorial) * (m.factorial ^ (n - k) * (n - k).factorial)) := by
    rw [← Nat.choose_mul_factorial_mul_factorial hk,
      show m.factorial ^ n = m.factorial ^ k * m.factorial ^ (n - k) by
        rw [← pow_add, Nat.add_sub_cancel' hk]]
    ring
  have hc := congrArg (Nat.cast : ℕ → ℝ≥0∞) hn
  push_cast at hc
  have h0 : (n.choose k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
  have htop (j : ℕ) : (m.factorial : ℝ≥0∞) ^ j * j.factorial ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (ENNReal.natCast_ne_top _)
  rw [hc, ENNReal.mul_inv (.inl h0) (.inl (ENNReal.natCast_ne_top _)), mul_comm, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_mul,
    ENNReal.mul_inv (.inr (htop _)) (.inl (htop _))]

variable (K) in
/-- **The orbit recursion for the wreath mass** ([Kedlaya 2007, §8], [Wood 2008, §2]):
`n · W_{m,n} = ∑_{k=1}^{n} k · T_{m,k} · W_{m,n-k}`, where `T_{m,k}` is the transitive wreath
mass. It is the exponential formula in recursion form: a wreath Galois set splits into the
fibres over the base orbit of a label, of some size `k`, and the fibres over the other labels,
and the counting function adds over these pieces. -/
theorem wreathMass_recursion (n : ℕ) :
    n * wreathMass K m n =
      ∑ k ∈ Finset.Icc 1 n, k * wreathTransitiveMass K m k * wreathMass K m (n - k) := by
  classical
  -- Counting the pairs of a label and its base orbit.
  have hcount : (n : ℝ≥0∞) * wreathSum K m n =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k • (k * (wreathTransitiveSum K m k * wreathSum K m (n - k))) := by
    calc (n : ℝ≥0∞) * wreathSum K m n = ∑ _i₀ : Fin n, wreathSum K m n := by simp
      _ = ∑ i₀ : Fin n, ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))) with i₀ ∈ s,
            wreathTransitiveSum K m s.card * wreathSum K m (n - s.card) :=
          Finset.sum_congr rfl fun i₀ _ ↦ wreathSum_eq_sum_orbit i₀
      _ = ∑ s : Finset (Fin n), ∑ _i₀ ∈ Finset.univ with _i₀ ∈ s,
            wreathTransitiveSum K m s.card * wreathSum K m (n - s.card) :=
          Finset.sum_comm' fun _ _ ↦ by simp
      _ = ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
            (s.card : ℝ≥0∞) * (wreathTransitiveSum K m s.card * wreathSum K m (n - s.card)) := by
          simp
      _ = _ := by
          rw [Finset.sum_powerset_apply_card
              (fun k ↦ (k : ℝ≥0∞) * (wreathTransitiveSum K m k * wreathSum K m (n - k))),
            Finset.card_univ, Fintype.card_fin]
  rw [wreathMass_eq_mul_wreathSum, ← mul_assoc, mul_comm (n : ℝ≥0∞), mul_assoc, hcount,
    Finset.mul_sum]
  refine (Finset.sum_subset (fun k hk ↦ ?_) fun k hk hk' ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun k hk ↦ ?_)
  · rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.2 (Nat.lt_succ_of_le hk.2)
  · obtain rfl : k = 0 := by
      rw [Finset.mem_Icc] at hk'
      rw [Finset.mem_range] at hk
      omega
    simp
  · rw [wreathTransitiveMass_eq_mul_wreathTransitiveSum, wreathMass_eq_mul_wreathSum,
      nsmul_eq_mul, ← mul_assoc, ← mul_assoc, inv_mul_choose m (Finset.mem_Icc.1 hk).2]
    ring

end Recursion

end TauCeti
