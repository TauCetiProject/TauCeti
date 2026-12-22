/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Presentation
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial
public import TauCeti.QuantumGroups.QuantumInteger.Neg

import TauCeti.Data.Nat.Choose.Basic
import TauCeti.LinearAlgebra.End.DiagonalAction
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable
import TauCeti.LinearAlgebra.Submodule.EqOn
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic

/-!
# The sign comparison of quantized enveloping algebras

Let `D` be a Cartan datum whose Dynkin diagram has a colouring `C` by two colours; in finite type
one exists, since the diagram has no cycles. This file compares the quantized enveloping algebras
at the parameters `q` and `-q`.

In general no map from the algebra at `-q` to the algebra at `q` fixes the generators up to nonzero
scalars: when `⟨αᵢ, y⟩` is odd and `2 ≠ 0` in `K`, conjugation by `K_y` multiplies `Eᵢ` by scalars
of opposite sign in the two algebras. The comparison uses sign operators `s_y`, `y ∈ Y`; the model
example is the operators acting on the weight `λ` by `(-1)^⟨λ, y⟩`. So let `ρ` be
an algebra map from `QuantizedEnvelopingAlgebra D q` to an algebra `A` containing elements `s_y`
with the same squares and commutation relations (`IsSignAction ρ s`).
When `q` is nonzero and no `qᵢ = q^(dᵢ)` is a root of unity, we construct an algebra map
`QuantizedEnvelopingAlgebra D (-q) → A` with
* `K_y ↦ ρ(K_y) s_y`;
* `Eᵢ ↦ ρ(Eᵢ) s_(dᵢhᵢ)` and `Fᵢ ↦ (-1)^(dᵢ) ρ(Fᵢ)` if `C i` is `true`;
* `Eᵢ ↦ (-1)^(dᵢ) ρ(Eᵢ)` and `Fᵢ ↦ ρ(Fᵢ) s_(dᵢhᵢ)` if `C i` is `false`.
On a weight module these are the formulas of Lusztig's comparison of the modified algebras at `q`
and `-q`. Divided powers and toral binomials go to divided powers and toral binomials up to a sign
and a factor `s_z`, so the comparison is compatible with the integral forms.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsSignAction`: sign operators for an algebra map out of the
  quantized enveloping algebra.
* `TauCeti.QuantizedEnvelopingAlgebra.signComparison`: the comparison map.
* `TauCeti.QuantizedEnvelopingAlgebra.weightSign`: the operators acting by `(-1)^⟨λ, y⟩` on the
  weight space of weight `λ` of a type-1 weight module.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.SignCommutes.serreSum_twist`: the quantum Serre sum at `-q`
  of the family `xᵢ s_(zᵢ)` is a multiple of the one at `q` of the family `xᵢ`, when `⟨αᵢ, zᵢ⟩` is
  even and `⟨αⱼ, zᵢ⟩ + ⟨αᵢ, zⱼ⟩` has the parity of `dᵢaᵢⱼ`.
* `TauCeti.QuantizedEnvelopingAlgebra.signComparison_e`, `signComparison_f`, `signComparison_k`:
  the values on the generators.
* `TauCeti.QuantizedEnvelopingAlgebra.signComparison_quantumDividedPower_e`,
  `signComparison_quantumDividedPower_f`, `signComparison_toralBinomial`,
  `signComparison_simpleToralBinomial`: the values on the generators of the integral form.
* `TauCeti.QuantizedEnvelopingAlgebra.isSignAction_weightSign`: the operators `weightSign` are sign
  operators, so the algebra at `-q` acts on every type-1 weight module at `q`, when `q` is nonzero
  and not a root of unity.
* `TauCeti.QuantizedEnvelopingAlgebra.signComparison_weightSign_k_apply`: this action has the same
  weight spaces, with `K_y` acting by `(-q)^⟨λ, y⟩`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §33.2.
* K. McGerty, *Hall algebras and quantum Frobenius*, arXiv:math/0601150, Theorem 2.9.
-/

public section

noncomputable section

open Finset

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] {D : CartanDatum ι X Y}
  {A : Type*} [Ring A] [Algebra K A]

/-! ### Signs -/

private theorem neg_one_zpow_congr {a b : ℤ} (h : Even (a - b)) : (-1 : K) ^ a = (-1) ^ b := by
  rw [← sub_add_cancel a b, zpow_add₀ (neg_ne_zero.2 one_ne_zero), h.neg_one_zpow, one_mul]

variable (D) in
/-- The toral direction carried by the sign of a generator at `i`: `dᵢhᵢ` if `b` holds, and `0`
otherwise. -/
private def signTorus (b : Bool) (i : ι) : Y := if b then D.simpleTorus i else 0

/-- Elements `s_y` of `A` commuting with a family `x` of root vectors up to the signs
`(-1)^⟨αᵢ, y⟩`. -/
def SignCommutes (D : CartanDatum ι X Y) (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (s : Multiplicative Y →* A) (x : ι → A) : Prop :=
  ∀ i y, s (.ofAdd y) * x i = (-1 : K) ^ D.pairing (D.root i) y • (x i * s (.ofAdd y))

variable {s : Multiplicative Y →* A} {x : ι → A}

theorem signCommutes_iff : SignCommutes D K s x ↔ ∀ i y,
    s (.ofAdd y) * x i = (-1 : K) ^ D.pairing (D.root i) y • (x i * s (.ofAdd y)) :=
  Iff.rfl

theorem SignCommutes.mul_pow (hx : SignCommutes D K s x) (i : ι) (y : Y) (n : ℕ) :
    s (.ofAdd y) * x i ^ n =
      (-1 : K) ^ (n * D.pairing (D.root i) y) • (x i ^ n * s (.ofAdd y)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hx, mul_smul_comm, smul_smul,
      ← mul_assoc, ← zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
    push_cast
    ring_nf

/-- Powers of a twisted root vector `xᵢ s_y`, when `⟨αᵢ, y⟩` is even. -/
theorem SignCommutes.twist_pow (hx : SignCommutes D K s x) (i : ι) (y : Y)
    (hy : Even (D.pairing (D.root i) y)) (n : ℕ) :
    (x i * s (.ofAdd y)) ^ n = x i ^ n * s (.ofAdd (n • y)) := by
  have h : Commute (x i) (s (.ofAdd y)) := by
    rw [Commute, SemiconjBy, hx, hy.neg_one_zpow, one_smul]
  rw [h.mul_pow, ← map_pow, ← ofAdd_nsmul]

/-- Divided powers of a twisted root vector at `(-q)^d`. -/
theorem SignCommutes.quantumDividedPower_twist (hx : SignCommutes D K s x) (q : K) (d : ℕ) (i : ι)
    (y : Y) (hy : Even (D.pairing (D.root i) y)) (n : ℕ) :
    quantumDividedPower ((-q) ^ d) (x i * s (.ofAdd y)) n = (-1 : K) ^ (d * n.choose 2) •
      (quantumDividedPower (q ^ d) (x i) n * s (.ofAdd (n • y))) := by
  rw [quantumDividedPower_neg_pow, quantumDividedPower_def, quantumDividedPower_def,
    hx.twist_pow i y hy, smul_mul_assoc]

/-- Moving the sign operators to the right in one term of the twisted Serre sum. -/
private theorem SignCommutes.twist_term (hx : SignCommutes D K s x) (u : K) {i j : ι} (z w : Y)
    (hi : Even (D.pairing (D.root i) z)) (r t : ℕ) :
    quantumDividedPower u (x i) r * s (.ofAdd (r • z)) * (x j * s (.ofAdd w)) *
        (quantumDividedPower u (x i) t * s (.ofAdd (t • z))) =
      (-1 : K) ^ (r * D.pairing (D.root j) z + t * D.pairing (D.root i) w) •
        (quantumDividedPower u (x i) r * x j * quantumDividedPower u (x i) t *
          s (.ofAdd ((r + t) • z + w))) := by
  have hs (w : Y) : s (.ofAdd w) * quantumDividedPower u (x i) t =
      (-1 : K) ^ (t * D.pairing (D.root i) w) •
        (quantumDividedPower u (x i) t * s (.ofAdd w)) := by
    rw [quantumDividedPower_def, mul_smul_comm, hx.mul_pow, smul_comm, smul_mul_assoc]
  have h1 : s (.ofAdd (r • z)) * x j =
      (-1 : K) ^ (r * D.pairing (D.root j) z) • (x j * s (.ofAdd (r • z))) := by
    rw [hx, map_nsmul, nsmul_eq_mul]
  have h2 : s (.ofAdd (r • z)) * quantumDividedPower u (x i) t =
      quantumDividedPower u (x i) t * s (.ofAdd (r • z)) := by
    rw [hs, Even.neg_one_zpow, one_smul]
    rw [map_nsmul, nsmul_eq_mul]
    exact (hi.mul_left _).mul_left _
  set P := quantumDividedPower u (x i)
  calc _ = P r * (s (.ofAdd (r • z)) * x j) * (s (.ofAdd w) * P t) * s (.ofAdd (t • z)) := by
        simp only [mul_assoc]
    _ = ((-1 : K) ^ (r * D.pairing (D.root j) z) * (-1) ^ (t * D.pairing (D.root i) w)) •
        (P r * x j * (s (.ofAdd (r • z)) * P t) * (s (.ofAdd w) * s (.ofAdd (t • z)))) := by
      rw [h1, hs]
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      rw [mul_comm]
    _ = _ := by
      rw [h2, ← zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
      congr 1
      simp only [mul_assoc, ← map_mul, ← ofAdd_add]
      rw [add_smul]
      congr 5
      abel

/-- The parity that makes the signs of all terms of the twisted Serre sum agree. -/
private theorem even_serre_sign {r t d m p w a : ℤ} {cr ct cN : ℤ} (hcN : cN = cr + ct + r * t)
    (ha : r + t = 1 - a) (hm : p + w - d * a = m + m) :
    Even (d * ct + (d * cr + (r * p + t * w)) - (d * cN + (r + t) * w)) := by
  obtain ⟨c, hc⟩ := Int.even_mul_pred_self r
  obtain rfl : a = 1 - r - t := by linarith
  exact ⟨r * m - r * w - d * r * t - d * c, by
    rw [hcN]; linear_combination r * hm - d * hc⟩

/-- **The Serre sum of a twisted family.** If `⟨αᵢ, zᵢ⟩` is even and `⟨αⱼ, zᵢ⟩ + ⟨αᵢ, zⱼ⟩` has the
parity of `dᵢaᵢⱼ`, then the quantum Serre sum at `-q` of the family `xᵢ s_(zᵢ)` is, up to a sign and
a factor `s_z`, the one at `q` of the family `xᵢ`. -/
theorem SignCommutes.serreSum_twist (hx : SignCommutes D K s x) (q : K) (z : ι → Y) {i j : ι}
    (hij : i ≠ j) (hi : Even (D.pairing (D.root i) (z i)))
    (hz : Even (D.pairing (D.root j) (z i) + D.pairing (D.root i) (z j) -
      D.symmetrizer i * D.cartan i j)) :
    serreSum D (-q) (fun l => x l * s (.ofAdd (z l))) i j =
      (-1 : K) ^ ((D.symmetrizer i * (D.serreLength i j).choose 2 : ℕ) +
          D.serreLength i j * D.pairing (D.root i) (z j)) •
        (serreSum D q x i j * s (.ofAdd (D.serreLength i j • z i + z j))) := by
  rw [serreSum_def, serreSum_def, sum_mul, smul_sum]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hr))
  rw [show D.serreLength i j - r = t by omega,
    hx.quantumDividedPower_twist q _ i _ hi, hx.quantumDividedPower_twist q _ i _ hi]
  simp only [smul_mul_assoc, mul_smul_comm, hx.twist_term _ _ _ hi, smul_smul, ← ht]
  congr 1
  rw [mul_comm _ ((-1 : K) ^ r), ← zpow_natCast (-1 : K) (_ * t.choose 2),
    ← zpow_natCast (-1 : K) (_ * r.choose 2), ← zpow_add₀ (neg_ne_zero.2 one_ne_zero),
    ← zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
  congr 1
  apply neg_one_zpow_congr
  obtain ⟨m, hm⟩ := hz
  have := even_serre_sign (r := r) (t := t) (cr := r.choose 2) (ct := t.choose 2)
    (cN := (r + t).choose 2) (by rw [Nat.add_choose_two]; push_cast; rfl)
    (by rw [← D.natCast_serreLength hij, ht]; push_cast; rfl) hm
  rw [ht]
  push_cast
  exact this

/-! ### The comparison map -/

variable [DecidableEq ι] {q : K}

/-- Sign operators for an algebra map `ρ` out of the quantized enveloping algebra: elements `s_y`
with `s_y² = 1`, commuting with the images of the `K_z`, and with those of `Eᵢ` and `Fᵢ` up to the
sign `(-1)^⟨αᵢ, y⟩`. On an `X`-weight module, the operators acting by `(-1)^⟨λ, y⟩` on the weight
space of weight `λ` satisfy this. -/
structure IsSignAction (ρ : QuantizedEnvelopingAlgebra D q →ₐ[K] A) (s : Multiplicative Y →* A) :
    Prop where
  mul_self (y : Y) : s (.ofAdd y) * s (.ofAdd y) = 1
  signCommutes_e : SignCommutes D K s fun i => ρ (e D q i)
  signCommutes_f : SignCommutes D K s fun i => ρ (f D q i)
  commute_k (y z : Y) : Commute (s (.ofAdd y)) (ρ (k D q z))

section Tuple

variable {ρ : QuantizedEnvelopingAlgebra D q →ₐ[K] A} (h : IsSignAction ρ s)
  (C : (diagramGraph D.cartan).Coloring Bool)

omit [DecidableEq ι] in
/-- `SymmetrizableDatum.cartan_apply_eq_zero_of_color_eq` for the matrix `D.cartan`. -/
private theorem cartan_eq_zero_of_color_eq {i j : ι} (hij : i ≠ j) (hC : C i = C j) :
    D.cartan i j = 0 := by
  have h (A : Matrix ι ι ℤ) (hA : D.toSymmetrizableDatum.cartan = A)
      (c : (diagramGraph A).Coloring Bool) (hc : c i = c j) : A i j = 0 := by
    subst hA
    exact D.toSymmetrizableDatum.cartan_apply_eq_zero_of_color_eq c hij hc
  exact h _ D.toSymmetrizableDatum_cartan C hC

omit [DecidableEq ι] in
private theorem even_pairing_signTorus (b : Bool) (i : ι) :
    Even (D.pairing (D.root i) (signTorus D b i)) := by
  cases b <;> simp [signTorus]

omit [DecidableEq ι] in
private theorem even_pairing_signTorus_add {i j : ι} (hij : i ≠ j) (g : Bool → Bool)
    (hg : Function.Injective g) :
    Even (D.pairing (D.root j) (signTorus D (g (C i)) i) +
      D.pairing (D.root i) (signTorus D (g (C j)) j) - D.symmetrizer i * D.cartan i j) := by
  by_cases hC : C i = C j
  · have h0 := cartan_eq_zero_of_color_eq C hij hC
    have h1 : D.pairing (D.root j) (D.simpleTorus i) = 0 := by
      rw [D.pairing_root_simpleTorus_comm, D.pairing_root_simpleTorus, h0, mul_zero]
    have h2 : D.pairing (D.root i) (D.simpleTorus j) = 0 := by
      rw [D.pairing_root_simpleTorus, h0, mul_zero]
    unfold signTorus
    split_ifs <;> simp [h0, h1, h2]
  · have hg' : g (C i) ≠ g (C j) := fun h' => hC (hg h')
    have h1 : D.pairing (D.root j) (D.simpleTorus i) = D.symmetrizer i * D.cartan i j := by
      rw [D.pairing_root_simpleTorus_comm, D.pairing_root_simpleTorus]
    have h2 := D.pairing_root_simpleTorus i j
    unfold signTorus
    cases hi : g (C i) <;> cases hj : g (C j) <;> simp_all

variable (K D) in
/-- The scalar of the image of `Eᵢ` for `b = C i`, and of `Fᵢ` for `b = !C i`. -/
private def twistScalar (b : Bool) (i : ι) : K := if b then 1 else (-1) ^ D.symmetrizer i

omit [DecidableEq ι] in
private theorem twistScalar_mul_not (b : Bool) (i : ι) :
    twistScalar K D b i * twistScalar K D (!b) i = (-1) ^ D.symmetrizer i := by
  cases b <;> simp [twistScalar]

include h in
private theorem IsSignAction.map_ofAdd_neg (y : Y) : s (.ofAdd (-y)) = s (.ofAdd y) := by
  have h1 : s (.ofAdd (-y)) * s (.ofAdd y) = 1 := by
    rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
  calc s (.ofAdd (-y)) = s (.ofAdd (-y)) * (s (.ofAdd y) * s (.ofAdd y)) := by
        rw [h.mul_self, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

omit [DecidableEq ι] in
private theorem signTorus_add_not (b : Bool) (i : ι) :
    signTorus D b i + signTorus D (!b) i = D.simpleTorus i := by
  cases b <;> simp [signTorus]

include h in
private theorem conjugate_twist {x : ι → A} (hx : SignCommutes D K s x) (ε : ℤ)
    (hk : ∀ y i, ρ (k D q y) * x i * ρ (k D q (-y)) = q ^ (ε * D.pairing (D.root i) y) • x i)
    (hε : Odd ε) (y z : Y) (i : ι) :
    ρ (k D q y) * s (.ofAdd y) * (x i * s (.ofAdd z)) * (ρ (k D q (-y)) * s (.ofAdd (-y))) =
      (-q) ^ (ε * D.pairing (D.root i) y) • (x i * s (.ofAdd z)) := by
  have hc : s (.ofAdd y) * s (.ofAdd z) * s (.ofAdd (-y)) = s (.ofAdd z) := by
    rw [← map_mul, ← map_mul, ← ofAdd_add, ← ofAdd_add, add_neg_cancel_comm]
  calc _ = ρ (k D q y) * (s (.ofAdd y) * x i) * s (.ofAdd z) *
        (ρ (k D q (-y)) * s (.ofAdd (-y))) := by simp only [mul_assoc]
    _ = (-1 : K) ^ D.pairing (D.root i) y • (ρ (k D q y) * x i * (s (.ofAdd y) *
        (s (.ofAdd z) * ρ (k D q (-y))) * s (.ofAdd (-y)))) := by
      rw [hx]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = (-1 : K) ^ D.pairing (D.root i) y • (ρ (k D q y) * x i * ρ (k D q (-y)) *
        (s (.ofAdd y) * s (.ofAdd z) * s (.ofAdd (-y)))) := by
      rw [(h.commute_k z (-y)).eq, ← mul_assoc (s (.ofAdd y)), (h.commute_k y (-y)).eq]
      simp only [mul_assoc]
    _ = _ := by
      rw [hc, hk, smul_mul_assoc, smul_smul, ← neg_one_mul q, mul_zpow]
      congr 2
      apply neg_one_zpow_congr
      obtain ⟨m, rfl⟩ := hε
      exact ⟨-(m * D.pairing (D.root i) y), by ring⟩

omit [DecidableEq ι] in
private theorem pairing_signTorus_comm {i j : ι} (hij : i ≠ j) :
    D.pairing (D.root j) (signTorus D (C i) i) =
      D.pairing (D.root i) (signTorus D (!C j) j) := by
  by_cases hC : C i = C j
  · have h0 := cartan_eq_zero_of_color_eq C hij hC
    have h1 : D.pairing (D.root j) (D.simpleTorus i) = 0 := by
      rw [D.pairing_root_simpleTorus_comm, D.pairing_root_simpleTorus, h0, mul_zero]
    have h2 : D.pairing (D.root i) (D.simpleTorus j) = 0 := by
      rw [D.pairing_root_simpleTorus, h0, mul_zero]
    unfold signTorus
    split_ifs <;> simp [h1, h2]
  · have h1 := D.pairing_root_simpleTorus_comm j i
    unfold signTorus
    cases hi : C i <;> cases hj : C j <;> simp_all

include h in
private theorem commutator_self_twist (i : ι) :
    (twistScalar K D (C i) i • (ρ (e D q i) * s (.ofAdd (signTorus D (C i) i)))) *
        (twistScalar K D (!C i) i • (ρ (f D q i) * s (.ofAdd (signTorus D (!C i) i)))) -
      (twistScalar K D (!C i) i • (ρ (f D q i) * s (.ofAdd (signTorus D (!C i) i)))) *
        (twistScalar K D (C i) i • (ρ (e D q i) * s (.ofAdd (signTorus D (C i) i)))) =
      ((-q) ^ D.symmetrizer i - ((-q) ^ D.symmetrizer i)⁻¹)⁻¹ •
        (ρ (k D q (D.simpleTorus i)) * s (.ofAdd (D.simpleTorus i)) -
          ρ (k D q (-D.simpleTorus i)) * s (.ofAdd (-D.simpleTorus i))) := by
  have hs {x : ι → A} (hx : SignCommutes D K s x) (b : Bool) :
      s (.ofAdd (signTorus D b i)) * x i = x i * s (.ofAdd (signTorus D b i)) := by
    rw [hx, (even_pairing_signTorus b i).neg_one_zpow, one_smul]
  have hq : ((-q) ^ D.symmetrizer i - ((-q) ^ D.symmetrizer i)⁻¹)⁻¹ =
      (-1) ^ D.symmetrizer i * (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ := by
    rcases (D.symmetrizer i).even_or_odd with hd | hd
    · rw [hd.neg_pow, hd.neg_one_pow, one_mul]
    · rw [hd.neg_pow, hd.neg_one_pow, inv_neg, ← neg_sub', inv_neg, neg_one_mul]
  have he := hs h.signCommutes_e (!C i)
  have hf := hs h.signCommutes_f (C i)
  have h1 : ρ (e D q i) * s (.ofAdd (signTorus D (C i) i)) *
      (ρ (f D q i) * s (.ofAdd (signTorus D (!C i) i))) =
      ρ (e D q i * f D q i) * s (.ofAdd (D.simpleTorus i)) := by
    rw [mul_assoc, ← mul_assoc (s _), hf, mul_assoc, ← map_mul s, ← ofAdd_add,
      signTorus_add_not, map_mul, mul_assoc]
  have h2 : ρ (f D q i) * s (.ofAdd (signTorus D (!C i) i)) *
      (ρ (e D q i) * s (.ofAdd (signTorus D (C i) i))) =
      ρ (f D q i * e D q i) * s (.ofAdd (D.simpleTorus i)) := by
    rw [mul_assoc, ← mul_assoc (s _), he, mul_assoc, ← map_mul s, ← ofAdd_add,
      add_comm (signTorus D (!C i) i), signTorus_add_not, map_mul, mul_assoc]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (twistScalar K D (!C i) i),
    twistScalar_mul_not, h1, h2, ← smul_sub, ← sub_mul, ← map_sub, e_mul_f_sub_f_mul_e_self,
    h.map_ofAdd_neg, ← sub_mul, hq, mul_smul, map_smul, map_sub, smul_mul_assoc, simpleK_def,
    simpleKInv_def]

include h in
private theorem commutator_ne_twist {i j : ι} (hij : i ≠ j) :
    (twistScalar K D (C i) i • (ρ (e D q i) * s (.ofAdd (signTorus D (C i) i)))) *
        (twistScalar K D (!C j) j • (ρ (f D q j) * s (.ofAdd (signTorus D (!C j) j)))) -
      (twistScalar K D (!C j) j • (ρ (f D q j) * s (.ofAdd (signTorus D (!C j) j)))) *
        (twistScalar K D (C i) i • (ρ (e D q i) * s (.ofAdd (signTorus D (C i) i)))) = 0 := by
  have h1 : ρ (e D q i) * s (.ofAdd (signTorus D (C i) i)) *
      (ρ (f D q j) * s (.ofAdd (signTorus D (!C j) j))) =
      (-1 : K) ^ D.pairing (D.root j) (signTorus D (C i) i) • (ρ (e D q i) * ρ (f D q j) *
        (s (.ofAdd (signTorus D (C i) i)) * s (.ofAdd (signTorus D (!C j) j)))) := by
    rw [mul_assoc, ← mul_assoc (s _), h.signCommutes_f j]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  have h2 : ρ (f D q j) * s (.ofAdd (signTorus D (!C j) j)) *
      (ρ (e D q i) * s (.ofAdd (signTorus D (C i) i))) =
      (-1 : K) ^ D.pairing (D.root i) (signTorus D (!C j) j) • (ρ (f D q j) * ρ (e D q i) *
        (s (.ofAdd (signTorus D (C i) i)) * s (.ofAdd (signTorus D (!C j) j)))) := by
    rw [mul_assoc, ← mul_assoc (s _), h.signCommutes_e i, ← map_mul s (.ofAdd _), mul_comm,
      map_mul]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  have h3 := pairing_signTorus_comm C hij
  simp only [smul_mul_smul_comm]
  rw [mul_comm (twistScalar K D (!C j) j), ← smul_sub, h1, h2, h3, ← smul_sub, ← sub_mul,
    ← map_mul, ← map_mul, ← map_sub, e_mul_f_sub_f_mul_e_of_ne D q hij, map_zero, zero_mul,
    smul_zero, smul_zero]

/-- The images of the generators of the quantized enveloping algebra at `-q` in an algebra with
sign operators, satisfying the torus and mixed relations. -/
private def comparisonTuple : WithoutSerre.GeneratorTuple D (-q) A where
  e i := twistScalar K D (C i) i • (ρ (e D q i) * s (.ofAdd (signTorus D (C i) i)))
  f i := twistScalar K D (!C i) i • (ρ (f D q i) * s (.ofAdd (signTorus D (!C i) i)))
  k y := ρ (k D q y) * s (.ofAdd y)
  k_zero := by simp
  k_mul_k y z := by
    rw [mul_assoc, ← mul_assoc (s _), (h.commute_k y z).eq, mul_assoc, ← mul_assoc, ← map_mul,
      k_mul_k, ← map_mul, ofAdd_add]
  conjugate_e y i := by
    have := conjugate_twist h h.signCommutes_e 1 (fun y i => by
      rw [← map_mul, ← map_mul, k_mul_e_mul_k_neg, map_smul, one_mul]) odd_one y
        (signTorus D (C i) i) i
    rw [mul_smul_comm, smul_mul_assoc, this, one_mul, smul_comm]
  conjugate_f y i := by
    have := conjugate_twist h h.signCommutes_f (-1) (fun y i => by
      rw [← map_mul, ← map_mul, k_mul_f_mul_k_neg, map_smul, neg_one_mul]) ⟨-1, rfl⟩ y
        (signTorus D (!C i) i) i
    rw [mul_smul_comm, smul_mul_assoc, this, neg_one_mul, smul_comm]
  commutator_self := commutator_self_twist h C
  commutator_ne := commutator_ne_twist h C

variable (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

private theorem serreSum_comparison {x : ι → QuantizedEnvelopingAlgebra D q}
    (hx : SignCommutes D K s fun i => ρ (x i)) (g : Bool → Bool) (hg : Function.Injective g)
    {i j : ι} (hij : i ≠ j) (h0 : serreSum D q x i j = 0) :
    serreSum D (-q) (fun l => twistScalar K D (g (C l)) l •
      (ρ (x l) * s (.ofAdd (signTorus D (g (C l)) l)))) i j = 0 := by
  rw [serreSum_smul, hx.serreSum_twist q (fun l => signTorus D (g (C l)) l) hij
    (even_pairing_signTorus _ i) (even_pairing_signTorus_add C hij g hg), ← map_serreSum, h0,
    map_zero, zero_mul, smul_zero, smul_zero]

/-- **The sign comparison.** Given an algebra map `ρ` out of the quantized enveloping algebra at
`q`, sign operators `s_y` for it, and a colouring of the Dynkin diagram by two colours, this is the
algebra map out of the quantized enveloping algebra at `-q` sending `K_y` to `ρ(K_y) s_y` and the
`Eᵢ`, `Fᵢ` to the images under `ρ` of their namesakes, up to a sign and a factor `s_(dᵢhᵢ)`. The
parameter `q` is nonzero and no `q^(dᵢ)` is a root of unity. -/
def signComparison : QuantizedEnvelopingAlgebra D (-q) →ₐ[K] A :=
  lift (GeneratorTuple.ofSerre (fun i => isGenericQuantumParameter_neg_pow (hgen i))
    (comparisonTuple h C)
    (fun i _ hij => serreSum_comparison C h.signCommutes_e id Function.injective_id hij
      (serreE_eq_zero D q hij (quantumFactorial_ne_zero (hgen i) _)))
    (fun i _ hij => serreSum_comparison C h.signCommutes_f not Bool.involutive_not.injective hij
      (serreF_eq_zero D q hij (quantumFactorial_ne_zero (hgen i) _))))

@[simp] theorem signComparison_k (y : Y) :
    signComparison h C hgen (k D (-q) y) = ρ (k D q y) * s (.ofAdd y) := by
  simp [signComparison, comparisonTuple]

/-- The image of `Eᵢ`: it is `ρ(Eᵢ) s_(dᵢhᵢ)` on one part of the bipartition and `(-1)^(dᵢ) ρ(Eᵢ)`
on the other. -/
@[simp] theorem signComparison_e (i : ι) : signComparison h C hgen (e D (-q) i) =
    if C i then ρ (e D q i) * s (.ofAdd (D.simpleTorus i))
      else (-1 : K) ^ D.symmetrizer i • ρ (e D q i) := by
  simp only [signComparison, lift_e, GeneratorTuple.ofSerre_toGeneratorTuple, comparisonTuple]
  cases C i <;> simp [twistScalar, signTorus]

/-- The image of `Fᵢ`: it is `(-1)^(dᵢ) ρ(Fᵢ)` on one part of the bipartition and
`ρ(Fᵢ) s_(dᵢhᵢ)` on the other. -/
@[simp] theorem signComparison_f (i : ι) : signComparison h C hgen (f D (-q) i) =
    if C i then (-1 : K) ^ D.symmetrizer i • ρ (f D q i)
      else ρ (f D q i) * s (.ofAdd (D.simpleTorus i)) := by
  simp only [signComparison, lift_f, GeneratorTuple.ofSerre_toGeneratorTuple, comparisonTuple]
  cases C i <;> simp [twistScalar, signTorus]

/-- The image of the divided power `Eᵢ^(n)`. -/
theorem signComparison_quantumDividedPower_e (i : ι) (n : ℕ) :
    signComparison h C hgen (quantumDividedPower ((-q) ^ D.symmetrizer i) (e D (-q) i) n) =
      if C i then (-1 : K) ^ (D.symmetrizer i * n.choose 2) •
          (ρ (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n) *
            s (.ofAdd (n • D.simpleTorus i)))
        else (-1 : K) ^ (D.symmetrizer i * (n.choose 2 + n)) •
          ρ (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n) := by
  rw [map_quantumDividedPower, signComparison_e, map_quantumDividedPower]
  split_ifs with hC
  · exact h.signCommutes_e.quantumDividedPower_twist q _ i _ (by simp) n
  · rw [quantumDividedPower_smul, quantumDividedPower_neg_pow, smul_smul, ← pow_mul, ← pow_add,
      mul_add, add_comm]

/-- The image of the divided power `Fᵢ^(n)`. -/
theorem signComparison_quantumDividedPower_f (i : ι) (n : ℕ) :
    signComparison h C hgen (quantumDividedPower ((-q) ^ D.symmetrizer i) (f D (-q) i) n) =
      if C i then (-1 : K) ^ (D.symmetrizer i * (n.choose 2 + n)) •
          ρ (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n)
        else (-1 : K) ^ (D.symmetrizer i * n.choose 2) •
          (ρ (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n) *
            s (.ofAdd (n • D.simpleTorus i))) := by
  rw [map_quantumDividedPower, signComparison_f, map_quantumDividedPower]
  split_ifs with hC
  · rw [quantumDividedPower_smul, quantumDividedPower_neg_pow, smul_smul, ← pow_mul, ← pow_add,
      mul_add, add_comm]
  · exact h.signCommutes_f.quantumDividedPower_twist q _ i _ (by simp) n

/-- The image of the toral binomial `[K_y; c choose m]` in the parameter `(-u)^d`: it is
`(-1)^(d m (c+1)) [K_y; c choose m] s_y^m`, with the binomial in the parameter `u^d`. -/
theorem signComparison_toralBinomial (u : K) (d : ℕ) (y : Y) (c : ℤ) (m : ℕ) :
    signComparison h C hgen (toralBinomial D (-q) ((-u) ^ d) y c m) =
      (-1 : K) ^ (d * (m * (c + 1))) •
        (ρ (toralBinomial D q (u ^ d) y c m) * s (.ofAdd (m • y))) := by
  have hu (n : ℤ) : ((-u) ^ d) ^ n = (-1) ^ (d * n) * (u ^ d) ^ n := by
    rw [← neg_one_mul, mul_pow, mul_zpow, ← zpow_natCast (-1 : K) d, ← zpow_mul]
  induction m with
  | zero => simp
  | succ m ih =>
    have hc (b : A) : s (.ofAdd (m • y)) * (ρ (k D q y) * b) =
        ρ (k D q y) * (s (.ofAdd (m • y)) * b) := by
      rw [← mul_assoc, (h.commute_k _ _).eq, mul_assoc]
    have hc' (b : A) : s (.ofAdd (m • y)) * (ρ (k D q (-y)) * b) =
        ρ (k D q (-y)) * (s (.ofAdd (m • y)) * b) := by
      rw [← mul_assoc, (h.commute_k _ _).eq, mul_assoc]
    have hs : s (.ofAdd (m • y)) * s (.ofAdd y) = s (.ofAdd ((m + 1) • y)) := by
      rw [← map_mul, ← ofAdd_add, succ_nsmul]
    have h1 : ((-u) ^ d) ^ ((m : ℤ) + 1) - ((-u) ^ d) ^ (-((m : ℤ) + 1)) =
        (-1) ^ (d * ((m : ℤ) + 1)) * ((u ^ d) ^ ((m : ℤ) + 1) - (u ^ d) ^ (-((m : ℤ) + 1))) := by
      rw [hu, hu, mul_sub, neg_one_zpow_congr (a := d * -((m : ℤ) + 1)) (b := d * ((m : ℤ) + 1))
        ⟨-(d * ((m : ℤ) + 1)), by ring⟩]
    have h2 : ((-u) ^ d) ^ ((m : ℤ) - c) = (-1) ^ (d * (c - m)) * (u ^ d) ^ ((m : ℤ) - c) := by
      rw [hu, neg_one_zpow_congr (a := d * ((m : ℤ) - c)) (b := d * (c - m))
        ⟨d * ((m : ℤ) - c), by ring⟩]
    have hsign : (-1 : K) ^ (d * (m * (c + 1))) * (((-1) ^ (d * ((m : ℤ) + 1)))⁻¹ *
        (-1) ^ (d * (c - m))) = (-1) ^ (d * (((m + 1 : ℕ) : ℤ) * (c + 1))) := by
      rw [← zpow_neg, ← zpow_add₀ (neg_ne_zero.2 one_ne_zero),
        ← zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
      apply neg_one_zpow_congr
      exact ⟨-(d * ((m : ℤ) + 1)), by push_cast; ring⟩
    rw [toralBinomial_succ, map_mul (signComparison h C hgen), ih,
      map_smul (signComparison h C hgen), map_sub (signComparison h C hgen),
      map_smul (signComparison h C hgen), map_smul (signComparison h C hgen), signComparison_k,
      signComparison_k, h.map_ofAdd_neg, hu (c - m), h2, h1, mul_inv, mul_smul, mul_smul,
      mul_smul, ← smul_sub, toralBinomial_succ, map_mul ρ, map_smul ρ, map_sub ρ, map_smul ρ,
      map_smul ρ, ← hsign]
    simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc, smul_smul, hc,
      hc', hs]
    congr 2 <;> ring

/-- The image of the simple-coroot binomial `[Kᵢ; 0 choose m]`. -/
theorem signComparison_simpleToralBinomial (i : ι) (m : ℕ) :
    signComparison h C hgen (simpleToralBinomial D (-q) i m) =
      (-1 : K) ^ (D.symmetrizer i * m) •
        (ρ (simpleToralBinomial D q i m) * s (.ofAdd (m • D.simpleTorus i))) := by
  rw [simpleToralBinomial_def, simpleToralBinomial_def, signComparison_toralBinomial]
  congr 1
  rw [zero_add, mul_one, ← zpow_natCast]
  push_cast
  rfl

end Tuple

/-! ### Type-1 weight modules -/

section WeightModule

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

open scoped Classical in
private theorem IsTypeOneWeightModule.isInternal (hM : IsTypeOneWeightModule D q M)
    (hq : IsGenericQuantumParameter q) : DirectSum.IsInternal (weightSpace D q M) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_weightSpace hq, isTypeOneWeightModule_iff.1 hM⟩

open scoped Classical in
/-- The sign operators of a type-1 weight module at a parameter `q` which is nonzero and not a root
of unity: `s_y` acts by `(-1)^⟨λ, y⟩` on the weight space of weight `λ`. -/
def weightSign (hM : IsTypeOneWeightModule D q M) (hq : IsGenericQuantumParameter q) :
    Multiplicative Y →* Module.End K M :=
  ((hM.isInternal hq).diagonalAlgHom : (X → K) →* Module.End K M).comp
    { toFun := fun y lam => (-1) ^ D.pairing lam y.toAdd
      map_one' := by ext; simp
      map_mul' := fun y z => by ext; simp [zpow_add₀ (neg_ne_zero.2 (one_ne_zero (α := K)))] }

variable (hM : IsTypeOneWeightModule D q M) (hq : IsGenericQuantumParameter q)

/-- `s_y` acts by `(-1)^⟨λ, y⟩` on the weight space of weight `λ`. -/
theorem weightSign_apply_of_mem {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) (y : Y) :
    weightSign hM hq (.ofAdd y) m = (-1 : K) ^ D.pairing lam y • m := by
  classical
  exact (hM.isInternal hq).diagonalAlgHom_apply_of_mem _ hm

/-- The operators acting by `(-1)^⟨λ, y⟩` on the weight space of weight `λ` are sign operators for
the action of the quantized enveloping algebra on a type-1 weight module. -/
theorem isSignAction_weightSign :
    IsSignAction (Algebra.lsmul K K M : QuantizedEnvelopingAlgebra D q →ₐ[K] Module.End K M)
      (weightSign hM hq) := by
  have hne : (-1 : K) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have htop := isTypeOneWeightModule_iff.1 hM
  refine ⟨fun y => ?_, fun i y => ?_, fun i y => ?_, fun y z => ?_⟩ <;>
    refine Submodule.hom_ext_of_iSup_eq_top htop fun lam m hm => ?_
  · simp only [mul_apply_eq_comp, one_apply_eq_self, map_smul,
      weightSign_apply_of_mem hM hq hm, smul_smul, ← mul_zpow, neg_mul_neg, one_mul, one_zpow,
      one_smul]
  · simp only [mul_apply_eq_comp, LinearMap.smul_apply, map_smul, Algebra.lsmul_coe,
      weightSign_apply_of_mem hM hq hm, smul_smul,
      weightSign_apply_of_mem hM hq (e_smul_mem_weightSpace hm i)]
    rw [map_add, LinearMap.add_apply, zpow_add₀ hne, mul_comm]
  · simp only [mul_apply_eq_comp, LinearMap.smul_apply, map_smul, Algebra.lsmul_coe,
      weightSign_apply_of_mem hM hq hm, smul_smul,
      weightSign_apply_of_mem hM hq (f_smul_mem_weightSpace hm i)]
    congr 1
    rw [map_sub, LinearMap.sub_apply, ← zpow_add₀ hne]
    exact neg_one_zpow_congr ⟨-D.pairing (D.root i) y, by ring⟩
  · simp only [mul_apply_eq_comp, map_smul, Algebra.lsmul_coe,
      weightSign_apply_of_mem hM hq hm, mem_weightSpace.1 hm z]
    exact smul_comm _ _ m

/-- Under the action of the quantized enveloping algebra at `-q` on a type-1 weight module at `q`,
the element `K_y` acts by `(-q)^⟨λ, y⟩` on the weight space of weight `λ`: weight spaces keep their
weights, and the module has type 1 at `-q`. -/
theorem signComparison_weightSign_k_apply (C : (diagramGraph D.cartan).Coloring Bool)
    (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) (y : Y) :
    signComparison (isSignAction_weightSign hM hq) C hgen (k D (-q) y) m =
      (-q) ^ D.pairing lam y • m := by
  rw [signComparison_k, mul_apply_eq_comp, weightSign_apply_of_mem hM hq hm, map_smul,
    show Algebra.lsmul K K M (k D q y) m = k D q y • m from rfl, mem_weightSpace.1 hm, smul_smul,
    ← mul_zpow, neg_one_mul]

end WeightModule

end TauCeti.QuantizedEnvelopingAlgebra
