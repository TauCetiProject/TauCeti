/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Algebra.Module.GradedModule.SignOperator
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Presentation
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial
public import TauCeti.QuantumGroups.QuantumInteger.Neg

import Mathlib.Algebra.Field.NegOnePow
import TauCeti.Algebra.Ring.Parity
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable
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
When `s_y` acts by `(-1)^⟨λ, y⟩` on the weight `λ`, these are the formulas of Lusztig's comparison
of the modified algebras at `q` and `-q`. Divided powers and toral binomials go to their namesakes
up to a sign and a factor `s_z`; these values are what a comparison of the integral forms uses.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsSignAction`: sign operators for an algebra map out of the
  quantized enveloping algebra.
* `TauCeti.QuantizedEnvelopingAlgebra.signComparison`: the comparison map.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.SignCommutes.serreSum_twist`: the quantum Serre sum at `-q`
  of the family `xᵢ s_(zᵢ)` is a multiple of the one at `q` of the family `xᵢ`, when `⟨αᵢ, zᵢ⟩` is
  even and `⟨αⱼ, zᵢ⟩ + ⟨αᵢ, zⱼ⟩` has the parity of `dᵢaᵢⱼ`.
* `TauCeti.QuantizedEnvelopingAlgebra.signComparison_e`, `signComparison_f`, `signComparison_k`:
  the values on the generators.
* `TauCeti.QuantizedEnvelopingAlgebra.signComparison_quantumDividedPower_e`,
  `signComparison_quantumDividedPower_f`, `signComparison_toralBinomial`,
  `signComparison_simpleToralBinomial`: the values on divided powers and toral binomials.
* `TauCeti.QuantizedEnvelopingAlgebra.isSignAction_signOperator`: on a module graded by its weight
  spaces, the operators `InternalGrading.signOperator` are sign operators, so the algebra at `-q`
  acts on the module.
* `TauCeti.QuantizedEnvelopingAlgebra.signComparison_signOperator_k_apply`: under this action, `K_y`
  acts by `(-q)^⟨λ, y⟩` on the weight space of weight `λ` for the algebra at `q`.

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

/-- The definition of `SignCommutes`. -/
theorem signCommutes_iff : SignCommutes D K s x ↔ ∀ i y,
    s (.ofAdd y) * x i = (-1 : K) ^ D.pairing (D.root i) y • (x i * s (.ofAdd y)) :=
  Iff.rfl

/-- The sign operator `s_y` commutes with `xᵢ ^ n` up to the sign `(-1)^(n⟨αᵢ, y⟩)`. -/
theorem SignCommutes.pow_right (hx : SignCommutes D K s x) (i : ι) (y : Y) (n : ℕ) :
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
  rw [quantumDividedPower_neg_parameter_pow, quantumDividedPower_def, quantumDividedPower_def,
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
    rw [quantumDividedPower_def, mul_smul_comm, hx.pow_right, smul_comm, smul_mul_assoc]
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
      have hz : (r + t) • z + w = r • z + (w + t • z) := by rw [add_smul]; abel
      simp only [hz, ofAdd_add, map_mul, mul_assoc]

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
    (hi : Even (D.pairing (D.root i) (z i)))
    (hz : Even (D.pairing (D.root j) (z i) + D.pairing (D.root i) (z j) -
      D.symmetrizer i * D.cartan i j)) :
    serreSum D (-q) (fun l => x l * s (.ofAdd (z l))) i j =
      (-1 : K) ^ ((D.symmetrizer i * (D.serreLength i j).choose 2 : ℕ) +
          D.serreLength i j * D.pairing (D.root i) (z j)) •
        (serreSum D q x i j * s (.ofAdd (D.serreLength i j • z i + z j))) := by
  obtain rfl | hij := eq_or_ne i j
  · simp [serreSum_def]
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
  apply neg_one_zpow_eq_of_even_sub
  obtain ⟨m, hm⟩ := hz
  have := even_serre_sign (r := r) (t := t) (cr := r.choose 2) (ct := t.choose 2)
    (cN := (r + t).choose 2) (by exact_mod_cast Nat.add_choose_two r t)
    (by rw [← D.natCast_serreLength hij, ht, Nat.cast_add]) hm
  rw [ht]
  push_cast
  exact this

/-! ### The comparison map -/

variable [DecidableEq ι] {q : K}

/-- Sign operators for an algebra map `ρ` out of the quantized enveloping algebra: elements `s_y`
with `s_y² = 1`, commuting with the images of the `K_z`, and with those of `Eᵢ` and `Fᵢ` up to the
sign `(-1)^⟨αᵢ, y⟩`. On a module graded by its weight spaces, the operators acting by `(-1)^⟨λ, y⟩`
on the weight space of weight `λ` satisfy this (`isSignAction_signOperator`). -/
structure IsSignAction (ρ : QuantizedEnvelopingAlgebra D q →ₐ[K] A) (s : Multiplicative Y →* A) :
    Prop where
  mul_self (y : Y) : s (.ofAdd y) * s (.ofAdd y) = 1
  signCommutes_e : SignCommutes D K s fun i => ρ (e D q i)
  signCommutes_f : SignCommutes D K s fun i => ρ (f D q i)
  commute_k (y z : Y) : Commute (s (.ofAdd y)) (ρ (k D q z))

/-- Since the sign operators have square one, `s_(-y) = s_y`. -/
theorem IsSignAction.map_ofAdd_neg {ρ : QuantizedEnvelopingAlgebra D q →ₐ[K] A}
    (h : IsSignAction ρ s) (y : Y) : s (.ofAdd (-y)) = s (.ofAdd y) :=
  left_inv_eq_right_inv
    (by rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]) (h.mul_self y)

section Tuple

variable {ρ : QuantizedEnvelopingAlgebra D q →ₐ[K] A} (h : IsSignAction ρ s)
  (C : (diagramGraph D.cartan).Coloring Bool)

omit [DecidableEq ι] in
private theorem pairing_root_simpleTorus_eq_zero_of_color_eq {i j : ι} (hij : i ≠ j)
    (hC : C i = C j) : D.pairing (D.root i) (D.simpleTorus j) = 0 := by
  rw [D.pairing_root_simpleTorus, D.cartan_apply_eq_zero_of_color_eq C hij hC, mul_zero]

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
  · have h0 := D.cartan_apply_eq_zero_of_color_eq C hij hC
    have h1 := pairing_root_simpleTorus_eq_zero_of_color_eq C hij.symm hC.symm
    have h2 := pairing_root_simpleTorus_eq_zero_of_color_eq C hij hC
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
      apply neg_one_zpow_eq_of_even_sub
      obtain ⟨m, rfl⟩ := hε
      exact ⟨-(m * D.pairing (D.root i) y), by ring⟩

omit [DecidableEq ι] in
private theorem pairing_signTorus_comm {i j : ι} (hij : i ≠ j) :
    D.pairing (D.root j) (signTorus D (C i) i) =
      D.pairing (D.root i) (signTorus D (!C j) j) := by
  by_cases hC : C i = C j
  · have h1 := pairing_root_simpleTorus_eq_zero_of_color_eq C hij.symm hC.symm
    have h2 := pairing_root_simpleTorus_eq_zero_of_color_eq C hij hC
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
  have h3 : ρ (e D q i * f D q i) - ρ (f D q i * e D q i) =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (ρ (k D q (D.simpleTorus i)) - ρ (k D q (-D.simpleTorus i))) := by
    rw [← map_sub, e_mul_f_sub_f_mul_e_self, map_smul, map_sub, simpleK_def, simpleKInv_def]
  calc _ = (-1 : K) ^ D.symmetrizer i • ((ρ (e D q i * f D q i) - ρ (f D q i * e D q i)) *
        s (.ofAdd (D.simpleTorus i))) := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (twistScalar K D (!C i) i),
          twistScalar_mul_not, h1, h2, ← smul_sub, ← sub_mul]
    _ = _ := by rw [h3, h.map_ofAdd_neg, ← sub_mul, hq, mul_smul, smul_mul_assoc]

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
  have h4 : ρ (e D q i) * ρ (f D q j) - ρ (f D q j) * ρ (e D q i) = 0 := by
    rw [← map_mul, ← map_mul, ← map_sub, e_mul_f_sub_f_mul_e_of_ne D q hij, map_zero]
  -- By `h3` the two products carry the same sign.
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (twistScalar K D (!C j) j), h1, h2, h3]
  rw [← smul_sub, ← smul_sub, ← sub_mul, h4, zero_mul, smul_zero, smul_zero]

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
  rw [serreSum_smul, hx.serreSum_twist q (fun l => signTorus D (g (C l)) l)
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

/-- The image of `K_y` is `ρ(K_y) s_y`. -/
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
  · rw [quantumDividedPower_smul, quantumDividedPower_neg_parameter_pow, smul_smul, ← pow_mul,
      ← pow_add, mul_add, add_comm]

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
  · rw [quantumDividedPower_smul, quantumDividedPower_neg_parameter_pow, smul_smul, ← pow_mul,
      ← pow_add, mul_add, add_comm]
  · exact h.signCommutes_f.quantumDividedPower_twist q _ i _ (by simp) n

variable (D q) in
/-- The last factor of the toral binomial `[K_y; c choose m + 1]` in the parameter `u`. -/
private def toralFactor (u : K) (y : Y) (c : ℤ) (m : ℕ) : QuantizedEnvelopingAlgebra D q :=
  (u ^ ((m : ℤ) + 1) - u ^ (-((m : ℤ) + 1)))⁻¹ •
    (u ^ (c - m) • k D q y - u ^ ((m : ℤ) - c) • k D q (-y))

private theorem toralBinomial_succ_eq_mul_toralFactor (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    toralBinomial D q u y c (m + 1) = toralBinomial D q u y c m * toralFactor D q u y c m := by
  rw [toralBinomial_succ, toralFactor]

include h in
private theorem commute_toralFactor (z : Y) (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    Commute (s (.ofAdd z)) (ρ (toralFactor D q u y c m)) := by
  rw [toralFactor, map_smul, map_sub, map_smul, map_smul]
  exact (((h.commute_k z y).smul_right _).sub_right
    ((h.commute_k z (-y)).smul_right _)).smul_right _

/-- The image of a factor of the toral binomial in the parameter `(-u)^d`. -/
private theorem signComparison_toralFactor (u : K) (d : ℕ) (y : Y) (c : ℤ) (m : ℕ) :
    signComparison h C hgen (toralFactor D (-q) ((-u) ^ d) y c m) =
      (-1 : K) ^ (d * (c + 1)) • (ρ (toralFactor D q (u ^ d) y c m) * s (.ofAdd y)) := by
  have hu (n : ℤ) : ((-u) ^ d) ^ n = (-1) ^ (d * n) * (u ^ d) ^ n := by
    rw [← neg_one_mul, mul_pow, mul_zpow, ← zpow_natCast (-1 : K) d, ← zpow_mul]
  have h1 : ((-u) ^ d) ^ ((m : ℤ) + 1) - ((-u) ^ d) ^ (-((m : ℤ) + 1)) =
      (-1) ^ (d * ((m : ℤ) + 1)) * ((u ^ d) ^ ((m : ℤ) + 1) - (u ^ d) ^ (-((m : ℤ) + 1))) := by
    rw [hu, hu, mul_sub, neg_one_zpow_eq_of_even_sub (a := d * -((m : ℤ) + 1))
      (b := d * ((m : ℤ) + 1)) ⟨-(d * ((m : ℤ) + 1)), by ring⟩]
  have h2 : ((-u) ^ d) ^ ((m : ℤ) - c) = (-1) ^ (d * (c - m)) * (u ^ d) ^ ((m : ℤ) - c) := by
    rw [hu, neg_one_zpow_eq_of_even_sub (a := d * ((m : ℤ) - c)) (b := d * (c - m))
      ⟨d * ((m : ℤ) - c), by ring⟩]
  have hsign : (-1 : K) ^ (d * (c + 1)) =
      ((-1) ^ (d * ((m : ℤ) + 1)))⁻¹ * (-1) ^ (d * (c - m)) := by
    rw [← zpow_neg, ← zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
    exact neg_one_zpow_eq_of_even_sub ⟨d * ((m : ℤ) + 1), by ring⟩
  rw [toralFactor, toralFactor, h1, h2, hu (c - m), hsign, mul_inv]
  simp only [map_smul, map_sub, signComparison_k, h.map_ofAdd_neg, sub_mul, smul_mul_assoc,
    smul_sub, smul_smul]
  congr 2 <;> ring

/-- The image of the toral binomial `[K_y; c choose m]` in the parameter `(-u)^d`: it is
`(-1)^(d m (c+1)) [K_y; c choose m] s_y^m`, with the binomial in the parameter `u^d`. -/
theorem signComparison_toralBinomial (u : K) (d : ℕ) (y : Y) (c : ℤ) (m : ℕ) :
    signComparison h C hgen (toralBinomial D (-q) ((-u) ^ d) y c m) =
      (-1 : K) ^ (d * (m * (c + 1))) •
        (ρ (toralBinomial D q (u ^ d) y c m) * s (.ofAdd (m • y))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsign : (-1 : K) ^ (d * (((m + 1 : ℕ) : ℤ) * (c + 1))) =
        (-1) ^ (d * (m * (c + 1))) * (-1) ^ (d * (c + 1)) := by
      rw [← zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
      push_cast
      ring_nf
    rw [toralBinomial_succ_eq_mul_toralFactor, map_mul, ih, signComparison_toralFactor,
      smul_mul_smul_comm, (commute_toralFactor h _ _ _ _ _).mul_mul_mul_comm, ← hsign]
    rw [toralBinomial_succ_eq_mul_toralFactor, map_mul ρ, succ_nsmul, ofAdd_add, map_mul s]

/-- The image of the simple-coroot binomial `[Kᵢ; 0 choose m]`. -/
theorem signComparison_simpleToralBinomial (i : ι) (m : ℕ) :
    signComparison h C hgen (simpleToralBinomial D (-q) i m) =
      (-1 : K) ^ (D.symmetrizer i * m) •
        (ρ (simpleToralBinomial D q i m) * s (.ofAdd (m • D.simpleTorus i))) := by
  rw [simpleToralBinomial_def, simpleToralBinomial_def, signComparison_toralBinomial]
  congr 1
  rw [zero_add, mul_one, ← zpow_natCast, Nat.cast_mul]

end Tuple

/-! ### Weight modules -/

section WeightModule

variable [DecidableEq X] {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {G : InternalGrading K M X} (hG : ∀ lam, G.piece lam = weightSpace D q M lam)

include hG in
/-- On a module which is the direct sum of its weight spaces, the operators acting by `(-1)^⟨λ, y⟩`
on the weight space of weight `λ` are sign operators for the action of the quantized enveloping
algebra. The weight spaces are independent when `q` is nonzero and not a root of unity, by
`iSupIndep_weightSpace`. -/
theorem isSignAction_signOperator :
    IsSignAction (Algebra.lsmul K K M : QuantizedEnvelopingAlgebra D q →ₐ[K] Module.End K M)
      (G.signOperator D.pairing) := by
  have hsmul (n : ℤ) (T : Module.End K M) : ((n.negOnePow : ℤˣ) : ℤ) • T = (-1 : K) ^ n • T := by
    rw [← Int.cast_smul_eq_zsmul K, Int.cast_negOnePow]
  refine ⟨fun y => G.signOperator_mul_self _ _, fun i y => ?_, fun i y => ?_, fun y z => ?_⟩
  · refine ((LinearMap.isHomogeneous_def.2 fun μ m hm => ?_ : LinearMap.IsHomogeneous _ G.piece
      G.piece (D.root i)).signOperator_mul D.pairing y).trans (hsmul _ _)
    rw [hG] at hm ⊢
    rw [Algebra.lsmul_apply]
    exact e_smul_mem_weightSpace hm i
  · refine ((LinearMap.isHomogeneous_def.2 fun μ m hm => ?_ : LinearMap.IsHomogeneous _ G.piece
      G.piece (-D.root i)).signOperator_mul D.pairing y).trans ((hsmul _ _).trans ?_)
    · rw [hG] at hm ⊢
      rw [← sub_eq_add_neg, Algebra.lsmul_apply]
      exact f_smul_mem_weightSpace hm i
    · rw [map_neg, LinearMap.neg_apply]
      congr 1
      exact neg_one_zpow_eq_of_even_sub ⟨-D.pairing (D.root i) y, by ring⟩
  · refine (LinearMap.isHomogeneous_def.2 fun μ m hm => ?_ : LinearMap.IsHomogeneous _ G.piece
      G.piece 0).commute_signOperator D.pairing y
    rw [add_zero]
    rw [hG] at hm ⊢
    rw [Algebra.lsmul_apply, mem_weightSpace.1 hm z]
    exact Submodule.smul_mem _ _ hm

/-- Under the action of the quantized enveloping algebra at `-q` on a module graded by its weight
spaces at `q`, the element `K_y` acts by `(-q)^⟨λ, y⟩` on the weight space of weight `λ`. -/
theorem signComparison_signOperator_k_apply (C : (diagramGraph D.cartan).Coloring Bool)
    (hq : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) (y : Y) :
    signComparison (isSignAction_signOperator hG) C hq (k D (-q) y) m =
      (-q) ^ D.pairing lam y • m := by
  rw [signComparison_k, mul_apply_eq_comp, G.signOperator_apply_of_mem _ (by rwa [hG]), map_zsmul,
    Algebra.lsmul_apply, mem_weightSpace.1 hm,
    ← Int.cast_smul_eq_zsmul K, Int.cast_negOnePow, smul_smul, ← mul_zpow, neg_one_mul]

end WeightModule

end TauCeti.QuantizedEnvelopingAlgebra
