/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CubicAlgebra.IndexForm
public import TauCeti.Algebra.Polynomial.Cubic.BinaryForm
public import TauCeti.RingTheory.IntegralOrder.LocalMaximality
import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Algebra.Regular.NatCast

/-!
# Davenport–Heilbronn sets and local cubic maximality

Using the twisted action from `TauCeti.Algebra.Polynomial.Cubic.BinaryForm`, we define
`TauCeti.Cubic.davenportHeilbronnSet`, describe membership by coefficient divisibility, and prove
invariance under `GL₂(ℤ)`. For prime `p` this is the local sieve set `Uₚ` of Bhargava, Shankar
and Tsimerman: the integral binary cubic forms that are nonzero modulo `p` and have no
`GL₂(ℤ)`-translate with `p² ∣ a` and `p ∣ b`. Membership is determined modulo `p²`
(`TauCeti.Cubic.mem_davenportHeilbronnSet_iff_of_map_eq`), and a cubic lies in the set whenever
`p²` does not divide its discriminant
(`TauCeti.Cubic.mem_davenportHeilbronnSet_of_not_sq_dvd_discr`).

The main result is the **Davenport–Heilbronn criterion**: the cubic ring `R(f)` of an integral
binary cubic form `f` is maximal at a prime `p` exactly when `f ∈ Uₚ`. More generally, a
commutative ring `A` with a `ℤ`-basis `⟨1, c 1, c 2⟩` is maximal at `p` exactly when the index
form of the basis lies in `Uₚ`. Maximality at `p` is tested on ideals
(`TauCeti.IntegralOrder.isMaximalAt_iff_forall_ideal`): `A` fails to be maximal at `p` exactly
when an ideal `J ⊋ p A` has `J * J ⊆ p J`, that is when `p⁻¹ J` is an overring. If `f ∉ Uₚ`, such
an ideal is `(p, ω, θ)` when `p ∣ f` and `(p, ω)` in a basis with `p² ∣ a` and `p ∣ b`; these
give the overrings `ℤ + ℤ (ω / p) + ℤ (θ / p)` and `ℤ + ℤ (ω / p) + ℤ θ`. Conversely an element
of such a `J` outside `p A` can be moved to the second vector of a basis, and the multiplication
table in that basis puts the index form outside `Uₚ`.

## Main results

* `TauCeti.Cubic.mem_davenportHeilbronnSet_iff`: membership in terms of coefficients.
* `TauCeti.Cubic.smul_mem_davenportHeilbronnSet_iff`: `Uₚ` is `GL₂(ℤ)`-invariant.
* `Module.Basis.isMaximalAt_iff_indexForm_mem_davenportHeilbronnSet`: a ring with a `ℤ`-basis
  `⟨1, c 1, c 2⟩` is maximal at `p` iff the index form of the basis lies in `Uₚ`.
* `Cubic.CubicAlgebra.isMaximalAt_iff_mem_davenportHeilbronnSet`: `R(f)` is maximal at `p` iff
  `f ∈ Uₚ`.

## References

* H. Davenport and H. Heilbronn, *On the density of discriminants of cubic fields. II*, Proc. Roy.
  Soc. London Ser. A **322** (1971), 405–420.
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second order
  terms*, Invent. Math. **193** (2013), 439–499, §3: Lemma 13 and Theorem 14.
-/
public section

open scoped MatrixGroups Pointwise

namespace TauCeti.Cubic

/-- An integral binary cubic form lies in the Davenport–Heilbronn set at `p` if its
reduction modulo `p` is nonzero and no integral `GL₂`-translate has its first two
coefficients divisible by `p²` and `p`, respectively. -/
def davenportHeilbronnSet (p : ℕ) : Set (Cubic ℤ) :=
  {P | P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
    ∀ g : GL (Fin 2) ℤ, ¬ ((p : ℤ) ^ 2 ∣ (g • P).a ∧ (p : ℤ) ∣ (g • P).b)}

/-- An integral cubic reduces to zero modulo `p` exactly when `p` divides each coefficient. -/
theorem _root_.Cubic.map_intCast_zmod_eq_zero_iff (P : Cubic ℤ) (p : ℕ) :
    P.map (Int.castRingHom (ZMod p)) = 0 ↔
      (p : ℤ) ∣ P.a ∧ (p : ℤ) ∣ P.b ∧ (p : ℤ) ∣ P.c ∧ (p : ℤ) ∣ P.d := by
  rw [Cubic.ext_iff]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd P.a p).and
    ((ZMod.intCast_zmod_eq_zero_iff_dvd P.b p).and
      ((ZMod.intCast_zmod_eq_zero_iff_dvd P.c p).and
        (ZMod.intCast_zmod_eq_zero_iff_dvd P.d p)))

/-- Membership in `davenportHeilbronnSet p` excludes simultaneous divisibility of the
four coefficients by `p`, and the two leading-coefficient divisibilities on every translate.
Use this lemma explicitly to expand membership; `simp` instead removes translates with
`smul_mem_davenportHeilbronnSet_iff` without expanding the coefficients. -/
theorem mem_davenportHeilbronnSet_iff {p : ℕ} {P : Cubic ℤ} :
    P ∈ davenportHeilbronnSet p ↔
      (¬ ((p : ℤ) ∣ P.a ∧ (p : ℤ) ∣ P.b ∧ (p : ℤ) ∣ P.c ∧ (p : ℤ) ∣ P.d)) ∧
      ∀ g : GL (Fin 2) ℤ, ¬ ((p : ℤ) ^ 2 ∣ (g • P).a ∧ (p : ℤ) ∣ (g • P).b) :=
  (P.map_intCast_zmod_eq_zero_iff p).not.and Iff.rfl

/-- Two integral binary cubics with the same reduction modulo `p²` have equivalent membership
in `davenportHeilbronnSet p`. No primality assumption on `p` is needed.
This is not a simp lemma: neither form is a canonical representative of the reduction. -/
theorem mem_davenportHeilbronnSet_iff_of_map_eq {p : ℕ} {P Q : Cubic ℤ}
    (h : P.map (Int.castRingHom (ZMod (p ^ 2))) = Q.map (Int.castRingHom (ZMod (p ^ 2)))) :
    P ∈ davenportHeilbronnSet p ↔ Q ∈ davenportHeilbronnSet p := by
  have hp : p ∣ p ^ 2 := dvd_pow_self p (by decide)
  have reduce {F G : Cubic ℤ}
      (hFG : F.map (Int.castRingHom (ZMod (p ^ 2))) = G.map (Int.castRingHom (ZMod (p ^ 2)))) :
      F.map (Int.castRingHom (ZMod p)) = G.map (Int.castRingHom (ZMod p)) := by
    simpa only [Cubic.map_map, RingHom.eq_intCast'] using
      congrArg (Cubic.map (ZMod.castHom hp (ZMod p))) hFG
  refine (iff_of_eq (congrArg (· ≠ 0) (reduce h))).and (forall_congr' fun g ↦ ?_)
  have hg : (g • P).map (Int.castRingHom (ZMod (p ^ 2))) =
      (g • Q).map (Int.castRingHom (ZMod (p ^ 2))) := by
    rw [← Cubic.smul_map, ← Cubic.smul_map, h]
  have ha : ((g • P).a : ZMod (p ^ 2)) = (g • Q).a := by
    simpa only [Cubic.map_a, Int.coe_castRingHom] using congrArg Cubic.a hg
  have hb : ((g • P).b : ZMod p) = (g • Q).b := by
    simpa only [Cubic.map_b, Int.coe_castRingHom] using congrArg Cubic.b (reduce hg)
  have ha_dvd (a : ℤ) : (p : ℤ) ^ 2 ∣ a ↔ (a : ZMod (p ^ 2)) = 0 := by
    rw [← Int.natCast_pow]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a (p ^ 2)).symm
  simp only [ha_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ha, hb]

/-- An integral matrix translate belongs to the Davenport–Heilbronn set at `p` exactly when
the original form does. -/
@[simp] theorem smul_mem_davenportHeilbronnSet_iff {p : ℕ} (g : GL (Fin 2) ℤ) {P : Cubic ℤ} :
    g • P ∈ davenportHeilbronnSet p ↔ P ∈ davenportHeilbronnSet p := by
  simp only [mem_davenportHeilbronnSet_iff, ← Cubic.map_intCast_zmod_eq_zero_iff,
    ← Cubic.smul_map, Cubic.smul_eq_zero_iff, ← mul_smul]
  exact Iff.rfl.and ((Group.mulRight_bijective g).surjective.forall
    (p := fun k ↦ ¬ ((p : ℤ) ^ 2 ∣ (k • P).a ∧ (p : ℤ) ∣ (k • P).b))).symm

/-- The Davenport–Heilbronn set at `p` is fixed under the pointwise action of every
integral `GL₂` matrix. -/
@[simp] theorem smul_davenportHeilbronnSet (p : ℕ) (g : GL (Fin 2) ℤ) :
    g • davenportHeilbronnSet p = davenportHeilbronnSet p := by
  ext P
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_mem_davenportHeilbronnSet_iff]

/-- An integral cubic `P` lies in `davenportHeilbronnSet p` if `p²` does not divide its
discriminant. No primality assumption on `p` is needed. -/
theorem mem_davenportHeilbronnSet_of_not_sq_dvd_discr {p : ℕ} {P : Cubic ℤ}
    (h : ¬ (p : ℤ) ^ 2 ∣ P.discr) : P ∈ davenportHeilbronnSet p := by
  have discr_regroup (Q : Cubic ℤ) :
      Q.discr = Q.a * (Q.c * (18 * Q.b * Q.d - 4 * Q.c ^ 2) - Q.a * (27 * Q.d ^ 2)) +
        Q.b ^ 2 * (Q.c ^ 2 - 4 * Q.b * Q.d) := by
    simp only [Cubic.discr]
    ring
  rw [mem_davenportHeilbronnSet_iff]
  constructor
  · rintro ⟨ha, hb, hc, _⟩
    apply h
    have htail : (p : ℤ) ∣
        P.c * (18 * P.b * P.d - 4 * P.c ^ 2) - P.a * (27 * P.d ^ 2) :=
      (hc.mul_right _).sub (ha.mul_right _)
    rw [discr_regroup P]
    refine dvd_add ?_ ((pow_dvd_pow_of_dvd hb 2).mul_right _)
    rw [pow_two]
    exact mul_dvd_mul ha htail
  · rintro g ⟨ha, hb⟩
    have hQ : (p : ℤ) ^ 2 ∣ (g • P).discr := by
      rw [discr_regroup (g • P)]
      exact (ha.mul_right _).add ((pow_dvd_pow_of_dvd hb 2).mul_right _)
    have hdet : IsUnit ((↑(Matrix.GeneralLinearGroup.det g) : ℤ) ^ 2) :=
      (Matrix.GeneralLinearGroup.det g).isUnit.pow 2
    apply h
    rw [Cubic.discr_smul] at hQ
    exact hdet.dvd_mul_left.mp hQ

end TauCeti.Cubic

open Module TauCeti.Cubic TauCeti.IntegralOrder

namespace Module.Basis

variable {A : Type*} [CommRing A] (c : Basis (Fin 3) ℤ A) {p : ℕ} {J : Ideal A}

/-- If `J * J ⊆ p J`, the product of two elements of `J` is `p t`, coordinatewise. -/
private theorem exists_repr_mul_eq (hmul : J * J ≤ Ideal.span {(p : A)} * J) {x y : A}
    (hx : x ∈ J) (hy : y ∈ J) : ∃ t : A, ∀ i, c.repr (x * y) i = p * c.repr t i := by
  obtain ⟨t, -, ht⟩ := Ideal.mem_span_singleton_mul.1 (hmul (Ideal.mul_mem_mul hx hy))
  exact ⟨t, fun i ↦ by rw [← ht, ← map_natCast (algebraMap ℤ A) p, repr_smul']⟩

/-- An element of `A` with a coordinate equal to `1` is not divisible by a prime. -/
private theorem notMem_span_natCast (hp : p.Prime) {x : A} {i : Fin 3} (hx : c.repr x i = 1) :
    x ∉ Ideal.span {(p : A)} := by
  intro hmem
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
  have h := c.repr_smul' i (p : ℤ) z
  rw [map_natCast, mul_comm, hz, hx] at h
  exact hp.ne_one (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 ⟨_, h⟩))

variable {c} (hc : c 0 = 1)
include hc

/-- `Module.Basis.algebraMap_repr_add_smul_add_smul` with integer casts in place of scalar
actions, the form used with `linear_combination` below. -/
private theorem eq_intCast_add (x : A) :
    x = (c.repr x 0 : A) + (c.repr x 1 : A) * c 1 + (c.repr x 2 : A) * c 2 := by
  simpa [zsmul_eq_mul] using (c.algebraMap_repr_add_smul_add_smul hc x).symm

/-- If `J * J ⊆ p J` and `J` contains `c 1` and `c 2`, then `p` divides the index form of `c`:
every product of `c 1` and `c 2` lies in `p A`. -/
private theorem dvd_indexForm_of_mem (hmul : J * J ≤ Ideal.span {(p : A)} * J) (h1 : c 1 ∈ J)
    (h2 : c 2 ∈ J) :
    (p : ℤ) ∣ c.indexForm.a ∧ (p : ℤ) ∣ c.indexForm.b ∧ (p : ℤ) ∣ c.indexForm.c ∧
      (p : ℤ) ∣ c.indexForm.d := by
  have key {x y : A} (hx : x ∈ J) (hy : y ∈ J) (i : Fin 3) : (p : ℤ) ∣ c.repr (x * y) i := by
    obtain ⟨t, ht⟩ := exists_repr_mul_eq c hmul hx hy
    exact ⟨_, ht i⟩
  rw [c.indexForm_eq_neg_cubicForm hc]
  simp only [dvd_neg, cubicForm_a, cubicForm_b, cubicForm_c, cubicForm_d]
  exact ⟨key h1 h1 2, (key h1 h1 1).sub ((key h1 h2 2).mul_left 2),
    ((key h1 h2 1).mul_left 2).sub (key h2 h2 2), key h2 h2 1⟩

/-- If `J ⊇ p A` satisfies `J * J ⊆ p J` and contains `c 1` and an element whose coordinate along
`c 2` is prime to `p`, then `p` divides the index form of `c`. -/
private theorem dvd_indexForm_of_not_dvd (hp : p.Prime) (hJ : Ideal.span {(p : A)} ≤ J)
    (hmul : J * J ≤ Ideal.span {(p : A)} * J) (h1 : c 1 ∈ J) {y : A} (hy : y ∈ J)
    (hy2 : ¬ (p : ℤ) ∣ c.repr y 2) :
    (p : ℤ) ∣ c.indexForm.a ∧ (p : ℤ) ∣ c.indexForm.b ∧ (p : ℤ) ∣ c.indexForm.c ∧
      (p : ℤ) ∣ c.indexForm.d := by
  obtain ⟨u, v, huv⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd).2 hy2
  -- `J` contains the translate `c 2 + σ` of `c 2`, for `σ = v y₀`
  have h2 : c 2 + ((v * c.repr y 0 : ℤ) : A) ∈ J := by
    have hp' : (p : A) ∈ J := hJ (Ideal.mem_span_singleton_self _)
    have huv' : (u : A) * p + v * (c.repr y 2 : A) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → A) huv
    have key : c 2 + ((v * c.repr y 0 : ℤ) : A) =
        v * y - (v * c.repr y 1 : ℤ) * c 1 + u * c 2 * p := by
      push_cast
      linear_combination (-(v : A)) * eq_intCast_add hc y - c 2 * huv'
    rw [key]
    exact J.add_mem (J.sub_mem (J.mul_mem_left _ hy) (J.mul_mem_left _ h1))
      (J.mul_mem_left _ hp')
  -- translating `c 2` by a scalar does not change the index form
  obtain ⟨c', hc'0, hc'1, hc'2, hI⟩ := c.exists_basis_indexForm_eq_smul hc 1 0 (v * c.repr y 0)
  rw [one_smul] at hI
  rw [← hI]
  refine dvd_indexForm_of_mem hc'0 hmul (by simpa [hc'1] using h1) ?_
  rw [hc'2]
  simpa [add_comm] using h2

/-- If `J ⊇ p A` satisfies `J * J ⊆ p J` and contains `c 1`, then either `p` divides the index form
of `c`, or `p ^ 2 ∣ a` and `p ∣ b` for its first two coefficients. -/
private theorem dvd_indexForm_or (hp : p.Prime) (hJ : Ideal.span {(p : A)} ≤ J)
    (hmul : J * J ≤ Ideal.span {(p : A)} * J) (h1 : c 1 ∈ J) :
    ((p : ℤ) ∣ c.indexForm.a ∧ (p : ℤ) ∣ c.indexForm.b ∧ (p : ℤ) ∣ c.indexForm.c ∧
      (p : ℤ) ∣ c.indexForm.d) ∨ ((p : ℤ) ^ 2 ∣ c.indexForm.a ∧ (p : ℤ) ∣ c.indexForm.b) := by
  -- `c 1 * c 1 = p t` with `t ∈ J`
  obtain ⟨t, ht, htJ⟩ := Ideal.mem_span_singleton_mul.1 (hmul (Ideal.mul_mem_mul h1 h1))
  by_cases ht2 : (p : ℤ) ∣ c.repr t 2
  swap
  · exact .inl (dvd_indexForm_of_not_dvd hc hp hJ hmul h1 ht ht2)
  have hq : c 1 * c 2 ∈ J := J.mul_mem_right _ h1
  by_cases hq2 : (p : ℤ) ∣ c.repr (c 1 * c 2) 2
  swap
  · exact .inl (dvd_indexForm_of_not_dvd hc hp hJ hmul h1 hq hq2)
  have e₁ := c.repr_smul' 1 (p : ℤ) t
  have e₂ := c.repr_smul' 2 (p : ℤ) t
  rw [map_natCast, htJ] at e₁ e₂
  obtain ⟨k, hk⟩ := ht2
  obtain ⟨l, hl⟩ := hq2
  rw [c.indexForm_eq_neg_cubicForm hc]
  simp only [dvd_neg, cubicForm_a, cubicForm_b]
  exact .inr ⟨⟨k, by rw [e₂, hk]; ring⟩, ⟨c.repr t 1 - 2 * l, by linear_combination e₁ - 2 * hl⟩⟩

omit hc in
/-- A vector of `ℤ²` that is nonzero modulo `p` is, up to a unit modulo `p`, congruent to the first
row of a matrix in `GL₂(ℤ)`. -/
private theorem exists_dvd_sub (hp : p.Prime) {z₁ z₂ : ℤ} (h : ¬ ((p : ℤ) ∣ z₁ ∧ (p : ℤ) ∣ z₂)) :
    ∃ (g : GL (Fin 2) ℤ) (α : ℤ), (p : ℤ) ∣ α * z₁ - (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 ∧
      (p : ℤ) ∣ α * z₂ - (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
  have hp' := Nat.prime_iff_prime_int.1 hp
  by_cases h₁ : (p : ℤ) ∣ z₁
  · obtain ⟨u, v, huv⟩ := hp'.coprime_iff_not_dvd.2 fun h₂ ↦ h ⟨h₁, h₂⟩
    refine ⟨Matrix.GeneralLinearGroup.mk'' !![0, 1; 1, 0] (by simp [Matrix.det_fin_two]), v, ?_, ?_⟩
    · simpa using h₁.mul_left v
    · simp only [Matrix.GeneralLinearGroup.val_mk'', Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      exact ⟨-u, by linear_combination huv⟩
  · obtain ⟨u, v, huv⟩ := hp'.coprime_iff_not_dvd.2 h₁
    refine ⟨Matrix.GeneralLinearGroup.mk'' !![1, v * z₂; 0, 1] (by simp [Matrix.det_fin_two]), v,
      ?_, ?_⟩
    · simp only [Matrix.GeneralLinearGroup.val_mk'', Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
      exact ⟨-u, by linear_combination huv⟩
    · simp

/-- If `J ⊇ p A` satisfies `J * J ⊆ p J`, an element `u ∈ J` outside `p A` has a coordinate along
`c 1` or `c 2` prime to `p`: otherwise `J` would contain an integer prime to `p`, hence `1`. -/
private theorem not_dvd_and_dvd_of_notMem (hp : p.Prime) (hJ : Ideal.span {(p : A)} ≤ J)
    (hmul : J * J ≤ Ideal.span {(p : A)} * J) {u : A} (huJ : u ∈ J)
    (hu : u ∉ Ideal.span {(p : A)}) : ¬ ((p : ℤ) ∣ c.repr u 1 ∧ (p : ℤ) ∣ c.repr u 2) := by
  rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  have hp' : (p : A) ∈ J := hJ (Ideal.mem_span_singleton_self _)
  have hexp := eq_intCast_add hc u
  rw [hk₁, hk₂] at hexp
  push_cast at hexp
  -- the scalar coordinate `u₀` is prime to `p`
  have h0 : ¬ (p : ℤ) ∣ c.repr u 0 := by
    rintro ⟨k₀, hk₀⟩
    refine hu (Ideal.mem_span_singleton'.2 ⟨k₀ + k₁ * c 1 + k₂ * c 2, ?_⟩)
    rw [hexp, hk₀]
    push_cast
    ring
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 h0
  have h1J : (1 : A) ∈ J := by
    have hab' : (a : A) * p + b * (c.repr u 0 : A) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → A) hab
    have : (1 : A) = a * p + b * u - b * p * (k₁ * c 1 + k₂ * c 2) := by
      linear_combination -hab' - (b : A) * hexp
    rw [this]
    exact J.sub_mem (J.add_mem (J.mul_mem_left _ hp') (J.mul_mem_left _ huJ))
      (J.mul_mem_right _ (J.mul_mem_left _ hp'))
  refine notMem_span_natCast c hp (x := 1) (i := 0)
    (by rw [← hc, repr_self, Finsupp.single_eq_same]) ?_
  simpa using Ideal.mul_le_left (hmul (Ideal.mul_mem_mul h1J h1J))

/-- An ideal `J ⊋ p A` with `J * J ⊆ p J` forces the index form of `c` out of `Uₚ`: a vector of `J`
outside `p A` becomes the second vector of a new basis, to which `dvd_indexForm_or` applies. -/
private theorem indexForm_notMem_davenportHeilbronnSet (hp : p.Prime)
    (hJ : Ideal.span {(p : A)} ≤ J) (hmul : J * J ≤ Ideal.span {(p : A)} * J)
    (hne : J ≠ Ideal.span {(p : A)}) : c.indexForm ∉ davenportHeilbronnSet p := by
  obtain ⟨u, huJ, hu⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hJ (Ne.symm hne))
  have hp' : (p : A) ∈ J := hJ (Ideal.mem_span_singleton_self _)
  have hexp := eq_intCast_add hc u
  have h12 := not_dvd_and_dvd_of_notMem hc hp hJ hmul huJ hu
  -- move `u` to the second vector of a new basis
  obtain ⟨g, α, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := exists_dvd_sub hp h12
  obtain ⟨c', hc'0, hc'1, -, hI⟩ := c.exists_basis_indexForm_eq_smul hc g (α * c.repr u 0) 0
  rw [← smul_mem_davenportHeilbronnSet_iff g, ← hI]
  have h1 : c' 1 ∈ J := by
    have hk₁' : (α : A) * c.repr u 1 - (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = p * k₁ := by
      exact_mod_cast congrArg (Int.cast : ℤ → A) hk₁
    have hk₂' : (α : A) * c.repr u 2 - (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = p * k₂ := by
      exact_mod_cast congrArg (Int.cast : ℤ → A) hk₂
    have : c' 1 = α * u - p * (k₁ * c 1 + k₂ * c 2) := by
      rw [hc'1, eq_intCast, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      linear_combination (-(α : A)) * hexp - c 1 * hk₁' - c 2 * hk₂'
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ huJ) (J.mul_mem_right _ hp')
  intro hmem
  rcases dvd_indexForm_or hc'0 hp hJ hmul h1 with h | h
  · exact (mem_davenportHeilbronnSet_iff.1 hmem).1 h
  · exact (mem_davenportHeilbronnSet_iff.1 hmem).2 1 (by simpa using h)

end Module.Basis

namespace Cubic.CubicAlgebra

variable {p : ℕ}

open Module.Basis in
/-- If `p ^ 2 ∣ a` and `p ∣ b`, the ideal `(p, ω)` of `R(f)` lies strictly above `p R(f)` and has
`J * J ⊆ p J`: the lattice `ℤ + ℤ (ω / p) + ℤ θ` is an overring. -/
private theorem exists_ideal_of_sq_dvd_a (Q : Cubic ℤ) (hp : p.Prime) (ha : (p : ℤ) ^ 2 ∣ Q.a)
    (hb : (p : ℤ) ∣ Q.b) : ∃ J : Ideal Q.CubicAlgebra, Ideal.span {(p : Q.CubicAlgebra)} ≤ J ∧
      J * J ≤ Ideal.span {(p : Q.CubicAlgebra)} * J ∧ J ≠ Ideal.span {(p : Q.CubicAlgebra)} := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  set J := Ideal.span {(p : Q.CubicAlgebra), ω Q}
  have hmem (x y : Q.CubicAlgebra) : x * p + y * ω Q ∈ J := Ideal.mem_span_pair.2 ⟨x, y, rfl⟩
  refine ⟨J, Ideal.span_mono (by simp), ?_, fun h ↦ ?_⟩
  · rw [Ideal.span_mul_span]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    refine Ideal.mem_span_singleton_mul.2 ?_
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> beta_reduce
    · exact ⟨_, by simpa using hmem 1 0, by ring⟩
    · exact ⟨_, by simpa using hmem 0 1, by ring⟩
    · exact ⟨_, by simpa using hmem 0 1, by ring⟩
    · refine ⟨_, hmem (-(a * Q.c : ℤ) - a * θ Q) b, ?_⟩
      rw [omega_mul_omega, ha, hb]
      simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul]
      push_cast
      ring
  · exact notMem_span_natCast (basis Q) hp (x := ω Q) (i := 1) (by simp [basis_repr])
      (h ▸ Ideal.subset_span (by simp))

open Module.Basis in
/-- If `p` divides every coefficient, the ideal `(p, ω, θ)` of `R(f)` lies strictly above `p R(f)`
and has `J * J ⊆ p J`: the lattice `ℤ + ℤ (ω / p) + ℤ (θ / p)` is an overring. -/
private theorem exists_ideal_of_dvd (Q : Cubic ℤ) (hp : p.Prime) (ha : (p : ℤ) ∣ Q.a)
    (hb : (p : ℤ) ∣ Q.b) (hc : (p : ℤ) ∣ Q.c) (hd : (p : ℤ) ∣ Q.d) :
    ∃ J : Ideal Q.CubicAlgebra, Ideal.span {(p : Q.CubicAlgebra)} ≤ J ∧
      J * J ≤ Ideal.span {(p : Q.CubicAlgebra)} * J ∧ J ≠ Ideal.span {(p : Q.CubicAlgebra)} := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d, hd⟩ := hd
  set J := Ideal.span {(p : Q.CubicAlgebra), ω Q, θ Q}
  have hmem (x y z : Q.CubicAlgebra) : x * p + y * ω Q + z * θ Q ∈ J :=
    J.add_mem (J.add_mem (J.mul_mem_left _ (Ideal.subset_span (by simp)))
      (J.mul_mem_left _ (Ideal.subset_span (by simp))))
      (J.mul_mem_left _ (Ideal.subset_span (by simp)))
  refine ⟨J, Ideal.span_mono (by simp), ?_, fun h ↦ ?_⟩
  · rw [Ideal.span_mul_span]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    refine Ideal.mem_span_singleton_mul.2 ?_
    -- each product of two generators is `p` times an element of `J`
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> beta_reduce
    · exact ⟨_, hmem 1 0 0, by ring⟩
    · exact ⟨_, hmem 0 1 0, by ring⟩
    · exact ⟨_, hmem 0 0 1, by ring⟩
    · exact ⟨_, hmem 0 1 0, by ring⟩
    · refine ⟨_, hmem (-(a * c : ℤ)) b (-a), ?_⟩
      rw [omega_mul_omega, ha, hb, hc]
      simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul]
      push_cast
      ring
    · refine ⟨_, hmem (-(a * d : ℤ)) 0 0, ?_⟩
      rw [omega_mul_theta, ha, hd]
      simp only [algebraMap_int_eq, eq_intCast]
      push_cast
      ring
    · exact ⟨_, hmem 0 0 1, by ring⟩
    · refine ⟨_, hmem (-(a * d : ℤ)) 0 0, ?_⟩
      rw [mul_comm (θ Q), omega_mul_theta, ha, hd]
      simp only [algebraMap_int_eq, eq_intCast]
      push_cast
      ring
    · refine ⟨_, hmem (-(b * d : ℤ)) d (-c), ?_⟩
      rw [theta_mul_theta, hb, hc, hd]
      simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul]
      push_cast
      ring
  · exact notMem_span_natCast (basis Q) hp (x := ω Q) (i := 1) (by simp [basis_repr])
      (h ▸ Ideal.subset_span (by simp))

/-- If `p` divides every coefficient of `f`, or `p ^ 2 ∣ a` and `p ∣ b`, then `R(f)` is not maximal
at `p`. -/
private theorem not_isMaximalAt_of_dvd (Q : Cubic ℤ) (hp : p.Prime)
    (h : ((p : ℤ) ∣ Q.a ∧ (p : ℤ) ∣ Q.b ∧ (p : ℤ) ∣ Q.c ∧ (p : ℤ) ∣ Q.d) ∨
      ((p : ℤ) ^ 2 ∣ Q.a ∧ (p : ℤ) ∣ Q.b)) :
    ¬ IsMaximalAt (p : ℤ) Q.CubicAlgebra := by
  obtain ⟨J, hJ, hmul, hne⟩ := h.elim (fun ⟨ha, hb, hc, hd⟩ ↦ exists_ideal_of_dvd Q hp ha hb hc hd)
    fun ⟨ha, hb⟩ ↦ exists_ideal_of_sq_dvd_a Q hp ha hb
  have : HasUniqueDiv Q.CubicAlgebra := Module.isTorsionFree_int_iff_hasUniqueDiv.1 inferInstance
  rw [isMaximalAt_iff_forall_ideal (by simpa using TauCeti.natCast_mem_nonZeroDivisors hp.ne_zero)]
  simp only [map_natCast]
  exact fun h ↦ hne (h J hJ hmul)

end Cubic.CubicAlgebra

namespace Module.Basis

variable {A : Type*} [CommRing A] {c : Basis (Fin 3) ℤ A} (hc : c 0 = 1) {p : ℕ}
include hc

/-- If the index form of a basis with first vector `1` lies outside `davenportHeilbronnSet p`,
then `A` is not maximal at `p`. -/
private theorem not_isMaximalAt_of_indexForm_notMem (hp : p.Prime)
    (h : c.indexForm ∉ davenportHeilbronnSet p) : ¬ IsMaximalAt (p : ℤ) A := by
  -- a basis `c'` with first vector `1` whose index form has `p ∣ f` or `p ^ 2 ∣ a`, `p ∣ b`
  obtain ⟨c', hc'0, hI⟩ : ∃ c' : Basis (Fin 3) ℤ A, c' 0 = 1 ∧
      (((p : ℤ) ∣ c'.indexForm.a ∧ (p : ℤ) ∣ c'.indexForm.b ∧ (p : ℤ) ∣ c'.indexForm.c ∧
        (p : ℤ) ∣ c'.indexForm.d) ∨
        ((p : ℤ) ^ 2 ∣ c'.indexForm.a ∧ (p : ℤ) ∣ c'.indexForm.b)) := by
    by_cases hall : (p : ℤ) ∣ c.indexForm.a ∧ (p : ℤ) ∣ c.indexForm.b ∧
        (p : ℤ) ∣ c.indexForm.c ∧ (p : ℤ) ∣ c.indexForm.d
    · exact ⟨c, hc, .inl hall⟩
    have hg : ¬ ∀ g : GL (Fin 2) ℤ, ¬ ((p : ℤ) ^ 2 ∣ (g • c.indexForm).a ∧
        (p : ℤ) ∣ (g • c.indexForm).b) :=
      fun hg ↦ h (mem_davenportHeilbronnSet_iff.2 ⟨hall, hg⟩)
    push Not at hg
    obtain ⟨g, hg⟩ := hg
    obtain ⟨c', hc'0, -, -, hI⟩ := c.exists_basis_indexForm_eq_smul hc g 0 0
    exact ⟨c', hc'0, .inr (hI ▸ hg)⟩
  -- `A` is the cubic algebra of the form read off the normalization of `c'`
  have e := (c'.cubicNormalize hc'0).cubicAlgEquiv (c'.cubicNormalize_zero hc'0)
    (c'.cubicNormalize_one_mul_cubicNormalize_two hc'0)
  rw [← isMaximalAt_congr e]
  refine Cubic.CubicAlgebra.not_isMaximalAt_of_dvd _ hp ?_
  rw [cubicForm_cubicNormalize]
  rw [c'.indexForm_eq_neg_cubicForm hc'0] at hI
  simpa only [dvd_neg] using hI

/-- **The Davenport–Heilbronn criterion.** Let `A` be a commutative ring with a `ℤ`-basis `c`
whose first vector is `1`, and `p` a prime. Then `A` is maximal at `p` exactly when the index
form of `c` lies in the Davenport–Heilbronn set `Uₚ`: it is nonzero modulo `p`, and no
`GL₂(ℤ)`-translate has `p ^ 2 ∣ a` and `p ∣ b`. -/
theorem isMaximalAt_iff_indexForm_mem_davenportHeilbronnSet (hp : p.Prime) :
    IsMaximalAt (p : ℤ) A ↔ c.indexForm ∈ davenportHeilbronnSet p := by
  refine ⟨fun h ↦ by_contra fun h' ↦ not_isMaximalAt_of_indexForm_notMem hc hp h' h,
    fun h ↦ ?_⟩
  have := Module.Free.of_basis c
  have := Module.Finite.of_basis c
  have : HasUniqueDiv A := Module.isTorsionFree_int_iff_hasUniqueDiv.1 inferInstance
  rw [isMaximalAt_iff_forall_ideal (by simpa using TauCeti.natCast_mem_nonZeroDivisors hp.ne_zero)]
  simp only [map_natCast]
  exact fun J hJ hmul ↦ by_contra fun hne ↦
    indexForm_notMem_davenportHeilbronnSet hc hp hJ hmul hne h

end Module.Basis

namespace Cubic.CubicAlgebra

/-- **The Davenport–Heilbronn criterion for `R(f)`.** For an integral binary cubic form `f` and a
prime `p`, the cubic ring `R(f)` is maximal at `p` exactly when `f` lies in `Uₚ`. -/
theorem isMaximalAt_iff_mem_davenportHeilbronnSet {p : ℕ} (P : Cubic ℤ) (hp : p.Prime) :
    IsMaximalAt (p : ℤ) P.CubicAlgebra ↔ P ∈ davenportHeilbronnSet p := by
  rw [(negBasis P).isMaximalAt_iff_indexForm_mem_davenportHeilbronnSet negBasis_zero hp,
    indexForm_negBasis]

/-- `x³ + 2y³` has discriminant `-108`, not divisible by `25`, so `ℤ[∛2]` is maximal at `5`. -/
example : IsMaximalAt ((5 : ℕ) : ℤ) (⟨1, 0, 0, 2⟩ : Cubic ℤ).CubicAlgebra := by
  rw [isMaximalAt_iff_mem_davenportHeilbronnSet _ (by decide)]
  exact mem_davenportHeilbronnSet_of_not_sq_dvd_discr (by simp [Cubic.discr])

/-- `x³ + y³` fails the test at `3`: after `y ↦ y - x` it becomes `3x²y - 3xy² + y³`. So
`ℤ[x]/(x³ + 1)` is not maximal at `3`. -/
example : ¬ IsMaximalAt ((3 : ℕ) : ℤ) (⟨1, 0, 0, 1⟩ : Cubic ℤ).CubicAlgebra := by
  rw [isMaximalAt_iff_mem_davenportHeilbronnSet _ Nat.prime_three]
  intro h
  refine (mem_davenportHeilbronnSet_iff.1 h).2
    (Matrix.GeneralLinearGroup.mk'' !![1, -1; 0, 1] (by simp [Matrix.det_fin_two])) ?_
  simp [Cubic.smul_a, Cubic.smul_b]

end Cubic.CubicAlgebra
