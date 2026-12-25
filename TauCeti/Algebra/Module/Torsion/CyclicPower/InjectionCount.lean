/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.FunLike.Fintype
import TauCeti.Algebra.BigOperators.Fin.Antitone
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.CyclicPower.Card
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.Data.Fintype.Sort
import TauCeti.GroupTheory.Index.Comap
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Counting injective linear maps out of a finite sum of cyclic modules `R ⧸ (f ^ e)`

Let `f` be a nonzerodivisor of a commutative ring `R` generating a maximal ideal, for instance an
irreducible element of a principal ideal domain (`PrincipalIdealRing.isMaximal_of_irreducible`),
and let `Q` be the cardinality of the field `R ⧸ (f)`. For a finite `R`-module `X` this file counts
the injective linear maps `∏ i, R ⧸ (f ^ e i) → X`. The count depends only on `Q`, on the exponents
and on the numbers `T k` of elements of `X` killed by `f ^ k`. The case where `X` is the source
itself is the automorphism count of the module, in
`TauCeti.Algebra.Module.Torsion.CyclicPower.AutCount`; for `R = ℤ` it is the automorphism count of a
finite abelian `p`-group, in `TauCeti.GroupTheory.FiniteAbelian.AutCount`.

## Main results

* `LinearEquiv.natCard_injective_congr`: the number of injective linear maps out of a module is
  invariant under linear equivalences.
* `TauCeti.injective_iff_of_prod_quotient_span_singleton_pow`: a linear map out of
  `B × R ⧸ (f ^ (m + 1))` is injective exactly when its restriction `g` to `B` is, and the image of
  `(0, f ^ m)` avoids the image under `g` of the elements of `B` killed by `f`.
* `TauCeti.natCard_injective_prod_quotient_span_singleton_pow`: if every element of `B` killed by
  `f` is a multiple of `f ^ m`, there are `|B[f]| * T m` fewer than `T (m + 1)` ways to extend an
  injective linear map from `B` to `B × R ⧸ (f ^ (m + 1))`.
* `TauCeti.natCard_injective_pi_quotient_span_singleton_pow_of_antitone`: the count for exponents
  `e₀ ≥ e₁ ≥ ⋯`, as a product over the positions.
* `TauCeti.natCard_injective_pi_quotient_span_singleton_pow`: the count for any finite family of
  exponents, as a product over the values of the exponents.

## Proof

The summands are placed in order of decreasing exponent. A linear map is injective exactly when no
nonzero element killed by `f` lies in its kernel. Let `g` be the restriction to the earlier summands
`B`. The next generator, of exponent `m + 1`, goes to an element `x` killed by `f ^ (m + 1)` for
which `f ^ m • x` avoids the subspace `S = g(B[f])`. As the earlier exponents are at least `m + 1`,
the subspace `S` consists of such multiples `f ^ m • x`, so its preimage has `|S| * T m` elements,
and the number of choices of `x` does not depend on `g`. In the opposite order it would.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Theorem 1.10.7 and its proof.
* C. J. Hillar, D. L. Rhea, *Automorphisms of finite abelian groups*, Amer. Math. Monthly 114
  (2007), Theorem 4.1, for the case `R = ℤ`.
-/

public section

open Finset Function Submodule

/-- The number of injective linear maps out of a module is invariant under linear equivalences. -/
theorem LinearEquiv.natCard_injective_congr {R M N X : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid X] [Module R M] [Module R N] [Module R X] (e : M ≃ₗ[R] N) :
    Nat.card {φ : M →ₗ[R] X // Injective φ} = Nat.card {φ : N →ₗ[R] X // Injective φ} :=
  Nat.card_congr ((e.arrowCongrAddEquiv (.refl R X)).toEquiv.subtypeEquiv fun φ ↦
    (EquivLike.injective_comp e.symm φ).symm)

namespace TauCeti

variable {R B X : Type*} [CommRing R] [AddCommGroup B] [Module R B] [AddCommGroup X] [Module R X]
  {f : R}

/-- Under the hypotheses of the injectivity criterion below, a kernel element `y` killed by `f`
vanishes. Such an element is `(b, f ^ m • t)` with `t : R`; if `f ∣ t` it is `(b, 0)`, and otherwise
`t` is invertible modulo `f`, so that `f ^ m • φ (0, 1)` is a multiple of `φ (b, 0)`. -/
private theorem eq_zero_of_smul_eq_zero (hf : f ∈ nonZeroDivisors R)
    [hmax : (Ideal.span {f}).IsMaximal] {m : ℕ}
    {φ : B × (R ⧸ Ideal.span {f ^ (m + 1)}) →ₗ[R] X} (hg : ∀ b, φ (b, 0) = 0 → b = 0)
    (hw : f ^ m • φ (0, 1) ∉ (torsionBy R B f).map (φ ∘ₗ LinearMap.inl R B _))
    {y : B × (R ⧸ Ideal.span {f ^ (m + 1)})} (hy : φ y = 0) (hfy : f • y = 0) : y = 0 := by
  obtain ⟨b, c⟩ := y
  obtain ⟨hb, hc⟩ := Prod.mk_eq_zero.1 hfy
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.mk_mul_eq_zero_iff_dvd (b := f ^ m) (by rw [pow_succ']) hf] at hc
  obtain ⟨t, rfl⟩ := hc
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  by_cases ht : t ∈ Ideal.span {f}
  · have hc : Ideal.Quotient.mk (Ideal.span {f ^ (m + 1)}) (f ^ m) * Ideal.Quotient.mk _ t = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_dvd, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 ht)
    rw [hc] at hy ⊢
    rw [hg b hy, Prod.mk_zero_zero]
  · obtain ⟨s, u, hu, hsu⟩ := hmax.exists_inv ht
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.1 hu
    have hsplit : ((b, Ideal.Quotient.mk _ (f ^ m) * Ideal.Quotient.mk _ t) :
        B × (R ⧸ Ideal.span {f ^ (m + 1)})) = (b, 0) + t • f ^ m • (0, 1) := by
      ext <;> simp [Algebra.smul_def, mul_comm]
    rw [hsplit, map_add, map_smul, map_smul] at hy
    have hw0 : (f * u) • f ^ m • φ (0, 1) = 0 := by
      have h : (f * u * f ^ m) • ((0, 1) : B × (R ⧸ Ideal.span {f ^ (m + 1)})) = 0 := by
        rw [Prod.smul_mk, smul_zero, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
          (Ideal.Quotient.eq_zero_iff_dvd _ _).2 ⟨u, by ring⟩, Prod.mk_zero_zero]
      rw [smul_smul, ← map_smul, h, map_zero]
    refine (hw ⟨-s • b, (torsionBy R B f).smul_mem _ hb, ?_⟩).elim
    rw [map_smul, LinearMap.comp_apply, LinearMap.inl_apply, eq_neg_of_add_eq_zero_left hy,
      neg_smul_neg, smul_smul]
    simpa [add_smul, hw0] using congrArg (· • f ^ m • φ (0, 1)) hsu

/-- **Injectivity criterion for one more cyclic summand.** Let `f` be a nonzerodivisor generating a
maximal ideal of `R`. A linear map `φ` out of `B × R ⧸ (f ^ (m + 1))` is injective exactly when its
restriction `g` to `B` is injective and `f ^ m • φ (0, 1)`, which generates the image of the
elements of the new summand killed by `f`, does not lie in the image under `g` of the elements of
`B` killed by `f`. -/
theorem injective_iff_of_prod_quotient_span_singleton_pow (hf : f ∈ nonZeroDivisors R)
    [hmax : (Ideal.span {f}).IsMaximal] (m : ℕ)
    (φ : B × (R ⧸ Ideal.span {f ^ (m + 1)}) →ₗ[R] X) :
    Injective φ ↔ Injective (φ ∘ₗ LinearMap.inl R B _) ∧
      f ^ m • φ (0, 1) ∉ (torsionBy R B f).map (φ ∘ₗ LinearMap.inl R B _) := by
  refine ⟨fun h ↦ ⟨h.comp LinearMap.inl_injective, ?_⟩, fun ⟨hg, hw⟩ ↦ ?_⟩
  · -- Otherwise `(b, -f ^ m)` would be a nonzero element of the kernel.
    rintro ⟨b, -, hb⟩
    have h0 : (b, 0) = f ^ m • ((0, 1) : B × (R ⧸ Ideal.span {f ^ (m + 1)})) :=
      h (hb.trans (map_smul φ _ _).symm)
    have h1 := congrArg Prod.snd h0
    simp only [Prod.smul_snd, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq] at h1
    rw [eq_comm, Ideal.Quotient.eq_zero_iff_dvd] at h1
    have h2 : f ^ m * f ∣ f ^ m * 1 := by rwa [← pow_succ, mul_one]
    rw [dvd_cancel_left_mem_nonZeroDivisors (pow_mem hf m), ← isUnit_iff_dvd_one,
      ← Ideal.span_singleton_eq_top] at h2
    exact hmax.ne_top h2
  · have hg0 (b : B) (hb : φ (b, 0) = 0) : b = 0 := (map_eq_zero_iff _ hg).1 hb
    -- Every kernel element is killed by `f ^ (m + 1)`; descend along the powers of `f`.
    refine (injective_iff_map_eq_zero φ).2 fun y hy ↦ ?_
    have hpow : f ^ (m + 1) • y = 0 := by
      obtain ⟨b, c⟩ := y
      have hc : f ^ (m + 1) • c = 0 := by simp [Algebra.smul_def, -map_pow]
      have h0 : φ (f ^ (m + 1) • (b, c)) = 0 := by rw [map_smul, hy, smul_zero]
      rw [Prod.smul_mk, hc] at h0
      rw [Prod.smul_mk, hc, hg0 _ h0, Prod.mk_zero_zero]
    suffices ∀ k (y : B × (R ⧸ Ideal.span {f ^ (m + 1)})), φ y = 0 → f ^ k • y = 0 → y = 0 from
      this _ y hy hpow
    intro k
    induction k with
    | zero => exact fun y _ hy ↦ by simpa using hy
    | succ k ih =>
      refine fun y hy hk ↦ eq_zero_of_smul_eq_zero hf hg0 hw hy
        (ih _ (by rw [map_smul, hy, smul_zero]) ?_)
      rwa [smul_smul, ← pow_succ]

/-- An injective linear map `g : B → X` extends to an injective linear map out of
`B × R ⧸ (f ^ (m + 1))` in `|X[f ^ (m + 1)]| - |B[f]| * |X[f ^ m]|` ways, provided every element of
`B` killed by `f` is a multiple of `f ^ m`: this is the number of possible images of `(0, 1)`. -/
private theorem natCard_fiber_eq [Finite X] (m : ℕ)
    (hB : ∀ b ∈ torsionBy R B f, ∃ c : B, f ^ m • c = b) {g : B →ₗ[R] X} (hg : Injective g) :
    Nat.card {x : torsionBy R X (f ^ (m + 1)) // f ^ m • (x : X) ∉ (torsionBy R B f).map g} =
      Nat.card (torsionBy R X (f ^ (m + 1))) -
        Nat.card (torsionBy R B f) * Nat.card (torsionBy R X (f ^ m)) := by
  classical
  let ψ : torsionBy R X (f ^ (m + 1)) →ₗ[R] X :=
    LinearMap.lsmul R X (f ^ m) ∘ₗ (torsionBy R X (f ^ (m + 1))).subtype
  set S := (torsionBy R B f).map g
  have hS : S ≤ LinearMap.range ψ := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨c, rfl⟩ := hB b hb
    refine ⟨⟨g c, ?_⟩, by simp [ψ]⟩
    rw [mem_torsionBy_iff, ← map_smul, pow_succ', mul_smul, (mem_torsionBy_iff _ _).1 hb, map_zero]
  have hker : Nat.card (LinearMap.ker ψ) = Nat.card (torsionBy R X (f ^ m)) := by
    rw [LinearMap.ker_comp, ← torsionBy_eq_ker_lsmul]
    exact Nat.card_congr (comapSubtypeEquivOfLe
      (torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow f m.le_succ))).toEquiv
  have hcompl := (Nat.card_sum (α := S.comap ψ) (β := {x // ψ x ∉ S})).symm.trans
    (Nat.card_congr (Equiv.sumCompl fun x ↦ ψ x ∈ S))
  have hcomap : Nat.card (S.comap ψ) = Nat.card (LinearMap.ker ψ) * Nat.card S :=
    AddSubgroup.natCard_comap_of_le_range S.toAddSubgroup ψ.toAddMonoidHom hS
  have hmap : Nat.card S = Nat.card (torsionBy R B f) :=
    (Nat.card_congr (equivMapOfInjective g hg _).toEquiv).symm
  rw [hcomap, hker, hmap, mul_comm] at hcompl
  exact Nat.eq_sub_of_add_eq' hcompl

/-- **Counting injective linear maps out of `B × R ⧸ (f ^ (m + 1))`.** Let `f` be a nonzerodivisor
generating a maximal ideal of `R`, and suppose every element of `B` killed by `f` is a multiple of
`f ^ m` (for instance `B` is a finite sum of modules `R ⧸ (f ^ eᵢ)` with `eᵢ > m`). Then the
injective linear maps from `B × R ⧸ (f ^ (m + 1))` to a finite module `X` number
`|Inj(B, X)| * (|X[f ^ (m + 1)]| - |B[f]| * |X[f ^ m]|)`. -/
theorem natCard_injective_prod_quotient_span_singleton_pow [Finite X]
    (hf : f ∈ nonZeroDivisors R) [(Ideal.span {f}).IsMaximal] (m : ℕ)
    (hB : ∀ b ∈ torsionBy R B f, ∃ c : B, f ^ m • c = b) :
    Nat.card {φ : B × (R ⧸ Ideal.span {f ^ (m + 1)}) →ₗ[R] X // Injective φ} =
      Nat.card {g : B →ₗ[R] X // Injective g} *
        (Nat.card (torsionBy R X (f ^ (m + 1))) -
          Nat.card (torsionBy R B f) * Nat.card (torsionBy R X (f ^ m))) := by
  -- A linear map out of the product is a map `g` on `B` and the image `x` of `(0, 1)`.
  let ev : ((R ⧸ Ideal.span {f ^ (m + 1)}) →ₗ[R] X) ≃ₗ[R] torsionBy R X (f ^ (m + 1)) :=
    (Ideal.quotientLinearMapEquivTorsionBySet _ X).trans
      (LinearEquiv.ofEq _ _ (torsionBySet_ideal_span_singleton_eq _))
  have hev (h) : (ev h : X) = h 1 := by simp [ev]
  let E : {φ : B × (R ⧸ Ideal.span {f ^ (m + 1)}) →ₗ[R] X // Injective φ} ≃
      Σ g : {g : B →ₗ[R] X // Injective g}, {x : torsionBy R X (f ^ (m + 1)) //
        f ^ m • (x : X) ∉ (torsionBy R B f).map g.val} :=
    (((LinearMap.coprodEquiv R).symm.trans
      (LinearEquiv.prodCongr (LinearEquiv.refl R _) ev)).toEquiv.subtypeEquiv
        (q := fun y ↦ Injective y.1 ∧ f ^ m • (y.2 : X) ∉ (torsionBy R B f).map y.1) fun φ ↦ by
          rw [injective_iff_of_prod_quotient_span_singleton_pow hf]
          simp [hev]).trans
      { toFun := fun y ↦ ⟨⟨y.val.1, y.property.1⟩, ⟨y.val.2, y.property.2⟩⟩
        invFun := fun y ↦ ⟨(y.1.val, y.2.val), y.1.property, y.2.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rcases isEmpty_or_nonempty {g : B →ₗ[R] X // Injective g} with hB0 | ⟨⟨g₀, hg₀⟩⟩
  · have := E.isEmpty
    simp
  have : Finite B := Finite.of_injective g₀ hg₀
  have : Finite (B →ₗ[R] X) := FunLike.finite _
  have : Fintype {g : B →ₗ[R] X // Injective g} := Fintype.ofFinite _
  rw [Nat.card_congr E, Nat.card_sigma,
    Finset.sum_congr rfl fun g _ ↦ natCard_fiber_eq m hB g.property,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

/-- If all the exponents `e i` are larger than `m`, then every element of `∏ i, R ⧸ (f ^ e i)`
killed by the nonzerodivisor `f` is a multiple of `f ^ m`. -/
private theorem exists_pow_smul_eq_of_mem_torsionBy_pi {ι : Type*} (hf : f ∈ nonZeroDivisors R)
    {m : ℕ} {e : ι → ℕ} (he : ∀ i, m + 1 ≤ e i) {b : ∀ i, R ⧸ Ideal.span {f ^ e i}}
    (hb : b ∈ torsionBy R (∀ i, R ⧸ Ideal.span {f ^ e i}) f) :
    ∃ c : ∀ i, R ⧸ Ideal.span {f ^ e i}, f ^ m • c = b := by
  have h (i : ι) : ∃ c, f ^ m • c = b i := by
    have hbi : f • b i = 0 := congrFun ((mem_torsionBy_iff _ _).1 hb) i
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (he i)
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.mk_mul_eq_zero_iff_dvd (b := f ^ m * f ^ k)
        (by rw [hk, add_right_comm, pow_succ', pow_add]) hf] at hbi
    obtain ⟨c, hc⟩ := hbi
    exact ⟨Ideal.Quotient.mk _ (f ^ k) * c, by
      rw [hc, map_mul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_assoc]⟩
  choose c hc using h
  exact ⟨c, funext hc⟩

/-- **Counting injective linear maps out of a sum of cyclic modules, position by position.** Let
`f` be a nonzerodivisor generating a maximal ideal of `R`, and let `Q` be the cardinality of
`R ⧸ (f)`. For a finite module `X` and exponents `e₀ ≥ e₁ ≥ ⋯`, the injective linear maps
`∏ i, R ⧸ (f ^ e i) → X` number `∏ₖ (|X[f ^ eₖ]| - Q ^ k * |X[f ^ (eₖ - 1)]|)`, the product running
over the positions `k` with `eₖ ≠ 0`. -/
theorem natCard_injective_pi_quotient_span_singleton_pow_of_antitone [Finite X]
    (hf : f ∈ nonZeroDivisors R) [(Ideal.span {f}).IsMaximal] {r : ℕ} (e : Fin r → ℕ)
    (he : Antitone e) :
    Nat.card {φ : (∀ i, R ⧸ Ideal.span {f ^ e i}) →ₗ[R] X // Injective φ} =
      ∏ k with e k ≠ 0, (Nat.card (torsionBy R X (f ^ e k)) -
        Nat.card (R ⧸ Ideal.span {f}) ^ (k : ℕ) * Nat.card (torsionBy R X (f ^ (e k - 1)))) := by
  induction r with
  | zero =>
    rw [Finset.prod_of_isEmpty, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun φ ψ ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩, ⟨⟨0, injective_of_subsingleton _⟩⟩⟩
  | succ r ih =>
    -- Split off the last cyclic summand, the one of least exponent.
    let E : (∀ i, R ⧸ Ideal.span {f ^ e i}) ≃ₗ[R]
        (∀ i : Fin r, R ⧸ Ideal.span {f ^ e i.castSucc}) × (R ⧸ Ideal.span {f ^ e (Fin.last r)}) :=
      { ((Fin.snocEquiv fun i ↦ R ⧸ Ideal.span {f ^ e i}).symm.trans (Equiv.prodComm _ _)) with
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have ih := ih (fun i ↦ e i.castSucc) fun i j hij ↦ he (Fin.castSucc_le_castSucc_iff.2 hij)
    rw [E.natCard_injective_congr, Finset.prod_filter, Fin.prod_univ_castSucc]
    rw [Finset.prod_filter] at ih
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    have hlast (i : Fin r) : e (Fin.last r) ≤ e i.castSucc := he (Fin.le_last _)
    clear ih he E
    generalize e (Fin.last r) = n at hlast ⊢
    cases n with
    | zero =>
      have : Subsingleton (R ⧸ Ideal.span {f ^ 0}) := by
        rw [pow_zero, Ideal.span_singleton_one]
        exact Ideal.Quotient.subsingleton_iff.2 rfl
      have := Unique.mk' (R ⧸ Ideal.span {f ^ 0})
      rw [LinearEquiv.prodUnique.natCard_injective_congr]
      simp
    | succ m =>
      have hcard : Nat.card (torsionBy R (∀ i : Fin r, R ⧸ Ideal.span {f ^ e i.castSucc}) f) =
          Nat.card (R ⧸ Ideal.span {f}) ^ r := by
        have h :=
          natCard_torsionBy_pi_quotient_span_singleton_pow hf (fun i : Fin r ↦ e i.castSucc) 1
        have h1 (i : Fin r) : min 1 (e i.castSucc) = 1 := by have := hlast i; omega
        simpa [h1] using h
      rw [natCard_injective_prod_quotient_span_singleton_pow hf, hcard]
      · simp
      · exact fun b ↦ exists_pow_smul_eq_of_mem_torsionBy_pi hf hlast

/-- **Counting injective linear maps out of a finite sum of cyclic modules.** Let `f` be a
nonzerodivisor generating a maximal ideal of `R`, let `Q` be the cardinality of `R ⧸ (f)`, let `X`
be a finite module and write `T k` for the number of elements of `X` killed by `f ^ k`. For a finite
family of exponents `e i ≤ N`, the injective linear maps `∏ i, R ⧸ (f ^ e i) → X` number
`∏_{k = 1}^N ∏_{j < mₖ} (T k - Q ^ (#{i | k < e i} + j) * T (k - 1))`, where `mₖ` is the number of
exponents equal to `k`. The exponents equal to `0` do not contribute. -/
theorem natCard_injective_pi_quotient_span_singleton_pow [Finite X] (hf : f ∈ nonZeroDivisors R)
    [(Ideal.span {f}).IsMaximal] {ι : Type*} [Fintype ι] (e : ι → ℕ) {N : ℕ}
    (hN : ∀ i, e i ≤ N) :
    Nat.card {φ : (∀ i, R ⧸ Ideal.span {f ^ e i}) →ₗ[R] X // Injective φ} =
      ∏ k ∈ range N, ∏ j ∈ range #{i | e i = k + 1},
        (Nat.card (torsionBy R X (f ^ (k + 1))) -
          Nat.card (R ⧸ Ideal.span {f}) ^ (#{i | k + 1 < e i} + j) *
            Nat.card (torsionBy R X (f ^ k))) := by
  -- List the exponents in decreasing order, and regroup the positions by the exponents.
  obtain ⟨σ, hσ⟩ := Fintype.exists_equiv_fin_antitone_comp_symm e
  have hcard (p : ℕ → Prop) [DecidablePred p] : #{i | p (e (σ.symm i))} = #{i | p (e i)} := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivOfSubtype (p := fun i ↦ p (e i)) σ.symm)
  let E : (∀ i, R ⧸ Ideal.span {f ^ e i}) ≃ₗ[R] ∀ i, R ⧸ Ideal.span {f ^ (e ∘ σ.symm) i} :=
    .piCongrLeft' R (fun i ↦ R ⧸ Ideal.span {f ^ e i}) σ
  rw [E.natCard_injective_congr,
    natCard_injective_pi_quotient_span_singleton_pow_of_antitone hf _ hσ, prod_filter]
  have h := hσ.prod_univ_eq_prod_image fun a k ↦ if a ≠ 0 then
    Nat.card (torsionBy R X (f ^ a)) -
      Nat.card (R ⧸ Ideal.span {f}) ^ k * Nat.card (torsionBy R X (f ^ (a - 1))) else 1
  have heq (a : ℕ) : #{i | e (σ.symm i) = a} = #{i | e i = a} := hcard (· = a)
  have hlt (a : ℕ) : #{i | a < e (σ.symm i)} = #{i | a < e i} := hcard (a < ·)
  simp only [comp_apply, heq, hlt] at h ⊢
  rw [h, prod_subset (s₂ := range (N + 1)), prod_range_succ']
  · simp
  · intro a ha
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    exact mem_range_succ_iff.2 (hN _)
  · intro a _ ha
    have : #{i | e i = a} = 0 := card_eq_zero.2 <| filter_eq_empty_iff.2 fun i _ hi ↦
      ha (mem_image.2 ⟨σ i, mem_univ _, by simpa using hi⟩)
    rw [this, range_zero, prod_empty]

end TauCeti
