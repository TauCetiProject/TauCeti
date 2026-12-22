/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module
import TauCeti.RingTheory.Ideal.Operations

/-!
# The cyclotomic completion of a polynomial module: checks

The completion of the zero module is zero, and so is every completion without positive orders.

The completion of the module `ℤ[q]` at the single order `1` is not discrete, as every neighborhood
`f ℤ[q]^{1}` of zero contains the nonzero vector `f`. The geometric series `∑ (q - 1) ^ n` of
vectors converges in it, as all but finitely many of its terms vanish modulo each index.

Over `ℤ`, for the module `ℤ` and the single order `1`, the cyclotomic index consists of the powers
of `Φ₁ = q - 1`, so the completion `ℤ[q]^{1}` is the limit of the quotients of `ℤ[q]` by the powers
of `q - 1`. The polynomial map sends a vector of `ℤ[q]` into it:

* the vector `q - 1` projects to zero modulo `q - 1`, so it is `q - 1` times an element of the
  completion, but it is not `(q - 1) ^ 2` times one, as its projection modulo `(q - 1) ^ 2` is
  nonzero;
* the projection modulo `(q - 1) ^ 2` retains the constant vector `7`, the degree-one vector `3q`
  and the affine vector `1 - q`.

For the module `ℤ` itself, the scalar-module comparison identifies the completion of `ℤ[q]` with the
ring completion. It sends the constant vector `r`, the degree-one vector `q` and the degree-two
vector `q²` to the images of the polynomials `C r`, `q` and `q²`, and `1` back to the constant
vector `1`. It works coordinatewise: a vector whose projection modulo `f` is the class of the
constant vector `1` goes to an element with residue `1` modulo `f`, and the projection modulo `f`
of the inverse comparison of an element depends only on its residue modulo `f`.

In every completion of `ℤ[q]`, multiplication by `2` in the completed ring sends the constant vector
`3` to `6`, the degree-one vector `-2q` to `-4q` and the degree-two vector `5q²` to `10q²`.

The induced maps and order restriction preserve polynomial vectors and compose correctly:

* the map induced by the inclusion `ℤ → ℚ` sends the integral vector `-3q` to the rational vector
  `-3q`, and mapping along multiplication by `2` and then by `3` is mapping along multiplication by
  `6`;
* restriction from the orders `{1, 2}` to `{1}` retains the constant vector `7`, the degree-one
  vector `-3q` and the degree-two vector `5q²`, and it sends `q + 1` times the constant vector `7`
  to `q + 1` times the constant vector `7`, as it is semilinear over the restriction of the
  completed rings;
* restricting from `{1, 2, 3}` to `{1, 2}` and then to `{1}` is restricting to `{1}` directly, and
  restriction from `{1, 2}` to `{1}` after the map induced by `ℤ → ℚ` sends the integral constant
  vector `7` to the rational constant vector `7`.
-/

open Polynomial PolynomialModule TauCeti PolyFamilyLimitModule

/-- The completion of the zero module is zero. -/
example (R : Type*) [CommRing R] (S : Set ℕ) : Subsingleton (CycloCompletionModule R S PUnit) :=
  inferInstance

/-- With no orders, the completion is zero. -/
example (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    Subsingleton (CycloCompletionModule R ∅ M) :=
  inferInstance

/-- With the order `0` alone, which contributes no cyclotomic factor, the completion is zero. -/
example (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    Subsingleton (CycloCompletionModule R {0} M) :=
  inferInstance

/-- The geometric series `∑ (q - 1) ^ n` of vectors converges in `ℤ[q]^{1}`: every index `f`
divides `(q - 1) ^ n` for large `n`, so all but finitely many terms vanish modulo `f`. -/
example : Summable fun n : ℕ ↦ (X - 1 : ℤ[X]) ^ n •
    (PolyFamilyLimitModule.of _ _ (single ℤ 0 1) : CycloCompletionModule ℤ {1} ℤ) := by
  refine summable_iff_forall_eventually_proj_eq_zero.2 fun f ↦ ?_
  rw [Nat.cofinite_eq_atTop]
  obtain ⟨N, hN⟩ := exists_dvd_cycloChain f.property
  have hc : cycloChain ℤ {1} N ∣ (X - 1 : ℤ[X]) ^ N := by
    classical
    rw [cycloChain_def, ← cyclotomic_one, ← Finset.prod_singleton (fun m ↦ cyclotomic m ℤ ^ N) 1]
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun m hm ↦
      Finset.mem_singleton.2 (Finset.mem_filter.1 hm).2
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  obtain ⟨h, hh⟩ := (hN.trans hc).trans (pow_dvd_pow _ hn)
  exact (CycloCompletionModule.proj_eq_zero_iff f _).2 ⟨h • _, by rw [hh, mul_smul]⟩

/-- The topology of `ℤ[q]^{1}` is not discrete: each basic neighborhood `f ℤ[q]^{1}` of zero
contains the vector `f`, which is not zero, since `f (q - 1)` does not divide it. -/
example : ¬DiscreteTopology (CycloCompletionModule ℤ {1} ℤ) := by
  intro _
  obtain ⟨f, -, hf⟩ := CycloCompletionModule.hasBasis_nhds_zero_span_smul_top.mem_iff.1
    ((isOpen_discrete ({0} : Set (CycloCompletionModule ℤ {1} ℤ))).mem_nhds rfl)
  have hfX : (f : ℤ[X]) * cyclotomic 1 ℤ ∈ cycloIndex ℤ {1} :=
    mul_mem f.property (cyclotomic_mem_cycloIndex (Set.mem_singleton 1))
  have h0 : proj ⟨_, hfX⟩ ((f : ℤ[X]) •
      (PolyFamilyLimitModule.of _ _ (single ℤ 0 1) : CycloCompletionModule ℤ {1} ℤ)) = 0 := by
    rw [Set.mem_singleton_iff.1 (hf (Submodule.smul_mem_smul
      (Ideal.mem_span_singleton_self _) Submodule.mem_top)), map_zero]
  rw [_root_.map_smul, proj_of, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_span_singleton_smul_top_iff] at h0
  obtain ⟨y, hy⟩ := h0
  have hy' := congrArg equivPolynomialSelf hy
  rw [_root_.map_smul, _root_.map_smul, mul_smul, smul_eq_mul, smul_eq_mul] at hy'
  have hunit : IsUnit (cyclotomic 1 ℤ) := IsUnit.of_mul_eq_one (equivPolynomialSelf y) <|
    mul_left_cancel₀ (monic_of_mem_cycloIndex f.property).ne_zero <| by simpa using hy'
  exact not_isUnit_X_sub_C (1 : ℤ) (by simpa using hunit)

/-- The vector `q - 1` projects to zero modulo `q - 1`, so it is `q - 1` times an element of the
completion. -/
example : ∃ y : CycloCompletionModule ℤ {1} ℤ,
    (X - 1 : ℤ[X]) • y = PolyFamilyLimitModule.of _ _ (single ℤ 1 1 - single ℤ 0 1) := by
  have h : (X - 1 : ℤ[X]) ∈ cycloIndex ℤ {1} := by
    simpa using cyclotomic_mem_cycloIndex (R := ℤ) (Set.mem_singleton 1)
  refine (CycloCompletionModule.proj_eq_zero_iff ⟨_, h⟩ _).1 ?_
  rw [proj_of, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton_smul_top_iff]
  exact ⟨single ℤ 0 1, equivPolynomialSelf.injective <| by simp [monomial_one_one_eq_X]⟩

/-- The vector `q - 1` is not `(q - 1) ^ 2` times an element of the completion: its projection
modulo `(q - 1) ^ 2` does not vanish, as the derivative of `q - 1` at `q = 1` does not. -/
example : ¬∃ y : CycloCompletionModule ℤ {1} ℤ,
    ((X - 1) ^ 2 : ℤ[X]) • y = PolyFamilyLimitModule.of _ _ (single ℤ 1 1 - single ℤ 0 1) := by
  have h : ((X - 1) ^ 2 : ℤ[X]) ∈ cycloIndex ℤ {1} := by
    simpa using cyclotomic_pow_mem_cycloIndex (R := ℤ) (Set.mem_singleton 1) 2
  rw [← CycloCompletionModule.proj_eq_zero_iff ⟨_, h⟩, proj_of, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_span_singleton_smul_top_iff]
  rintro ⟨y, hy⟩
  simpa [monomial_one_one_eq_X, derivative_sq] using
    congrArg (fun v ↦ (derivative (equivPolynomialSelf v)).eval 1) hy

/-- The scalar-module comparison sends the constant vector `r` to the constant `C r`. -/
example (S : Set ℕ) (r : ℤ) :
    CycloCompletionModule.scalarEquiv (PolyFamilyLimitModule.of _ _ (single ℤ 0 r) :
      CycloCompletionModule ℤ S ℤ) = CycloCompletion.fromPoly ℤ S (C r) := by
  simp

/-- The scalar-module comparison sends the degree-one vector `q` to `q`. -/
example (S : Set ℕ) :
    CycloCompletionModule.scalarEquiv (PolyFamilyLimitModule.of _ _ (single ℤ 1 1) :
      CycloCompletionModule ℤ S ℤ) = CycloCompletion.fromPoly ℤ S X := by
  simp [monomial_one_one_eq_X]

/-- The scalar-module comparison sends the degree-two vector `q²` to `q²`. -/
example (S : Set ℕ) :
    CycloCompletionModule.scalarEquiv (PolyFamilyLimitModule.of _ _ (single ℤ 2 1) :
      CycloCompletionModule ℤ S ℤ) = CycloCompletion.fromPoly ℤ S (X ^ 2) := by
  simp [monomial_one_right_eq_X_pow]

/-- The inverse comparison sends `1` to the constant vector `1`. -/
example (S : Set ℕ) :
    CycloCompletionModule.scalarEquiv.symm (1 : CycloCompletion ℤ S) =
      PolyFamilyLimitModule.of _ _ (single ℤ 0 1) := by
  rw [CycloCompletionModule.scalarEquiv_symm_apply, one_smul]

/-- Coordinatewise, the comparison sends a vector whose projection modulo `f` is the class of the
constant vector `1` to an element with residue `1` modulo `f`. -/
example (S : Set ℕ) (f : cycloIndex ℤ S) (x : CycloCompletionModule ℤ S ℤ)
    (hx : proj f x = Submodule.Quotient.mk (single ℤ 0 1)) :
    PolyFamilyLimit.proj f (CycloCompletionModule.scalarEquiv x) = 1 := by
  simp [hx]

/-- Coordinatewise, the projection modulo `f` of the inverse comparison of `a` depends only on the
residue of `a` modulo `f`. -/
example (S : Set ℕ) (f : cycloIndex ℤ S) (a b : CycloCompletion ℤ S)
    (h : PolyFamilyLimit.proj f a = PolyFamilyLimit.proj f b) :
    proj f (CycloCompletionModule.scalarEquiv.symm a) =
      proj f (CycloCompletionModule.scalarEquiv.symm b) := by
  simp [h]

/-- The projection modulo `Φ₁ ^ 2 = (q - 1) ^ 2` retains the constant vector `7`. -/
example : proj (⟨cyclotomic 1 ℤ ^ 2, cyclotomic_pow_mem_cycloIndex (Set.mem_singleton 1) 2⟩ :
    cycloIndex ℤ {1})
      (PolyFamilyLimitModule.of _ _ (single ℤ 0 7) : CycloCompletionModule ℤ {1} ℤ) ≠ 0 := by
  rw [proj_of, Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton_smul_top_iff]
  rintro ⟨y, hy⟩
  simpa using congrArg (fun v ↦ (equivPolynomialSelf v).eval 1) hy

/-- The projection modulo `Φ₁ ^ 2 = (q - 1) ^ 2` retains the degree-one vector `3q`. -/
example : proj (⟨cyclotomic 1 ℤ ^ 2, cyclotomic_pow_mem_cycloIndex (Set.mem_singleton 1) 2⟩ :
    cycloIndex ℤ {1})
      (PolyFamilyLimitModule.of _ _ (single ℤ 1 3) : CycloCompletionModule ℤ {1} ℤ) ≠ 0 := by
  rw [proj_of, Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton_smul_top_iff]
  rintro ⟨y, hy⟩
  simpa using congrArg (fun v ↦ (equivPolynomialSelf v).eval 1) hy

/-- The projection modulo `Φ₁ ^ 2 = (q - 1) ^ 2` retains the affine vector `1 - q`, whose derivative
at `q = 1` does not vanish. -/
example : proj (⟨cyclotomic 1 ℤ ^ 2, cyclotomic_pow_mem_cycloIndex (Set.mem_singleton 1) 2⟩ :
    cycloIndex ℤ {1}) (PolyFamilyLimitModule.of _ _ (single ℤ 0 1 - single ℤ 1 1) :
      CycloCompletionModule ℤ {1} ℤ) ≠ 0 := by
  rw [proj_of, Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton_smul_top_iff]
  rintro ⟨y, hy⟩
  simpa [monomial_one_one_eq_X, derivative_sq] using
    congrArg (fun v ↦ (derivative (equivPolynomialSelf v)).eval 1) hy

/-- Multiplication by `2` in the completed ring sends the constant vector `3` to `6`. -/
example (S : Set ℕ) : (2 : CycloCompletion ℤ S) •
    (PolyFamilyLimitModule.of _ _ (single ℤ 0 3) : CycloCompletionModule ℤ S ℤ) =
      PolyFamilyLimitModule.of _ _ (single ℤ 0 6) := by
  rw [two_smul, ← map_add, ← single_add]
  norm_num

/-- Multiplication by `2` in the completed ring sends the degree-one vector `-2q` to `-4q`. -/
example (S : Set ℕ) : (2 : CycloCompletion ℤ S) •
    (PolyFamilyLimitModule.of _ _ (single ℤ 1 (-2)) : CycloCompletionModule ℤ S ℤ) =
      PolyFamilyLimitModule.of _ _ (single ℤ 1 (-4)) := by
  rw [two_smul, ← map_add, ← single_add]
  norm_num

/-- Multiplication by `2` in the completed ring sends the degree-two vector `5q²` to `10q²`. -/
example (S : Set ℕ) : (2 : CycloCompletion ℤ S) •
    (PolyFamilyLimitModule.of _ _ (single ℤ 2 5) : CycloCompletionModule ℤ S ℤ) =
      PolyFamilyLimitModule.of _ _ (single ℤ 2 10) := by
  rw [two_smul, ← map_add, ← single_add]
  norm_num

/-- The map induced by the inclusion `ℤ → ℚ` sends the integral degree-one vector `-3q` to the
rational vector `-3q`. -/
example (S : Set ℕ) : CycloCompletionModule.map (Algebra.linearMap ℤ ℚ)
      (PolyFamilyLimitModule.of _ _ (single ℤ 1 (-3)) : CycloCompletionModule ℤ S ℤ) =
    PolyFamilyLimitModule.of _ _ (single ℤ 1 (-3 : ℚ)) := by
  simp

/-- Mapping along multiplication by `2` and then by `3` is mapping along multiplication by `6`. -/
example (S : Set ℕ) (x : CycloCompletionModule ℤ S ℤ) :
    CycloCompletionModule.map ((3 : ℤ) • LinearMap.id)
        (CycloCompletionModule.map ((2 : ℤ) • LinearMap.id) x) =
      CycloCompletionModule.map ((6 : ℤ) • LinearMap.id) x := by
  have h : ((3 : ℤ) • LinearMap.id).comp ((2 : ℤ) • LinearMap.id) =
      ((6 : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ) := by
    ext
    norm_num
  rw [CycloCompletionModule.map_map, h]

/-- Restriction from the orders `{1, 2}` to `{1}` retains the constant vector `7`. -/
example : CycloCompletionModule.restrict (by simp : ({1} : Set ℕ) ⊆ {1, 2})
      (PolyFamilyLimitModule.of _ _ (single ℤ 0 7) : CycloCompletionModule ℤ {1, 2} ℤ) =
    PolyFamilyLimitModule.of _ _ (single ℤ 0 7) :=
  CycloCompletionModule.restrict_of _ _

/-- Restriction from the orders `{1, 2}` to `{1}` retains the degree-one vector `-3q`. -/
example : CycloCompletionModule.restrict (by simp : ({1} : Set ℕ) ⊆ {1, 2})
      (PolyFamilyLimitModule.of _ _ (single ℤ 1 (-3)) : CycloCompletionModule ℤ {1, 2} ℤ) =
    PolyFamilyLimitModule.of _ _ (single ℤ 1 (-3)) :=
  CycloCompletionModule.restrict_of _ _

/-- Restriction from the orders `{1, 2}` to `{1}` retains the degree-two vector `5q²`. -/
example : CycloCompletionModule.restrict (by simp : ({1} : Set ℕ) ⊆ {1, 2})
      (PolyFamilyLimitModule.of _ _ (single ℤ 2 5) : CycloCompletionModule ℤ {1, 2} ℤ) =
    PolyFamilyLimitModule.of _ _ (single ℤ 2 5) :=
  CycloCompletionModule.restrict_of _ _

/-- Restriction from the orders `{1, 2}` to `{1}` is semilinear over the restriction of the
completed rings: it sends `q + 1` times the constant vector `7` to `q + 1` times the constant
vector `7`. -/
example : CycloCompletionModule.restrict (by simp : ({1} : Set ℕ) ⊆ {1, 2})
      (CycloCompletion.fromPoly ℤ {1, 2} (X + 1) •
        (PolyFamilyLimitModule.of _ _ (single ℤ 0 7) : CycloCompletionModule ℤ {1, 2} ℤ)) =
    CycloCompletion.fromPoly ℤ {1} (X + 1) • PolyFamilyLimitModule.of _ _ (single ℤ 0 (7 : ℤ)) := by
  rw [map_smulₛₗ, AlgHom.coe_toRingHom, CycloCompletion.restrict_fromPoly,
    CycloCompletionModule.restrict_of]

/-- Restricting from the orders `{1, 2, 3}` to `{1, 2}` and then to `{1}` is restricting to `{1}`
directly. -/
example (x : CycloCompletionModule ℤ {1, 2, 3} ℤ) :
    CycloCompletionModule.restrict (by simp : ({1} : Set ℕ) ⊆ {1, 2})
        (CycloCompletionModule.restrict (by simp : ({1, 2} : Set ℕ) ⊆ {1, 2, 3}) x) =
      CycloCompletionModule.restrict (by simp : ({1} : Set ℕ) ⊆ {1, 2, 3}) x :=
  CycloCompletionModule.restrict_restrict _ _ x

/-- Restriction from the orders `{1, 2}` to `{1}` after the map induced by the inclusion `ℤ → ℚ`
sends the integral constant vector `7` to the rational constant vector `7`. -/
example : CycloCompletionModule.restrict (by simp : ({1} : Set ℕ) ⊆ {1, 2})
      (CycloCompletionModule.map (Algebra.linearMap ℤ ℚ)
        (PolyFamilyLimitModule.of _ _ (single ℤ 0 7) : CycloCompletionModule ℤ {1, 2} ℤ)) =
    PolyFamilyLimitModule.of _ _ (single ℤ 0 (7 : ℚ)) := by
  simp
