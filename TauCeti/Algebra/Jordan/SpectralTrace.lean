/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Jordan.Frame.Basic
public import TauCeti.Algebra.Jordan.Quadratic
public import TauCeti.Algebra.Jordan.TraceForm
import Mathlib.Algebra.CharP.Invertible
import TauCeti.Algebra.Jordan.Euclidean
import TauCeti.Algebra.Jordan.Frame.Spectral
import TauCeti.Algebra.Jordan.FundamentalFormula
import TauCeti.Algebra.Jordan.Primitive
import TauCeti.Algebra.Order.Ring.Ordering.Semireal

/-!
# The spectral trace of a formally real Jordan algebra

Let `J` be a finite-dimensional formally real unital Jordan algebra over a real closed field `K`.
There is exactly one `K`-linear functional on `J` that takes the value `1` at every primitive
idempotent. We call it the spectral trace. If `x = ∑ i, a i • c i` for a Jordan frame `c`, then
its value at `x` is `∑ i, a i`, the sum of the eigenvalues of `x` with multiplicity.

The bilinear form `(x, y) ↦ tr(x * y)` is associative and positive definite, and every Jordan frame
is orthonormal for it.

The spectral trace shows that the size and the eigenvalues do not depend on the frame. Two families
of primitive idempotents with the same sum have the same number of members. So all Jordan frames
have the same size, and an element has the same multiset of coefficients in every Jordan frame that
represents it.

For the construction, write `P(x)` for the quadratic representation. If `p` and `q` are primitive
idempotents, then `P(p) q = s • p` and `P(q) p = t • q` for some scalars, and the fundamental
formula shows `s = t`. For a Jordan frame `c` the scalars of `c i` and `q` sum to one, because
`P(q) 1 = q`. They are also the values at `q` of the functionals `B(c i, ·) / B(c i, c i)`, where
`B` is the trace form. The sum of these functionals is the spectral trace. For associativity, a
derivation `D` satisfies `B(c i, D (c j)) = 0` for all `i` and `j`, so the spectral trace vanishes
on the range of `D`, and one applies this to the inner derivations.

## Main definitions

* `TauCeti.Jordan.spectralTrace K J`: the linear functional with value `1` at every primitive
  idempotent.

## Main results

* `TauCeti.IsPrimitiveIdempotent.exists_quadratic_apply_eq_smul`: the common scalar of two
  primitive idempotents.
* `TauCeti.Jordan.eq_spectralTrace`: the spectral trace is determined by its values at the
  primitive idempotents.
* `TauCeti.Jordan.IsJordanFrame.spectralTrace_sum_smul`: its value is the sum of the coefficients
  in any Jordan frame.
* `TauCeti.Jordan.spectralTrace_derivation`: it vanishes on the range of every derivation.
* `TauCeti.Jordan.spectralTrace_assoc` and `TauCeti.Jordan.spectralTrace_mul_self_pos`: the form
  `(x, y) ↦ tr(x * y)` is associative and positive definite.
* `TauCeti.Jordan.card_eq_card_of_sum_eq_sum`: families of primitive idempotents with the same sum
  have the same size.
* `TauCeti.Jordan.IsJordanFrame.card_eq`: any two Jordan frames have the same size.
* `TauCeti.Jordan.IsCompleteSystem.card_le_card_of_isJordanFrame`: no complete system is larger
  than a Jordan frame.
* `TauCeti.Jordan.IsJordanFrame.map_univ_eq_map_univ`: the eigenvalues with multiplicity do not
  depend on the Jordan frame.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Propositions II.2.1 and II.4.3 and
  Theorem III.1.2.
-/

public section

namespace TauCeti

open Jordan

attribute [local instance] IsScalarTower.of_commMagma

variable (K : Type*) {J : Type*} [Field K] [IsRealClosed K]

/-- Two primitive idempotents `p` and `q` compress each other to the same multiple:
`P(p) q = t • p` and `P(q) p = t • q` for a single scalar `t`. -/
theorem IsPrimitiveIdempotent.exists_quadratic_apply_eq_smul [NonUnitalNonAssocCommRing J]
    [Module K J] [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]
    {p q : J} (hp : IsPrimitiveIdempotent p) (hq : IsPrimitiveIdempotent q) :
    ∃ t : K, quadratic K p q = t • p ∧ quadratic K q p = t • q := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have coord {x : J} (hx : IsPrimitiveIdempotent x) (y : J) : ∃ t : K, quadratic K x y = t • x := by
    have h := peirceOne_mem_peirceSpace (R := K) hx.isIdempotentElem.eq y
    rw [hx.peirceSpace_one_eq_span K, Submodule.mem_span_singleton] at h
    obtain ⟨t, ht⟩ := h
    exact ⟨t, by rw [ht, quadratic_apply, hx.isIdempotentElem.eq, peirceOne_apply]⟩
  -- The fundamental formula for `P(P(x) y)`, evaluated at `x`.
  have key {x y : J} (hx : IsPrimitiveIdempotent x) {a b : K} (ha : quadratic K x y = a • x)
      (hb : quadratic K y x = b • y) : a * a = b * a := by
    have hx' : quadratic K x x = x := by
      rw [quadratic_apply, hx.isIdempotentElem.eq, hx.isIdempotentElem.eq, two_smul,
        add_sub_cancel_left]
    have h := LinearMap.congr_fun (fundamentalFormula K (isSMulRegular_two K J) x y) x
    rw [ha, quadratic_smul, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      hx', hb, map_smul, ha, smul_smul, sq] at h
    exact smul_left_injective K hx.ne_zero h
  obtain ⟨a, ha⟩ := coord hp q
  obtain ⟨b, hb⟩ := coord hq p
  obtain rfl : a = b := by
    by_cases h : a = 0
    · have h' := key hq hb ha
      rw [h, zero_mul, mul_self_eq_zero] at h'
      exact h.trans h'.symm
    · exact mul_right_cancel₀ h (key hp ha hb)
  exact ⟨a, ha, hb⟩

namespace Jordan

section Existence

variable (J) [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
  [Module.Finite K J] [IsFormallyReal J]

/-- For a Jordan frame `c`, the functional `∑ i, B(c i, ·) / B(c i, c i)` takes the value `1` at
every primitive idempotent. -/
private theorem sum_traceForm_eq_one [Invertible (2 : K)] {ι : Type*} [Fintype ι] {c : ι → J}
    (hc : IsJordanFrame c) {p : J} (hp : IsPrimitiveIdempotent p) :
    (∑ i, (mulTrace K (c i))⁻¹ • traceForm K (c i)) p = 1 := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  choose t ht ht' using fun i ↦ (hc.isPrimitive i).exists_quadratic_apply_eq_smul K hp
  have h (i) : (mulTrace K (c i))⁻¹ * traceForm K (c i) p = t i := by
    have h0 : mulTrace K (c i) ≠ 0 := (one_pos.trans_le
      (one_le_mulTrace_of_isIdempotentElem K (hc.isIdempotentElem i) (hc.nonzero i))).ne'
    have h1 : t i * mulTrace K (c i) = traceForm K (c i) p := by
      rw [← smul_eq_mul, ← map_smul, ← ht, quadratic_apply, map_sub, map_smul, ← mulTrace_assoc,
        (hc.isIdempotentElem i).eq, two_smul, add_sub_cancel_left, traceForm_apply]
    rw [← h1, mul_comm, mul_inv_cancel_right₀ h0]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, h]
  refine smul_left_injective K hp.ne_zero ?_
  dsimp only
  rw [Finset.sum_smul, ← Finset.sum_congr rfl fun i _ ↦ ht' i, ← map_sum, hc.sum_eq_one,
    quadratic_apply_one, hp.isIdempotentElem.eq, one_smul]

/-- A linear functional with value `1` at every primitive idempotent exists. -/
private theorem exists_linearMap_eq_one :
    ∃ f : J →ₗ[K] K, ∀ p, IsPrimitiveIdempotent p → f p = 1 := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨n, c, -, hc, -⟩ := exists_isJordanFrame_eq_sum_smul K (0 : J)
  exact ⟨_, fun p hp ↦ sum_traceForm_eq_one K J hc hp⟩

/-- The spectral trace of a formally real Jordan algebra: the linear functional that takes the
value `1` at every primitive idempotent. It is unique by `TauCeti.Jordan.eq_spectralTrace`, and
`TauCeti.Jordan.IsJordanFrame.spectralTrace_eq_sum_traceForm` gives a formula for it. -/
noncomputable def spectralTrace : J →ₗ[K] K := (exists_linearMap_eq_one K J).choose

end Existence

variable {K} [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
  [Module.Finite K J] [IsFormallyReal J] {ι κ : Type*}

variable (K) in
/-- The spectral trace of a primitive idempotent is one. -/
theorem _root_.TauCeti.IsPrimitiveIdempotent.spectralTrace_eq_one {p : J}
    (hp : IsPrimitiveIdempotent p) : spectralTrace K J p = 1 :=
  (exists_linearMap_eq_one K J).choose_spec p hp

/-- The spectral trace of a linear combination of a Jordan frame is the sum of the
coefficients. -/
theorem IsJordanFrame.spectralTrace_sum_smul [Fintype ι] {c : ι → J} (hc : IsJordanFrame c)
    (a : ι → K) : spectralTrace K J (∑ i, a i • c i) = ∑ i, a i := by
  simp [(hc.isPrimitive _).spectralTrace_eq_one K]

/-- The spectral trace is the only linear functional with value `1` at every primitive
idempotent. -/
theorem eq_spectralTrace {f : J →ₗ[K] K} (hf : ∀ p, IsPrimitiveIdempotent p → f p = 1) :
    f = spectralTrace K J := by
  ext x
  obtain ⟨n, c, a, hc, rfl⟩ := exists_isJordanFrame_eq_sum_smul K x
  simp [hc.spectralTrace_sum_smul, hf _ (hc.isPrimitive _)]

variable (K) in
/-- The spectral trace of the unit is the size of any Jordan frame. -/
theorem IsJordanFrame.spectralTrace_one [Fintype ι] {c : ι → J} (hc : IsJordanFrame c) :
    spectralTrace K J 1 = Fintype.card ι := by
  simpa [hc.sum_eq_one] using hc.spectralTrace_sum_smul (K := K) fun _ ↦ 1

/-- The spectral trace is invariant under Jordan isomorphisms. -/
theorem spectralTrace_map {J' : Type*} [NonAssocCommRing J'] [Module K J'] [SMulCommClass K J' J']
    [IsCommJordan J'] [Module.Finite K J'] [IsFormallyReal J'] (e : J ≃ₗ[K] J')
    (he : ∀ x y, e (x * y) = e x * e y) (x : J) :
    spectralTrace K J' (e x) = spectralTrace K J x := by
  refine LinearMap.congr_fun (eq_spectralTrace (f := spectralTrace K J' ∘ₗ e.toLinearMap)
    fun p hp ↦ IsPrimitiveIdempotent.spectralTrace_eq_one K ?_) x
  refine isPrimitiveIdempotent_of_eq_zero_or_eq ((he p p).symm.trans
    (congrArg e hp.isIdempotentElem.eq)) (e.map_ne_zero_iff.2 hp.ne_zero) fun d hd h₁ h₂ ↦ ?_
  obtain ⟨d, rfl⟩ := e.surjective d
  simp only [IsIdempotentElem, LinearEquiv.coe_toLinearMap, ← he, e.injective.eq_iff] at hd h₁ h₂
  simpa using hp.eq_zero_or_eq hd h₁ h₂

variable (K) in
/-- The spectral trace in terms of the trace form `B` and any Jordan frame `c`: it is the functional
`∑ i, B(c i, ·) / B(c i, c i)`. -/
theorem IsJordanFrame.spectralTrace_eq_sum_traceForm [Fintype ι] {c : ι → J}
    (hc : IsJordanFrame c) :
    spectralTrace K J = ∑ i, (mulTrace K (c i))⁻¹ • traceForm K (c i) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  exact (eq_spectralTrace fun p hp ↦ sum_traceForm_eq_one K J hc hp).symm

/-! ### The trace inner product -/

/-- The spectral trace vanishes on the range of every derivation. -/
theorem spectralTrace_derivation (D : derivationLieAlgebra K J) (x : J) :
    spectralTrace K J ((D : Module.End K J) x) = 0 := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨n, c, a, hc, rfl⟩ := exists_isJordanFrame_eq_sum_smul K x
  -- A derivation moves the members of a frame to elements orthogonal to the whole frame.
  have h (i j) : traceForm K (c i) ((D : Module.End K J) (c j)) = 0 := by
    have hself (z : J) : traceForm K (c i) (c i * z) = traceForm K (c i) z := by
      rw [← traceForm_assoc, (hc.isIdempotentElem i).eq]
    have hD := congrArg (traceForm K (c i)) (derivationLieAlgebra.leibniz D (c i) (c j))
    rw [map_add, hself, mul_comm ((D : Module.End K J) (c i)), ← traceForm_assoc] at hD
    obtain rfl | hij := eq_or_ne i j
    · rw [(hc.isIdempotentElem i).eq] at hD
      exact left_eq_add.1 hD
    · simpa only [hc.orthogonal hij, hc.orthogonal hij.symm, map_zero, LinearMap.zero_apply,
        zero_add] using hD.symm
  simp [hc.spectralTrace_eq_sum_traceForm K, h]

/-- The bilinear form `(x, y) ↦ tr(x * y)` is associative: left multiplication is self-adjoint
for it. -/
theorem spectralTrace_assoc (x y z : J) :
    spectralTrace K J (x * y * z) = spectralTrace K J (y * (x * z)) := by
  have h := spectralTrace_derivation (jordanInnerDerivation K z y) x
  rwa [jordanInnerDerivation_apply, map_sub, sub_eq_zero, mul_comm z, mul_comm y x,
    mul_comm z x] at h

/-- A Jordan frame is orthonormal for the bilinear form `(x, y) ↦ tr(x * y)`. -/
theorem IsJordanFrame.spectralTrace_sum_smul_mul_sum_smul [Fintype ι] {c : ι → J}
    (hc : IsJordanFrame c) (a b : ι → K) :
    spectralTrace K J ((∑ i, a i • c i) * ∑ i, b i • c i) = ∑ i, a i * b i := by
  rw [hc.toIsCompleteSystem.sum_smul_mul_sum_smul, hc.spectralTrace_sum_smul]

/-- The spectral trace of the square of a nonzero element is positive. -/
theorem spectralTrace_mul_self_pos [LinearOrder K] [IsStrictOrderedRing K] {x : J} (hx : x ≠ 0) :
    0 < spectralTrace K J (x * x) := by
  obtain ⟨n, c, a, hc, rfl⟩ := exists_isJordanFrame_eq_sum_smul K x
  rw [hc.spectralTrace_sum_smul_mul_sum_smul]
  refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (a i)) ?_
  by_contra! h
  refine hx (Finset.sum_eq_zero fun i hi ↦ ?_)
  rw [mul_self_eq_zero.1 ((h i hi).antisymm (mul_self_nonneg _)), zero_smul]

/-! ### Consequences for Jordan frames -/

variable (K)

include K in
/-- Two finite families of primitive idempotents with the same sum have the same number of
members. The members of a family need not be orthogonal. -/
theorem card_eq_card_of_sum_eq_sum {s : Finset ι} {t : Finset κ} {c : ι → J} {d : κ → J}
    (hc : ∀ i ∈ s, IsPrimitiveIdempotent (c i)) (hd : ∀ j ∈ t, IsPrimitiveIdempotent (d j))
    (h : ∑ i ∈ s, c i = ∑ j ∈ t, d j) : s.card = t.card := by
  have h' := congrArg (spectralTrace K J) h
  rw [map_sum, map_sum, Finset.sum_congr rfl fun i hi ↦ (hc i hi).spectralTrace_eq_one K,
    Finset.sum_congr rfl fun j hj ↦ (hd j hj).spectralTrace_eq_one K] at h'
  exact Nat.cast_injective (R := K) (by simpa using h')

variable [Fintype ι] [Fintype κ] {c : ι → J} {d : κ → J}

include K in
/-- Any two Jordan frames of a finite-dimensional formally real Jordan algebra over a real closed
field have the same size. -/
theorem IsJordanFrame.card_eq (hc : IsJordanFrame c) (hd : IsJordanFrame d) :
    Fintype.card ι = Fintype.card κ :=
  card_eq_card_of_sum_eq_sum K (fun i _ ↦ hc.isPrimitive i) (fun j _ ↦ hd.isPrimitive j)
    (hc.sum_eq_one.trans hd.sum_eq_one.symm)

include K in
/-- A complete system has at most as many members as a Jordan frame. -/
theorem IsCompleteSystem.card_le_card_of_isJordanFrame (hc : IsCompleteSystem c)
    (hd : IsJordanFrame d) : Fintype.card ι ≤ Fintype.card κ := by
  classical
  obtain ⟨m, q, f, hq, hf⟩ := hc.exists_frame_refinement K
  have hsurj : Function.Surjective f := fun i ↦ by
    by_contra! h
    exact hc.nonzero i ((hf i).trans (Finset.sum_eq_zero fun j hj ↦
      (h j (Finset.mem_filter.1 hj).2).elim))
  exact (Fintype.card_le_of_surjective f hsurj).trans_eq (hq.card_eq K hd)

variable {K} {a : ι → K} {b : κ → K}

/-- If an element is a linear combination of two Jordan frames, then a scalar occurs equally often
as a coefficient in both. -/
theorem IsJordanFrame.card_filter_eq [DecidableEq K] (hc : IsJordanFrame c) (hd : IsJordanFrame d)
    (h : ∑ i, a i • c i = ∑ j, b j • d j) (μ : K) :
    (Finset.univ.filter fun i ↦ a i = μ).card = (Finset.univ.filter fun j ↦ b j = μ).card :=
  card_eq_card_of_sum_eq_sum K (fun i _ ↦ hc.isPrimitive i) (fun j _ ↦ hd.isPrimitive j)
    (hc.toIsCompleteSystem.sum_filter_eq_of_sum_smul_eq_sum_smul hd.toIsCompleteSystem h μ)

/-- The eigenvalues of an element with multiplicity do not depend on the Jordan frame: two linear
combinations of Jordan frames representing the same element have the same multiset of
coefficients. -/
theorem IsJordanFrame.map_univ_eq_map_univ (hc : IsJordanFrame c) (hd : IsJordanFrame d)
    (h : ∑ i, a i • c i = ∑ j, b j • d j) :
    Finset.univ.val.map a = Finset.univ.val.map b := by
  classical
  ext μ
  simp only [Multiset.count_map, eq_comm (a := μ), ← Finset.filter_val, Finset.card_val]
  exact hc.card_filter_eq hd h μ

end Jordan

end TauCeti
