/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Split.Dickson
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.CliffordAlgebra.Filtration
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
import TauCeti.LinearAlgebra.Trace.AlgHom
import TauCeti.RepresentationTheory.Spin.Representation
import TauCeti.RepresentationTheory.Spin.Structure

/-!
# The determinant and the Dickson invariant of the split even form

Let `R` be a commutative ring, `n ≥ 1`, and `q = TauCeti.splitEvenForm R n`. Every orthogonal
automorphism `g` of `q` has determinant `det g = 1 - 2 d`, where `d` is its Dickson invariant
`TauCeti.splitEvenDickson g`. Since `d` is an idempotent, this says `det = (-1)^{D_q}` on every
connected component of `Spec R`. Nothing is assumed of `2`: when `2 = 0` every determinant is `1`,
while the Dickson invariant still separates the two components of the orthogonal group.

## Main results

* `TauCeti.det_eq_one_sub_two_mul_splitEvenDickson`: `det g = 1 - 2 d(g)`.

## Implementation notes

Conrad reduces `det = (-1)^{D_q}` to the generic fibre over `ℚ` of the split orthogonal group over
`ℤ`. We argue over any commutative ring instead, with the supertrace of the Fock module. The Fock
action `ρ` of `C(q)` on `S = ⋀ Rⁿ` (`TauCeti.spinAction` for `TauCeti.splitEvenPolarization`) is an
isomorphism onto `End(S)`. Write `eᵢ = (δᵢ*, 0)` and `fᵢ = (0, δᵢ)` for the hyperbolic basis and
`z = TauCeti.splitEvenCentralIdempotent R n`. The element `γ = 1 - 2z` anticommutes with vectors,
and the supertrace `str x = tr (ρ (γ x))` has three properties.

1. It vanishes on products of fewer than `2n` basis vectors. On an odd product `P` this is because
   `z P = P (1 - z)`. On an even product, pigeonhole gives an index `i` such that `fᵢ`, say, does
   not occur, so `ι fᵢ` commutes with `P`, and `str P = str (P (fᵢ eᵢ + eᵢ fᵢ)) = 0` by
   supercyclicity.
2. `str (g x) = (1 - 2d) str x`. The trace is invariant under algebra automorphisms of `End(S)`
   (`AlgHom.trace_apply_end`), and `g(γ) = (1 - 2d) γ`.
3. `str (e₁ f₁ ⋯ eₙ fₙ) = 1`, since the product acts on `S` as the projection onto the vacuum.

By 1, `(v₁, …, v_{2n}) ↦ str (v₁ ⋯ v_{2n})` is an alternating `2n`-form on the free module of rank
`2n`, so `g` multiplies it by `det g`. Evaluating at the product of 3 and comparing with 2 gives
`det g = 1 - 2d`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C: the definition (C.2.2) of `D_q` on p. 313, and
  Corollary C.3.2 (p. 320), `det = (-1)^{D_q}`.
-/

public section

open CliffordAlgebra QuadraticMap TauCeti.Algebra TauCeti.Algebra.wordFiltration

namespace TauCeti

variable {R : Type*} [CommRing R] {n : ℕ}

local notation "q" => splitEvenForm R n

local notation "V" => SplitEvenSpace R n

local notation "S" => ExteriorAlgebra R (SpinPolarizationData.W (splitEvenPolarization R n))

local notation "ρ" => spinAction (splitEvenForm R n) (splitEvenPolarization R n)

local notation "z" => (splitEvenCentralIdempotent R n : CliffordAlgebra (splitEvenForm R n))

/-- The first isotropic summand of the split polarization is free, with basis `splitEvenBasis`. -/
private local instance free_splitEvenPolarization_W :
    Module.Free R (splitEvenPolarization R n).W :=
  .of_basis (splitEvenBasis R n)

/-- The first isotropic summand of the split polarization is finite. -/
private local instance finite_splitEvenPolarization_W :
    Module.Finite R (splitEvenPolarization R n).W :=
  .of_basis (splitEvenBasis R n)

/-! ### The grading element -/

/-- `z` is idempotent in the Clifford algebra. -/
private theorem z_mul_z : z * z = z := by
  rw [← Subalgebra.coe_mul, isIdempotentElem_splitEvenCentralIdempotent.eq]

/-- A vector exchanges `z` and `1 - z`: `z v = v (1 - z)`. -/
private theorem z_mul_ι (v : V) : z * ι q v = ι q v * (1 - z) := by
  rw [mul_sub, mul_one, ι_mul_splitEvenCentralIdempotent, sub_mul, one_mul, sub_sub_cancel]

/-- The grading element `γ = 1 - 2z`. It acts on the Fock module as the parity `(-1)^{deg}`. -/
private noncomputable def grading : CliffordAlgebra q :=
  1 - (2 : R) • z

private theorem grading_mul_grading : (grading : CliffordAlgebra q) * grading = 1 := by
  simp only [grading, sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, z_mul_z]
  module

/-- `γ` anticommutes with vectors: `γ x = involute x * γ`, for the grade involution `involute`. -/
private theorem grading_mul (x : CliffordAlgebra q) : grading * x = involute x * grading := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι v =>
    simp only [grading, involute_ι, neg_mul, mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc,
      mul_smul_comm, ι_mul_splitEvenCentralIdempotent]
    module
  | mul x y hx hy => rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]

/-! ### The supertrace -/

/-- The supertrace `x ↦ tr (ρ (γ x))` of the Fock module. -/
private noncomputable def str : CliffordAlgebra q →ₗ[R] R :=
  LinearMap.trace R S ∘ₗ (ρ).toLinearMap ∘ₗ LinearMap.mulLeft R grading

private theorem str_apply (x : CliffordAlgebra q) :
    str x = LinearMap.trace R S (ρ (grading * x)) :=
  rfl

/-- **Supercyclicity**: `str (x y) = str (involute y * x)`, for the grade involution `involute`. -/
private theorem str_mul (x y : CliffordAlgebra q) : str (x * y) = str (involute y * x) := by
  calc str (x * y) = LinearMap.trace R S (ρ (grading * x) * ρ y) := by
        rw [str_apply, ← mul_assoc, map_mul]
    _ = LinearMap.trace R S (ρ y * ρ (grading * x)) := LinearMap.trace_mul_comm R _ _
    _ = LinearMap.trace R S (ρ (grading * involute y * x)) := by
        rw [← map_mul, grading_mul (involute y), involute_involute, mul_assoc]
    _ = str (involute y * x) := by rw [str_apply, mul_assoc]

/-! ### Vanishing below the top degree -/

/-- `z` passes through a product of vectors, and becomes `1 - z` when the product is odd. -/
private theorem z_mul_prod (l : List V) :
    z * (l.map (ι q)).prod = (l.map (ι q)).prod * (if Even l.length then z else 1 - z) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have h : z * (ι q v * (l.map (ι q)).prod) = ι q v * ((l.map (ι q)).prod -
        (l.map (ι q)).prod * (if Even l.length then z else 1 - z)) := by
      rw [← mul_assoc, z_mul_ι, mul_assoc, sub_mul, one_mul, ih]
    rw [List.map_cons, List.prod_cons, h, List.length_cons]
    simp only [Nat.even_add_one]
    split_ifs <;> noncomm_ring

/-- The trace of `ρ (c x)` vanishes for an idempotent `c` with `c x c = 0`. -/
private theorem trace_spinAction_mul_eq_zero {c x : CliffordAlgebra q} (hc : c * c = c)
    (h : c * x * c = 0) : LinearMap.trace R S (ρ (c * x)) = 0 := by
  calc LinearMap.trace R S (ρ (c * x)) = LinearMap.trace R S (ρ c * ρ (c * x)) := by
        rw [← map_mul, ← mul_assoc, hc]
    _ = LinearMap.trace R S (ρ (c * x) * ρ c) := LinearMap.trace_mul_comm R _ _
    _ = 0 := by rw [← map_mul, h, map_zero, map_zero]

/-- The supertrace vanishes on a product of an odd number of vectors. -/
private theorem str_prod_eq_zero_of_odd {l : List V} (hl : Odd l.length) :
    str (l.map (ι q)).prod = 0 := by
  have hne : ¬Even l.length := Nat.not_even_iff_odd.2 hl
  have h := z_mul_prod l
  simp only [hne, ↓reduceIte] at h
  have h' : (1 - z) * (l.map (ι q)).prod = (l.map (ι q)).prod * z := by
    rw [sub_mul, one_mul, h, mul_sub, mul_one, sub_sub_cancel]
  have hz' : (1 - z) * (1 - z) = 1 - z := by
    rw [sub_mul, one_mul, mul_sub, mul_one, z_mul_z, sub_self, sub_zero]
  have hγ : (grading : CliffordAlgebra q) = (1 - z) - z := by
    rw [grading]
    module
  rw [str_apply, hγ, sub_mul, map_sub, map_sub,
    trace_spinAction_mul_eq_zero hz'
      (by rw [h', mul_assoc, mul_sub, mul_one, z_mul_z, sub_self, mul_zero]),
    trace_spinAction_mul_eq_zero z_mul_z
      (by rw [h, mul_assoc, sub_mul, one_mul, z_mul_z, sub_self, mul_zero]), sub_zero]

/-- The supertrace vanishes on an element commuting with `ι e`, for a vector `e` paired with some
`f` by the polar form. -/
private theorem str_eq_zero_of_commute {e f : V} (hef : polar q e f = 1) {x : CliffordAlgebra q}
    (hx : Commute (ι q e) x) : str x = 0 := by
  have h1 : ι q e * ι q f + ι q f * ι q e = 1 := by rw [ι_mul_ι_add_swap, hef, map_one]
  have h2 : str (x * ι q f * ι q e) = -str (x * ι q e * ι q f) := by
    rw [str_mul, involute_ι, neg_mul, map_neg, ← mul_assoc, hx.eq]
  calc str x = str (x * (ι q e * ι q f + ι q f * ι q e)) := by rw [h1, mul_one]
    _ = str (x * ι q e * ι q f) + str (x * ι q f * ι q e) := by
        rw [mul_add, map_add, ← mul_assoc, ← mul_assoc]
    _ = 0 := by rw [h2, add_neg_cancel]

/-- A vector orthogonal to every factor of a product of vectors passes through it with the sign
`(-1)^{length}`. -/
private theorem ι_mul_prod_of_polar_eq_zero {e : V} {l : List V}
    (hl : ∀ v ∈ l, polar q e v = 0) :
    ι q e * (l.map (ι q)).prod = (-1 : R) ^ l.length • ((l.map (ι q)).prod * ι q e) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have hv : ι q e * ι q v = -(ι q v * ι q e) := by
      rw [eq_neg_iff_add_eq_zero, ι_mul_ι_add_swap, hl v List.mem_cons_self, map_zero]
    have ih' := ih fun w hw ↦ hl w (List.mem_cons_of_mem _ hw)
    rw [List.map_cons, List.prod_cons, List.length_cons,
      show ι q e * (ι q v * (l.map (ι q)).prod) = ι q e * ι q v * (l.map (ι q)).prod from
        (mul_assoc _ _ _).symm, hv, neg_mul, mul_assoc, ih', mul_smul_comm, pow_succ]
    rw [show ι q v * ((l.map (ι q)).prod * ι q e) = ι q v * (l.map (ι q)).prod * ι q e from
      (mul_assoc _ _ _).symm]
    module

/-- A vector orthogonal to every factor of an even product of vectors commutes with it. -/
private theorem commute_ι_prod_of_polar_eq_zero {e : V} {l : List V}
    (hl : ∀ v ∈ l, polar q e v = 0) (he : Even l.length) : Commute (ι q e) (l.map (ι q)).prod := by
  rw [Commute, SemiconjBy, ι_mul_prod_of_polar_eq_zero hl, he.neg_one_pow, one_smul]

/-- `fᵢ` is orthogonal to every basis vector other than `eᵢ`. -/
private theorem polar_inr_eq_zero {i : Fin n} {x : Fin n ⊕ Fin n} (hx : x ≠ Sum.inl i) :
    polar q (splitEvenDualBasis R n (.inr i)) (splitEvenDualBasis R n x) = 0 := by
  rcases x with j | j
  · have hij : i ≠ j := fun h ↦ hx (h ▸ rfl)
    simp [polar_splitEvenForm, hij]
  · simp [polar_splitEvenForm]

/-- `eᵢ` is orthogonal to every basis vector other than `fᵢ`. -/
private theorem polar_inl_eq_zero {i : Fin n} {x : Fin n ⊕ Fin n} (hx : x ≠ Sum.inr i) :
    polar q (splitEvenDualBasis R n (.inl i)) (splitEvenDualBasis R n x) = 0 := by
  rcases x with j | j
  · simp [polar_splitEvenForm]
  · have hij : j ≠ i := fun h ↦ hx (h ▸ rfl)
    simp [polar_splitEvenForm, hij]

private theorem polar_inr_inl (i : Fin n) :
    polar q (splitEvenDualBasis R n (.inr i)) (splitEvenDualBasis R n (.inl i)) = 1 := by
  simp [polar_splitEvenForm]

private theorem polar_inl_inr (i : Fin n) :
    polar q (splitEvenDualBasis R n (.inl i)) (splitEvenDualBasis R n (.inr i)) = 1 := by
  simp [polar_splitEvenForm]

/-- A word of length less than `2n` in `Fin n ⊕ Fin n` misses `Sum.inl i` or `Sum.inr i` for some
`i`. -/
private theorem exists_not_mem {w : List (Fin n ⊕ Fin n)} (hw : w.length < 2 * n) :
    ∃ i, Sum.inl i ∉ w ∨ Sum.inr i ∉ w := by
  set m : Multiset (Fin n ⊕ Fin n) := Multiset.ofList w
  have hcard : ∑ x, m.count x = w.length := by
    rw [Multiset.sum_count_eq_card fun a _ ↦ Finset.mem_univ a, Multiset.coe_card]
  rw [Fintype.sum_sum_type] at hcard
  have hsum : ∑ i, (m.count (.inl i) + m.count (.inr i)) < ∑ _i : Fin n, 2 := by
    rw [Finset.sum_add_distrib, hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
  have h : m.count (.inl i) = 0 ∨ m.count (.inr i) = 0 := by omega
  exact ⟨i, by simpa only [Multiset.count_eq_zero, m, Multiset.mem_coe] using h⟩

/-- **The supertrace vanishes below the top degree**: it kills products of fewer than `2n`
vectors. -/
private theorem str_eq_zero_of_mem_filtration {k : ℕ} (hk : k < 2 * n) {x : CliffordAlgebra q}
    (hx : x ∈ filtration q k) : str x = 0 := by
  rw [filtration, ← span_prod_map_eq_wordFiltration _ (splitEvenDualBasis R n)
    (splitEvenDualBasis R n).span_eq k] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, hw, rfl⟩ := h
    rw [show (w.map fun i ↦ ι q (splitEvenDualBasis R n i)) =
      (w.map (splitEvenDualBasis R n)).map (ι q) from (List.map_map ..).symm]
    rcases Nat.even_or_odd w.length with he | ho
    · obtain ⟨i, hi | hi⟩ := exists_not_mem (hw.trans_lt hk)
      · refine str_eq_zero_of_commute (polar_inr_inl i)
          (commute_ι_prod_of_polar_eq_zero (fun v hv ↦ ?_) (by rwa [List.length_map]))
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
        exact polar_inr_eq_zero fun h ↦ hi (h ▸ hx)
      · refine str_eq_zero_of_commute (polar_inl_inr i)
          (commute_ι_prod_of_polar_eq_zero (fun v hv ↦ ?_) (by rwa [List.length_map]))
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
        exact polar_inl_eq_zero fun h ↦ hi (h ▸ hx)
    · exact str_prod_eq_zero_of_odd (by rwa [List.length_map])
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

/-! ### The top degree -/

/-- The supertrace kills `filtration q k` for `k < 2n`, so it descends to the graded piece of
degree `k + 1`. -/
private noncomputable def strTop {k : ℕ} (hk : k < 2 * n) : GradedPiece (ι q) (k + 1) →ₗ[R] R :=
  (previousRestricted (ι q) (k + 1)).liftQ (str ∘ₗ (filtration q (k + 1)).subtype)
    fun x hx ↦ by
      rw [previousRestricted_succ, Submodule.mem_comap] at hx
      exact LinearMap.mem_ker.2 (str_eq_zero_of_mem_filtration hk hx)

/-- The alternating `(k + 1)`-form `v ↦ str (v₀ ⋯ v_k)`, for `k < 2n`. -/
private noncomputable def strForm {k : ℕ} (hk : k < 2 * n) : V [⋀^Fin (k + 1)]→ₗ[R] R :=
  (strTop hk ∘ₗ filtrationLeadingTerm q k).compAlternatingMap (exteriorPower.ιMulti R (k + 1))

private theorem strForm_apply {k : ℕ} (hk : k < 2 * n) (v : Fin (k + 1) → V) :
    strForm hk v = str (List.ofFn (ι q ∘ v)).prod := by
  simp only [strForm, strTop, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    filtrationLeadingTerm_apply_ιMulti, Submodule.liftQ_apply, Submodule.coe_subtype]

/-- **The supertrace of a product of `2n` vectors scales by the determinant.** -/
private theorem str_prod_map_apply [NeZero n] (g : V →ₗ[R] V) {l : List V}
    (hl : l.length = 2 * n) :
    str (l.map fun v ↦ ι q (g v)).prod = LinearMap.det g * str (l.map (ι q)).prod := by
  obtain ⟨k, v, rfl⟩ : ∃ (k : ℕ) (v : Fin (k + 1) → V), l = List.ofFn v := by
    rcases l with _ | ⟨a, l⟩
    · have := NeZero.ne n
      simp at hl
      omega
    · exact ⟨l.length, (a :: l).get, (List.ofFn_get _).symm⟩
  rw [List.length_ofFn] at hl
  have hk : k < 2 * n := by omega
  have h1 : (List.ofFn v).map (fun x ↦ ι q (g x)) = List.ofFn (ι q ∘ (g ∘ v)) := by
    rw [List.map_ofFn]
    rfl
  rw [h1, List.map_ofFn, ← strForm_apply hk, ← strForm_apply hk,
    (strForm hk).eq_smul_basis_det ((splitEvenDualBasis R n).reindex
      (finSumFinEquiv.trans (finCongr (by omega : n + n = k + 1)))),
    smul_apply, smul_apply, Module.Basis.det_comp, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-! ### The vacuum projector -/

/-- The product `e₁ f₁ ⋯ eₙ fₙ`, which acts on the Fock module as the projection onto the
vacuum. -/
private noncomputable def vacuum : CliffordAlgebra q :=
  ((List.finRange n).map fun i ↦
    ι q (splitEvenDualBasis R n (.inl i)) * ι q (splitEvenDualBasis R n (.inr i))).prod

/-- `eᵢ fᵢ` commutes with `fⱼ` for `j ≠ i`. -/
private theorem commute_ι_inr {i j : Fin n} (hij : i ≠ j) :
    Commute (ι q (splitEvenDualBasis R n (.inl i)) * ι q (splitEvenDualBasis R n (.inr i)))
      (ι q (splitEvenDualBasis R n (.inr j))) := by
  have h := commute_ι_prod_of_polar_eq_zero (e := splitEvenDualBasis R n (.inr j))
    (l := [splitEvenDualBasis R n (.inl i), splitEvenDualBasis R n (.inr i)])
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨polar_inr_eq_zero (by simpa using hij), polar_inr_eq_zero (by simp)⟩)
    (by simp)
  simpa using h.symm

/-- `eᵢ fᵢ fᵢ = 0`. -/
private theorem ι_mul_ι_mul_ι_inr (i : Fin n) :
    ι q (splitEvenDualBasis R n (.inl i)) * ι q (splitEvenDualBasis R n (.inr i)) *
      ι q (splitEvenDualBasis R n (.inr i)) = 0 := by
  rw [mul_assoc, ι_sq_scalar]
  simp

/-- A product of the `eᵢ fᵢ` over a list of indices containing `j` is killed by `fⱼ` on the
right. -/
private theorem prod_mul_ι_inr {L : List (Fin n)} {j : Fin n} (hj : j ∈ L) :
    (L.map fun i ↦ ι q (splitEvenDualBasis R n (.inl i)) *
      ι q (splitEvenDualBasis R n (.inr i))).prod * ι q (splitEvenDualBasis R n (.inr j)) = 0 := by
  induction L with
  | nil => exact absurd hj List.not_mem_nil
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    by_cases hjL : j ∈ L
    · rw [ih hjL, mul_zero]
    · obtain rfl : j = i := by simpa [hjL] using hj
      have hc : Commute (L.map fun i ↦ ι q (splitEvenDualBasis R n (.inl i)) *
          ι q (splitEvenDualBasis R n (.inr i))).prod (ι q (splitEvenDualBasis R n (.inr j))) :=
        Commute.list_prod_left _ _ fun x hx ↦ by
          obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hx
          exact commute_ι_inr fun h ↦ hjL (h ▸ hi')
      rw [hc.eq, ← mul_assoc, ι_mul_ι_mul_ι_inr, zero_mul]

/-- The vacuum projector is killed by every vector of the first isotropic summand on the right. -/
private theorem vacuum_mul_ι_W (w : (splitEvenPolarization R n).W) : vacuum * ι q (w : V) = 0 := by
  rw [← (splitEvenBasis R n).sum_repr w, Submodule.coe_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Submodule.coe_smul, map_smul, mul_smul_comm, coe_splitEvenBasis,
    ← splitEvenDualBasis_inr R n j, vacuum, prod_mul_ι_inr (List.mem_finRange j), smul_zero]

/-- `eᵢ fᵢ` fixes the vacuum `1 ∈ ⋀W`. -/
private theorem spinAction_ι_mul_ι_one (i : Fin n) :
    ρ (ι q (splitEvenDualBasis R n (.inl i)) * ι q (splitEvenDualBasis R n (.inr i))) 1 = 1 := by
  have hf : splitEvenDualBasis R n (.inl i) ∈ (splitEvenPolarization R n).W' := by
    rw [splitEvenPolarization_W']
    simp [Submodule.mem_prod]
  have hsum := ι_mul_ι_add_swap (Q := q) (splitEvenDualBasis R n (.inr i))
    (splitEvenDualBasis R n (.inl i))
  rw [polar_inr_inl, map_one] at hsum
  rw [eq_sub_of_add_eq' hsum, map_sub, map_one (spinAction q (splitEvenPolarization R n)),
    LinearMap.sub_apply, one_apply_eq_self, map_mul, mul_apply_eq_comp,
    show splitEvenDualBasis R n (.inl i) =
      ((⟨_, hf⟩ : (splitEvenPolarization R n).W') : V) from rfl,
    spinAction_ι_contract, contractLeft_one, map_zero, sub_zero]

/-- The vacuum projector fixes the vacuum. -/
private theorem spinAction_vacuum_one : ρ vacuum 1 = 1 := by
  rw [vacuum]
  induction List.finRange n with
  | nil => simp
  | cons i L ih => rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih,
      spinAction_ι_mul_ι_one]

/-- **The vacuum projector**: `e₁ f₁ ⋯ eₙ fₙ` acts on `⋀W` as `s ↦ s₀`, the projection onto the
scalars. -/
private theorem spinAction_vacuum :
    ρ vacuum =
      Algebra.linearMap R S ∘ₗ (ExteriorAlgebra.algebraMapInv : S →ₐ[R] R).toLinearMap := by
  refine LinearMap.ext fun s ↦ ?_
  induction s using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ExteriorAlgebra.algebraMap_leftInverse,
      Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul, spinAction_vacuum_one]
  | add x y hx hy => rw [map_add, hx, hy, map_add]
  | ι_mul x w _ =>
    rw [← spinAction_ι_wedge, ← mul_apply_eq_comp, ← map_mul, vacuum_mul_ι_W, map_zero,
      LinearMap.zero_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, spinAction_ι_wedge,
      map_mul, ExteriorAlgebra.algebraMapInv_ι, zero_mul, map_zero]

/-- The supertrace of the vacuum projector is `1`. -/
private theorem str_vacuum : str (vacuum : CliffordAlgebra q) = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have hid : (ExteriorAlgebra.algebraMapInv : S →ₐ[R] R).toLinearMap ∘ₗ
      ((ρ grading) ∘ₗ Algebra.linearMap R S) = LinearMap.id := by
    refine LinearMap.ext_ring ?_
    simp [grading, map_sub, map_smul, spinAction_splitEvenCentralIdempotent_one]
  rw [str_apply, map_mul, spinAction_vacuum, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
    LinearMap.trace_comp_comm', hid, LinearMap.trace_id, Module.finrank_self, Nat.cast_one]

/-- The vacuum projector is a product of `2n` vectors. -/
private theorem exists_prod_eq_vacuum :
    ∃ l : List V, l.length = 2 * n ∧ (l.map (ι q)).prod = vacuum := by
  suffices h : ∀ L : List (Fin n), ∃ l : List V, l.length = 2 * L.length ∧
      (l.map (ι q)).prod = (L.map fun i ↦ ι q (splitEvenDualBasis R n (.inl i)) *
        ι q (splitEvenDualBasis R n (.inr i))).prod by
    simpa [vacuum] using h (List.finRange n)
  intro L
  induction L with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons i L ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨splitEvenDualBasis R n (.inl i) :: splitEvenDualBasis R n (.inr i) :: l, ?_, ?_⟩
    · simp only [List.length_cons, hl]
      ring
    · simp only [List.map_cons, List.prod_cons, hp, mul_assoc]

/-! ### Invariance under orthogonal automorphisms -/

/-- The trace of the Fock action is invariant under the automorphism of an isometry. -/
private theorem trace_spinAction_equivOfIsometry (g : IsometryEquiv q q)
    (x : CliffordAlgebra q) :
    LinearMap.trace R S (ρ (equivOfIsometry g x)) = LinearMap.trace R S (ρ x) := by
  let ρe : CliffordAlgebra q ≃ₐ[R] Module.End R S := AlgEquiv.ofBijective ρ
    ⟨spinAction_injective_of_line_eq_bot _ (splitEvenPolarization_line R n),
      spinAction_surjective _⟩
  have h := AlgHom.trace_apply_end
    ((ρe.symm.trans ((equivOfIsometry g).trans ρe) : Module.End R S ≃ₐ[R] Module.End R S) :
      Module.End R S →ₐ[R] Module.End R S) (ρe x)
  rwa [AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    AlgEquiv.trans_apply] at h

/-- `str (g x) = (1 - 2 d) str x` for the Dickson invariant `d` of `g`. -/
private theorem str_equivOfIsometry [NeZero n]
    (g : QuadraticMap.orthogonalGroup (splitEvenForm R n)) (x : CliffordAlgebra q) :
    str (equivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g) x) =
      (1 - 2 * splitEvenDickson g) * str x := by
  have hz := congrArg Subtype.val (evenEquivOfIsometry_splitEvenCentralIdempotent g)
  rw [coe_evenEquivOfIsometry_apply, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul,
    Subalgebra.coe_sub, Subalgebra.coe_one] at hz
  set σ := equivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g)
  set d := splitEvenDickson g
  have hγ : σ grading = (1 - 2 * d) • grading := by
    rw [grading, map_sub, map_one, map_smul, hz]
    module
  have hu : (1 - 2 * d) * (1 - 2 * d) = 1 := by
    linear_combination 4 * (isIdempotentElem_splitEvenDickson g).eq
  have key : grading * σ x = (1 - 2 * d) • σ (grading * x) := by
    rw [map_mul, hγ, smul_mul_assoc, smul_smul, hu, one_smul]
  rw [str_apply, key, map_smul, map_smul, trace_spinAction_equivOfIsometry, ← str_apply,
    smul_eq_mul]

/-! ### The determinant -/

/-- **The determinant of an orthogonal automorphism of the split even form is `(-1)` to its
Dickson invariant**: `det g = 1 - 2 d(g)` for every orthogonal automorphism `g` of
`TauCeti.splitEvenForm R n`, `n ≥ 1`, over any commutative ring. -/
theorem det_eq_one_sub_two_mul_splitEvenDickson [NeZero n]
    (g : QuadraticMap.orthogonalGroup (splitEvenForm R n)) :
    LinearMap.det ((g : V ≃ₗ[R] V) : V →ₗ[R] V) = 1 - 2 * splitEvenDickson g := by
  obtain ⟨l, hl, hprod⟩ := exists_prod_eq_vacuum (R := R) (n := n)
  have h := str_prod_map_apply ((g : V ≃ₗ[R] V) : V →ₗ[R] V) hl
  have hσ : (l.map fun v ↦ ι q (((g : V ≃ₗ[R] V) : V →ₗ[R] V) v)) =
      (l.map (ι q)).map
        (equivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g)) := by
    rw [List.map_map]
    refine List.map_congr_left fun v _ ↦ ?_
    simp [QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv]
  rw [hσ, ← map_list_prod, str_equivOfIsometry, hprod, str_vacuum, mul_one, mul_one] at h
  exact h.symm

end TauCeti
