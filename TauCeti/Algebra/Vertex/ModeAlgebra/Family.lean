/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra
public import TauCeti.Algebra.Vertex.Subalgebra
public import TauCeti.RingTheory.Binomial
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Mode families of a vertex algebra

Let `A` be a formal vertex algebra over `R` with states `V`. This file defines the families of
modes `a[n]`, for `a` in `V` and integers `n`, with values in a topological `R`-algebra `S`, which
need not be commutative. They are linear in `a`, tend to zero as `n → ∞`, and satisfy

* the vacuum rule: `|0⟩[n] = 0` for `n ≠ -1` and `|0⟩[-1] = 1`,
* the **Borcherds identity**
  `∑ᵢ (m choose i) (a₍ₙ₊ᵢ₎ b)[m + r - i] =
    ∑ᵢ (-1)ⁱ (n choose i) (a[m + n - i] b[r + i] - (-1)ⁿ b[n + r - i] a[m + i])`,
  in which the sum on the left is finite and the sum on the right converges in `S`.

These are the relations between the coefficients of the fields `Y(a, z) = ∑ₙ a[n] z^(-n-1)` by which
a vertex algebra acts on its modules. For `n = 0` the Borcherds identity is the formula for the
commutators of modes, and for `m = 0` it expresses the modes of `a₍ₙ₎ b` through the modes of `a`
and `b`. In particular `(a₍₋₁₎ b)[r]` is a mode of the normally ordered product of the fields of `a`
and `b`.

The definition and its API follow `Derivation.ModeFamily`, the commutative case, where the
Borcherds identity is replaced by the rules for the derivation and for normally ordered products.

## Main definitions

* `TauCeti.FormalVertexAxioms.ModeFamily A S`: the mode families of `A` with values in `S`.
* `TauCeti.FormalVertexAxioms.ModeFamily.map`, `TauCeti.FormalVertexAxioms.ModeFamily.comp`: the
  image under a continuous homomorphism `S → S'`, and the restriction along a morphism of vertex
  algebras.

## Main results

* `TauCeti.FormalVertexAxioms.ModeFamily.mode_mul_mode_sub_mode_mul_mode`: the commutator formula.
* `TauCeti.FormalVertexAxioms.ModeFamily.hasSum_mode_ncoeff`: the modes of `a₍ₙ₎ b`.
* `TauCeti.FormalVertexAxioms.ModeFamily.hasSum_mode_ncoeff_neg_one`: the modes of the normally
  ordered product.
* `TauCeti.FormalVertexAxioms.ModeFamily.mode_translation`: the translation rule
  `(T a)[n] = -n a[n - 1]`.
* `TauCeti.FormalVertexAxioms.ModeFamily.mode_mem_of_mem_adjoin`,
  `TauCeti.FormalVertexAxioms.ModeFamily.ext_of_adjoin_eq_top`: the modes of all states are
  controlled by the modes of generators of the vertex algebra.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), Section 3.2.
* E. Frenkel and D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., Mathematical Surveys
  and Monographs 88 (2004), Chapter 4.
-/

public section

noncomputable section

open Filter Topology
open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms

variable {R V W S T : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] [Ring S] [Algebra R S] [TopologicalSpace S] [Ring T] [Algebra R T]
  [TopologicalSpace T]

/-- A **mode family** of a formal vertex algebra `A` with values in a topological `R`-algebra `S`:
elements `a[n]` of `S`, for states `a` and integers `n`, which satisfy the rules for the
coefficients of the fields `Y(a, z) = ∑ₙ a[n] z^(-n-1)` of a vertex algebra. The algebra `S` need
not be commutative. -/
@[ext]
structure ModeFamily (A : FormalVertexAxioms R V) (S : Type*) [Ring S] [Algebra R S]
    [TopologicalSpace S] where
  /-- The mode `a[n]`, as a linear function of `a`. -/
  mode (n : ℤ) : V →ₗ[R] S
  /-- The field of the vacuum is the constant `1`. -/
  mode_vacuum (n : ℤ) : mode n A.vacuum = if n = -1 then 1 else 0
  /-- The modes `a[n]` tend to zero as `n → ∞`. -/
  tendsto_mode_atTop (a : V) : Tendsto (fun n ↦ mode n a) atTop (𝓝 0)
  /-- The Borcherds identity. -/
  hasSum_borcherds (a b : V) (m n r : ℤ) :
    HasSum (fun i : ℕ ↦ ((-1 : ℤ) ^ i * Ring.choose n i) •
        (mode (m + n - i) a * mode (r + i) b -
          (n.negOnePow : ℤ) • (mode (n + r - i) b * mode (m + i) a)))
      (∑ᶠ i : ℕ, Ring.choose m i • mode (m + r - i) (((A.field a)[[n + i]]) b))

namespace ModeFamily

variable {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}

attribute [simp] mode_vacuum

/-- The Borcherds identity, with the finite sum written over any range beyond which the products
`a₍ₙ₊ᵢ₎ b` vanish. -/
theorem hasSum_borcherds_of_forall_eq_zero (Y : A.ModeFamily S) {a b : V} (m : ℤ) {n : ℤ} (r : ℤ)
    {N : ℕ} (hN : ∀ i : ℕ, N ≤ i → ((A.field a)[[n + i]]) b = 0) :
    HasSum (fun i : ℕ ↦ ((-1 : ℤ) ^ i * Ring.choose n i) •
        (Y.mode (m + n - i) a * Y.mode (r + i) b -
          (n.negOnePow : ℤ) • (Y.mode (n + r - i) b * Y.mode (m + i) a)))
      (∑ i ∈ Finset.range N, Ring.choose m i • Y.mode (m + r - i) (((A.field a)[[n + i]]) b)) := by
  rw [← finsum_eq_sum_range_of_forall_eq_zero (fun i hi ↦ by simp [hN i hi])]
  exact Y.hasSum_borcherds a b m n r

/-- **The modes of a product of states**: the Borcherds identity for `m = 0`. -/
theorem hasSum_mode_ncoeff (Y : A.ModeFamily S) (a b : V) (n r : ℤ) :
    HasSum (fun i : ℕ ↦ ((-1 : ℤ) ^ i * Ring.choose n i) •
        (Y.mode (n - i) a * Y.mode (r + i) b -
          (n.negOnePow : ℤ) • (Y.mode (n + r - i) b * Y.mode i a)))
      (Y.mode r (((A.field a)[[n]]) b)) := by
  have h := Y.hasSum_borcherds a b 0 n r
  rw [Ring.finsum_choose_zero_smul] at h
  simpa only [zero_add, Nat.cast_zero, sub_zero, add_zero] using h

/-- **The modes of the normally ordered product** `a₍₋₁₎ b`:
`(a₍₋₁₎ b)[r] = ∑_{j < 0} a[j] b[r - 1 - j] + ∑_{j ≥ 0} b[r - 1 - j] a[j]`, where the two sums are
combined into one. -/
theorem hasSum_mode_ncoeff_neg_one (Y : A.ModeFamily S) (a b : V) (r : ℤ) :
    HasSum (fun i : ℕ ↦ Y.mode (-1 - i) a * Y.mode (r + i) b + Y.mode (r - 1 - i) b * Y.mode i a)
      (Y.mode r (((A.field a)[[-1]]) b)) := by
  convert Y.hasSum_mode_ncoeff a b (-1) r using 2 with i
  rw [Ring.choose_neg_one, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
    show -1 + r - (i : ℤ) = r - 1 - i by ring]
  simp

section T2

variable [T2Space S]

/-- **The commutator formula** for modes: the Borcherds identity for `n = 0`. -/
theorem mode_mul_mode_sub_mode_mul_mode (Y : A.ModeFamily S) (a b : V) (m r : ℤ) :
    Y.mode m a * Y.mode r b - Y.mode r b * Y.mode m a =
      ∑ᶠ i : ℕ, Ring.choose m i • Y.mode (m + r - i) (((A.field a)[[(i : ℤ)]]) b) := by
  have h := Y.hasSum_borcherds a b m 0 r
  simp only [zero_add] at h
  refine HasSum.unique ?_ h
  convert hasSum_single 0 fun i hi ↦ ?_ using 1
  · simp
  · rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi), mul_zero, zero_smul]

/-- The translation rule `(T a)[n] = -n a[n - 1]`. -/
@[simp]
theorem mode_translation (Y : A.ModeFamily S) (a : V) (n : ℤ) :
    Y.mode n (A.translation a) = -(n • Y.mode (n - 1) a) := by
  have hc (i : ℕ) : (-1 : ℤ) ^ i * Ring.choose (-2 : ℤ) i = i + 1 := by
    simpa [add_comm 1 i] using Ring.neg_one_pow_mul_choose_neg_natCast_sub_one (R := ℤ) 1 i
  rw [A.translation_apply]
  have h := Y.hasSum_mode_ncoeff a A.vacuum (-2) n
  simp only [hc, mode_vacuum, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul] at h
  refine h.unique ?_
  -- At most one term of the sum is nonzero.
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -1 - k := ⟨(-1 - n).toNat, by omega⟩
    convert hasSum_single k fun i hi ↦ ?_ using 1
    · rw [ite_eq_left (by ring), ite_eq_right (by omega), smul_zero, sub_zero, ← neg_smul]
      congr 2 <;> ring_nf
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), smul_zero, sub_zero, smul_zero]
  · convert hasSum_zero using 2 with i
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), smul_zero, sub_zero, smul_zero]
    · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨(n - 1).toNat, by omega⟩
    convert hasSum_single k fun i hi ↦ ?_ using 1
    · rw [ite_eq_right (by omega), ite_eq_left (by ring), zero_sub, smul_neg]
      simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), smul_zero, sub_zero, smul_zero]

end T2

/-! ### Generators -/

/-- The states all of whose modes lie in a closed subalgebra `C`, as a vertex subalgebra. -/
private def modesMem (Y : A.ModeFamily S) {C : Subalgebra R S} (hC : IsClosed (C : Set S)) :
    A.VertexSubalgebra where
  carrier := {a | ∀ n, Y.mode n a ∈ C}
  add_mem' ha hb n := by
    rw [map_add]
    exact add_mem (ha n) (hb n)
  zero_mem' n := by simp
  smul_mem' r a ha n := by
    rw [map_smul]
    exact C.smul_mem (ha n) r
  vacuum_mem' n := by
    rw [mode_vacuum]
    split_ifs
    exacts [C.one_mem, C.zero_mem]
  ncoeff_field_apply_mem' n ha hb r :=
    hC.mem_of_tendsto (Y.hasSum_mode_ncoeff _ _ n r) <| .of_forall fun _ ↦ sum_mem fun _ _ ↦
      zsmul_mem (sub_mem (mul_mem (ha _) (hb _)) (zsmul_mem (mul_mem (hb _) (ha _)) _)) _

/-- A closed subalgebra which contains the modes of a set of states contains the modes of all states
of the vertex subalgebra generated by this set. -/
theorem mode_mem_of_mem_adjoin (Y : A.ModeFamily S) {C : Subalgebra R S}
    (hC : IsClosed (C : Set S)) {s : Set V} (hs : ∀ a ∈ s, ∀ n, Y.mode n a ∈ C) {a : V}
    (ha : a ∈ VertexSubalgebra.adjoin A s) (n : ℤ) : Y.mode n a ∈ C :=
  VertexSubalgebra.adjoin_le (S := Y.modesMem hC) hs ha n

/-- The states at which two mode families with values in a Hausdorff algebra agree, as a vertex
subalgebra. -/
private def eqLocus [T2Space S] (Y Z : A.ModeFamily S) : A.VertexSubalgebra where
  carrier := {a | ∀ n, Y.mode n a = Z.mode n a}
  add_mem' ha hb n := by rw [map_add, map_add, ha n, hb n]
  zero_mem' n := by simp
  smul_mem' r a ha n := by rw [map_smul, map_smul, ha n]
  vacuum_mem' n := by rw [mode_vacuum, mode_vacuum]
  ncoeff_field_apply_mem' {a b} n ha hb r :=
    (Y.hasSum_mode_ncoeff a b n r).unique <| by
      simpa only [ha _, hb _] using Z.hasSum_mode_ncoeff a b n r

/-- Two mode families with values in a Hausdorff algebra which agree on a set of states agree on the
vertex subalgebra generated by this set. -/
theorem mode_eq_of_mem_adjoin [T2Space S] {Y Z : A.ModeFamily S} {s : Set V}
    (h : ∀ a ∈ s, ∀ n, Y.mode n a = Z.mode n a) {a : V} (ha : a ∈ VertexSubalgebra.adjoin A s)
    (n : ℤ) : Y.mode n a = Z.mode n a :=
  VertexSubalgebra.adjoin_le (S := eqLocus Y Z) h ha n

/-- Two mode families with values in a Hausdorff algebra are equal if they agree on states which
generate the vertex algebra. -/
theorem ext_of_adjoin_eq_top [T2Space S] {Y Z : A.ModeFamily S} {s : Set V}
    (hs : VertexSubalgebra.adjoin A s = ⊤) (h : ∀ a ∈ s, ∀ n, Y.mode n a = Z.mode n a) : Y = Z := by
  ext n a
  exact mode_eq_of_mem_adjoin h (hs ▸ VertexSubalgebra.mem_top a) n

/-! ### Functoriality -/

/-- The image of a mode family under a continuous homomorphism. -/
def map (φ : S →A[R] T) (Y : A.ModeFamily S) : A.ModeFamily T where
  mode n := φ.toLinearMap ∘ₗ Y.mode n
  mode_vacuum n := by simp [apply_ite φ]
  tendsto_mode_atTop a := by
    simpa [Function.comp_def] using (φ.continuous.tendsto 0).comp (Y.tendsto_mode_atTop a)
  hasSum_borcherds a b m n r := by
    obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_add_apply_eq_zero b n
    rw [finsum_eq_sum_range_of_forall_eq_zero (fun i hi ↦ by simp [hN i hi])]
    simpa [Function.comp_def] using
      (Y.hasSum_borcherds_of_forall_eq_zero m r hN).map φ φ.continuous

@[simp]
theorem map_mode (φ : S →A[R] T) (Y : A.ModeFamily S) (n : ℤ) (a : V) :
    (Y.map φ).mode n a = φ (Y.mode n a) :=
  (rfl)

@[simp]
theorem map_id (Y : A.ModeFamily S) : Y.map (.id R S) = Y := by
  ext; simp

@[simp]
theorem map_map {U : Type*} [Ring U] [Algebra R U] [TopologicalSpace U] (χ : T →A[R] U)
    (φ : S →A[R] T) (Y : A.ModeFamily S) : (Y.map φ).map χ = Y.map (χ.comp φ) := by
  ext; simp

/-- The restriction of a mode family along a morphism of formal vertex algebras. -/
def comp (Y : B.ModeFamily S) (f : A.Hom B) : A.ModeFamily S where
  mode n := Y.mode n ∘ₗ f.toLinearMap
  mode_vacuum n := by simp
  tendsto_mode_atTop a := by simpa using Y.tendsto_mode_atTop (f a)
  hasSum_borcherds a b m n r := by simpa using Y.hasSum_borcherds (f a) (f b) m n r

@[simp]
theorem comp_mode (Y : B.ModeFamily S) (f : A.Hom B) (n : ℤ) (a : V) :
    (Y.comp f).mode n a = Y.mode n (f a) :=
  (rfl)

@[simp]
theorem comp_id (Y : A.ModeFamily S) : Y.comp (Hom.id A) = Y := by
  ext; simp

@[simp]
theorem comp_comp {U : Type*} [AddCommGroup U] [Module R U] {C : FormalVertexAxioms R U}
    (Y : C.ModeFamily S) (g : B.Hom C) (f : A.Hom B) : (Y.comp g).comp f = Y.comp (g.comp f) := by
  ext; simp

/-- Restriction commutes with the image under a continuous homomorphism. -/
theorem comp_map (φ : S →A[R] T) (Y : B.ModeFamily S) (f : A.Hom B) :
    (Y.map φ).comp f = (Y.comp f).map φ := by
  ext; simp

end ModeFamily

end TauCeti.FormalVertexAxioms
