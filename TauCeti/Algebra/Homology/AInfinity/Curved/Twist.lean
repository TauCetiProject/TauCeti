/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.MaurerCartan.Twist
public import TauCeti.Algebra.Homology.AInfinity.Curved.Bar
public import TauCeti.Algebra.Homology.AInfinity.Curved.DG
public import TauCeti.Algebra.Homology.Curved.Algebra.ConnectionChange.Basic

/-!
# Deforming a curved `A∞` algebra by an element of degree one

Let `𝒜` be a curved `A∞` algebra and `b` an element of degree one. The **deformed** operations
insert copies of `b` in all possible ways: on the coaugmented bar construction, the deformed
Taylor map is

`D^b (x₁ ⋯ xₙ) = ∑_{k₀, …, kₙ} D (b^{k₀} x₁ b^{k₁} ⋯ xₙ b^{kₙ})`,

where `D` is the Taylor map of `𝒜`, the curvature included, and `n = 0` is allowed. Since `b` has
degree one, its suspension has degree zero, so no Koszul signs arise in this suspended formula.
On the empty word it is the sum `∑ₖ D(b^k)`, so the deformed curvature is

`m₀^b = ∑_{n ≥ 0} (-1)^{n(n-1)/2} mₙ(b, …, b) = m₀ + m₁(b) - m₂(b, b) - m₃(b, b, b) + ⋯`

(`TauCeti.CurvedAInfinityAlgebra.curvature_twist`). Unlike the uncurved twist
`TauCeti.AInfinityAlgebra.twist` by a Maurer--Cartan element, no equation is imposed on `b`: the
deformed operations always satisfy the curved Stasheff identities, and the deformed curvature
measures the failure of `b` to be a Maurer--Cartan element. In the filtered setting, an element of
positive energy with `m₀^b = 0` is what Fukaya--Oh--Ohta--Ono call a bounding cochain; the deformed
algebra then has zero curvature.

On a bare graded module the sum over `k₀, …, kₙ` is infinite, so this file works in the
arity-nilpotent regime, as `TauCeti/Algebra/Homology/AInfinity/Algebra/MaurerCartan/Twist.lean`
does in the uncurved case. An **insertion bound** for `b` is a number `T` such that, for every
`t ≥ T`, the Taylor map vanishes on the sum of the insertions of `t` copies of `b` into any word
(`TauCeti.CurvedAInfinityAlgebra.IsInsertionBound`). Then the deformed Taylor map is the finite
sum of the terms with fewer than `T` insertions. Every curved algebra whose operations vanish above
some arity, in particular every curved differential graded algebra, admits an insertion bound for
every element (`TauCeti.CurvedAInfinityAlgebra.isInsertionBound_of_m_eq_zero`). The complete
filtered setting, where the sum converges without being finite, is the one of
`TauCeti.deformedOperation`; this file does not treat it.

The proof does not expand the curved Stasheff identities. Writing `Insₜ` for the insertion of `t`
copies of `b` into tensor words, the coderivation `Eᵥ` with Taylor map `D ∘ Insᵥ`, constant
coefficient included, satisfies `D̂ ∘ Insₜ = ∑_{u + v = t} Insᵤ ∘ Eᵥ`, where `D̂` is the bar
coderivation (`TauCeti.TensorWords.IsGradedCoderivation.comp_insertions`). The deformed bar
coderivation is `∑ᵥ Eᵥ`, so the deformed Taylor map after the deformed bar coderivation is
`∑ₜ D ∘ D̂ ∘ Insₜ`, which vanishes because `D̂` squares to zero. In the uncurved case the constant
coefficients of the `Eᵥ` add up to the Maurer--Cartan sum, which has to vanish there; here they add
up to the deformed curvature, which is kept.

For an uncurved `A∞` algebra and a Maurer--Cartan element the construction is the uncurved twist
(`TauCeti.AInfinityAlgebra.toCurvedAInfinityAlgebra_twist`). For a curved differential graded
algebra `(A, d, w)` the deformed differential is `d x - b x + (-1)^|x| x b`, the product is
unchanged and the deformed curvature is `w + d b - b b`: the deformation by `b` is the change of
connection by `-b` (`TauCeti.IsCurvedDGAlgebra.twist_toCurvedAInfinityAlgebra`).

## Main definitions

* `TauCeti.CurvedAInfinityAlgebra.insertionTaylor`: the Taylor map after inserting `t` copies of
  `b`.
* `TauCeti.CurvedAInfinityAlgebra.IsInsertionBound`: the Taylor map vanishes after `t` insertions
  for every `t ≥ T`.
* `TauCeti.CurvedAInfinityAlgebra.twistTaylor`: the deformed Taylor map.
* `TauCeti.CurvedAInfinityAlgebra.twist`: the curved `A∞` algebra deformed by an element of degree
  one.

## Main results

* `TauCeti.CurvedAInfinityAlgebra.gradedCoderiv_twistTaylor_comp_self`: the deformed bar
  coderivation squares to zero.
* `TauCeti.CurvedAInfinityAlgebra.twist_taylor` and `TauCeti.CurvedAInfinityAlgebra.twist_m_apply`:
  the Taylor map and the operations of the deformed algebra.
* `TauCeti.CurvedAInfinityAlgebra.curvature_twist`: the deformed curvature is
  `∑ₙ (-1)^{n(n-1)/2} mₙ(b, …, b)`.
* `TauCeti.CurvedAInfinityAlgebra.twist_zero`: deforming by zero gives back the algebra.
* `TauCeti.CurvedAInfinityAlgebra.isInsertionBound_of_m_eq_zero`: insertion bounds for algebras of
  bounded arity.
* `TauCeti.CurvedAInfinityAlgebra.twist_m_eq_zero_of_m_eq_zero` and
  `TauCeti.CurvedAInfinityAlgebra.twist_m_of_m_eq_zero`: deformation preserves bounded arity, and
  leaves the operation of top arity unchanged.
* `TauCeti.AInfinityAlgebra.toCurvedAInfinityAlgebra_twist`: for a Maurer--Cartan element of an
  uncurved algebra, the deformation is the uncurved twist.
* `TauCeti.IsCurvedDGAlgebra.curvature_twist_toCurvedAInfinityAlgebra` and
  `TauCeti.IsCurvedDGAlgebra.differential_twist_toCurvedAInfinityAlgebra` and
  `TauCeti.IsCurvedDGAlgebra.twist_toCurvedAInfinityAlgebra`: for a curved differential graded
  algebra, the deformed curvature is `w + d b - b b`, the deformed differential is the change of
  connection by `-b`, and so is the whole deformation.

## References

* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Lagrangian intersection Floer theory: anomaly and
  obstruction, Part I*, AMS/IP Studies in Advanced Mathematics 46.1, 2009, Chapter 3, for the
  deformation of a filtered `A∞` algebra by an element `b` and its curvature `m₀^b`.
* E. Getzler and J. D. S. Jones, *A-infinity algebras and the cyclic bar complex*, Sections 1--2.
-/

public section

open scoped TensorProduct

universe uR uA

namespace TauCeti

namespace CurvedAInfinityAlgebra

open TensorWords

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]
  (𝒜 : CurvedAInfinityAlgebra R A)

/-! ### The insertion Taylor maps -/

/-- The suspended Taylor map of `𝒜` after inserting `t` copies of `b`, on all tensor words:
`x₁ ⋯ xₙ ↦ ∑_{k₀ + ⋯ + kₙ = t} D (b^{k₀} x₁ b^{k₁} ⋯ xₙ b^{kₙ})`. On the empty word it is the
Taylor map on the word `b ⋯ b` of length `t`. -/
noncomputable def insertionTaylor (b : A) (t : ℕ) : TensorWords R A →ₗ[R] A :=
  𝒜.taylor ∘ₗ insertions R b t

theorem insertionTaylor_apply (b : A) (t : ℕ) (w : TensorWords R A) :
    𝒜.insertionTaylor b t w = 𝒜.taylor (insertions R b t w) :=
  (rfl)

/-- Inserting no copies of `b` gives back the Taylor map. -/
@[simp]
theorem insertionTaylor_zero (b : A) : 𝒜.insertionTaylor b 0 = 𝒜.taylor := by
  rw [insertionTaylor, insertions_zero, LinearMap.comp_id]

/-- On the empty word, the Taylor map after inserting `t` copies of `b` is the Taylor map on the
word `b ⋯ b` of length `t`. -/
@[simp]
theorem insertionTaylor_apply_one (b : A) (t : ℕ) :
    𝒜.insertionTaylor b t 1 = 𝒜.taylor (of R A t (PiTensorProduct.tprod R fun _ ↦ b)) := by
  rw [insertionTaylor_apply, insertions_apply_one, cons_pow_apply_one_eq_of]

/-- An **insertion bound** for `b`: for every `t ≥ T`, the Taylor map vanishes on the sum of all
the insertions of `t` copies of `b` into any word, the empty word included, that is
`𝒜.insertionTaylor b t = 0`. This makes the deformed operations, and the deformed curvature,
finite sums. -/
def IsInsertionBound (b : A) (T : ℕ) : Prop :=
  ∀ t, T ≤ t → 𝒜.insertionTaylor b t = 0

theorem isInsertionBound_iff (b : A) (T : ℕ) :
    𝒜.IsInsertionBound b T ↔ ∀ t, T ≤ t → 𝒜.insertionTaylor b t = 0 :=
  Iff.rfl

/-- The **deformed Taylor map**: the suspended Taylor map with fewer than `T` copies of `b`
inserted in all possible ways, on all tensor words. -/
noncomputable def twistTaylor (b : A) (T : ℕ) : TensorWords R A →ₗ[R] A :=
  ∑ t ∈ Finset.range T, 𝒜.insertionTaylor b t

theorem twistTaylor_apply (b : A) (T : ℕ) (w : TensorWords R A) :
    𝒜.twistTaylor b T w = ∑ t ∈ Finset.range T, 𝒜.insertionTaylor b t w := by
  rw [twistTaylor, LinearMap.sum_apply]

variable {𝒜}

/-- A larger number is an insertion bound too. -/
theorem IsInsertionBound.mono {b : A} {T T' : ℕ} (hT : 𝒜.IsInsertionBound b T) (h : T ≤ T') :
    𝒜.IsInsertionBound b T' :=
  fun t ht ↦ hT t (h.trans ht)

/-- The deformed Taylor map does not depend on the insertion bound: the sum with cutoff an
insertion bound `T` equals the sum with any larger cutoff `T'`. -/
theorem IsInsertionBound.twistTaylor_eq {b : A} {T T' : ℕ} (hT : 𝒜.IsInsertionBound b T)
    (hTT' : T ≤ T') : 𝒜.twistTaylor b T' = 𝒜.twistTaylor b T :=
  Finset.eventually_constant_sum (fun t ht ↦ hT t ht) hTT'

/-- The deformed Taylor map has degree one for the suspended grading. -/
theorem isHomogeneous_twistTaylor {b : A} (hb : b ∈ 𝒜.grading.piece 1) (T : ℕ) :
    LinearMap.IsHomogeneous (𝒜.twistTaylor b T) (gradedPiece (𝒜.grading.shift 1))
      (𝒜.grading.shift 1).piece 1 := by
  rw [LinearMap.isHomogeneous_def]
  intro D w hw
  rw [twistTaylor_apply]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  have h := insertions_mem_gradedPiece
    (by rwa [InternalGrading.shift_piece, zero_add] : b ∈ (𝒜.grading.shift 1).piece 0) t hw
  rw [mul_zero, add_zero] at h
  exact 𝒜.isHomogeneous_taylor.map_mem h

/-! ### Algebras of bounded arity -/

variable (𝒜) in
/-- Inserting `t` copies of `b` into a word of length `n` gives words of length `n + t`, which the
Taylor map kills when the operation of that arity vanishes. -/
theorem insertionTaylor_of_eq_zero_of_m_eq_zero (b : A) {n t : ℕ} (h : 𝒜.m (n + t) = 0)
    (z : TensorPower R n A) : 𝒜.insertionTaylor b t (of R A n z) = 0 := by
  obtain ⟨y, hy⟩ := insertions_mem_range_of b t ⟨z, rfl⟩
  rw [insertionTaylor_apply, ← hy, 𝒜.taylor_of_eq_zero_of_m_eq_zero h]

variable (𝒜) in
/-- **Algebras of bounded arity admit insertion bounds.** If the operations of `𝒜` vanish above
arity `N`, then `N + 1` is an insertion bound for every element. This covers curved differential
graded algebras, with `N = 2`. -/
theorem isInsertionBound_of_m_eq_zero {N : ℕ} (hN : ∀ n, N < n → 𝒜.m n = 0) (b : A) :
    𝒜.IsInsertionBound b (N + 1) := fun t ht ↦
  linearMap_ext R A fun n x ↦ by
    rw [LinearMap.zero_apply]
    exact 𝒜.insertionTaylor_of_eq_zero_of_m_eq_zero b (hN (n + t) (by omega)) _

/-! ### The bar equation -/

/-- **The deformed bar coderivation squares to zero**: for an element `b` of degree one with an
insertion bound, the graded coderivation of the coaugmented tensor coalgebra whose Taylor map is
the deformed Taylor map, constant coefficient included, squares to zero. -/
theorem gradedCoderiv_twistTaylor_comp_self {b : A} (hb : b ∈ 𝒜.grading.piece 1) {T : ℕ}
    (hT : 𝒜.IsInsertionBound b T) :
    gradedCoderiv (𝒜.grading.shift 1) (𝒜.twistTaylor b T) 1 ∘ₗ
      gradedCoderiv (𝒜.grading.shift 1) (𝒜.twistTaylor b T) 1 = 0 := by
  -- The insertion coderivations: their Taylor maps insert `v` copies of `b`.
  set E : ℕ → TensorWords R A →ₗ[R] TensorWords R A :=
    fun v ↦ gradedCoderiv (𝒜.grading.shift 1) (𝒜.insertionTaylor b v) 1 with hEdef
  have hb₀ : (𝒜.grading.shift 1).koszulTwist 1 b = b :=
    (𝒜.grading.shift 1).koszulTwist_apply_of_mem_zero
      (by rwa [InternalGrading.shift_piece, zero_add]) 1
  -- The bar coderivation passes through the insertions.
  have key := 𝒜.isGradedCoderivation_barDifferential.comp_insertions hb₀
    (fun v ↦ isGradedCoderivation_gradedCoderiv _ (𝒜.insertionTaylor b v) 1) fun v w ↦ by
      rw [letter_reducedProjection_gradedCoderiv,
        letter_reducedProjection_barDifferential_eq_taylor, insertionTaylor_apply]
  -- The deformed bar coderivation is the sum of the insertion coderivations.
  have hcod : gradedCoderiv (𝒜.grading.shift 1) (𝒜.twistTaylor b T) 1 =
      ∑ v ∈ Finset.range T, E v := by
    rw [twistTaylor, gradedCoderiv_sum]
  -- It is the curved bar coderivation of operations of degree `2 - n`, so it is odd, and its
  -- square vanishes once the letter component of the square does.
  have hm := AInfinity.isHomogeneous_curvedDesuspension (isHomogeneous_twistTaylor hb T)
  rw [← AInfinity.curvedBarDifferential_curvedDesuspension]
  refine ((AInfinity.isGradedCoderivation_curvedBarDifferential _ _).comp_self_eq_zero_iff
    (LinearMap.ext fun w ↦ by
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        AInfinity.map_koszulTwist_curvedBarDifferential hm, add_neg_cancel,
        LinearMap.zero_apply])).2
    fun w ↦ ?_
  rw [AInfinity.curvedBarDifferential_curvedDesuspension, letter_reducedProjection_gradedCoderiv,
    twistTaylor_apply, hcod]
  set g : ℕ → ℕ → A := fun u v ↦ 𝒜.insertionTaylor b u (E v w) with hg
  have hgu (u v : ℕ) (hu : T ≤ u) : g u v = 0 := by rw [hg]; simp [hT u hu]
  have hgv (u v : ℕ) (hv : T ≤ v) : g u v = 0 := by
    rw [hg]; simp [hEdef, hT v hv, gradedCoderiv_zero_left]
  -- Reorganise the double sum by the total number of inserted letters.
  simp only [LinearMap.sum_apply, map_sum]
  rw [Finset.Nat.sum_range_sum_range_eq_sum_range_sum_antidiagonal (g := g) hgu hgv]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk := LinearMap.congr_fun (key k) w
  simp only [LinearMap.comp_apply, LinearMap.sum_apply] at hk
  simp only [hg, hEdef, insertionTaylor_apply, ← map_sum]
  rw [← hk, taylor_barDifferential]

/-! ### The deformed algebra -/

variable (𝒜) in
/-- **The curved `A∞` algebra deformed by an element `b` of degree one** with insertion bound `T`:
the same graded module, with the deformed Taylor map
`D^b (x₁ ⋯ xₙ) = ∑ D (b^{k₀} x₁ b^{k₁} ⋯ xₙ b^{kₙ})`, the empty word included. -/
noncomputable def twist (b : A) (hb : b ∈ 𝒜.grading.piece 1) (T : ℕ)
    (hT : 𝒜.IsInsertionBound b T) : CurvedAInfinityAlgebra R A :=
  ofTaylor 𝒜.grading (𝒜.twistTaylor b T) (isHomogeneous_twistTaylor hb T)
    (gradedCoderiv_twistTaylor_comp_self hb hT)

@[simp]
theorem twist_grading (b : A) (hb : b ∈ 𝒜.grading.piece 1) (T : ℕ)
    (hT : 𝒜.IsInsertionBound b T) : (𝒜.twist b hb T hT).grading = 𝒜.grading :=
  ofTaylor_grading ..

/-- The Taylor map of the deformed algebra is the deformed Taylor map. -/
@[simp]
theorem twist_taylor (b : A) (hb : b ∈ 𝒜.grading.piece 1) (T : ℕ)
    (hT : 𝒜.IsInsertionBound b T) : (𝒜.twist b hb T hT).taylor = 𝒜.twistTaylor b T :=
  taylor_ofTaylor ..

/-- In positive arity, the deformed operation evaluates the deformed Taylor map on the word of
Koszul-twisted letters. -/
theorem twist_m_apply (b : A) (hb : b ∈ 𝒜.grading.piece 1) (T : ℕ) (hT : 𝒜.IsInsertionBound b T)
    {n : ℕ} (hn : 0 < n) (x : Fin n → A) :
    (𝒜.twist b hb T hT).m n x = 𝒜.twistTaylor b T (of R A n
      (PiTensorProduct.tprod R fun i ↦ 𝒜.grading.koszulTwist ((n : ℤ) - 1 - i) (x i))) := by
  rw [m_apply_eq_taylor_of_tprod_koszulTwist _ hn, twist_taylor, twist_grading]

/-- The deformed algebra does not depend on the insertion bound. -/
theorem twist_eq_twist (b : A) (hb : b ∈ 𝒜.grading.piece 1) {T T' : ℕ}
    (hT : 𝒜.IsInsertionBound b T) (hT' : 𝒜.IsInsertionBound b T') :
    𝒜.twist b hb T' hT' = 𝒜.twist b hb T hT := by
  refine ext_of_taylor (by simp) ?_
  rw [twist_taylor, twist_taylor, ← hT'.twistTaylor_eq (le_max_right T T'),
    hT.twistTaylor_eq (le_max_left T T')]

/-- Deforming by zero gives back the algebra. -/
@[simp]
theorem twist_zero {T : ℕ} (hT : 𝒜.IsInsertionBound 0 T) :
    𝒜.twist 0 (zero_mem _) T hT = 𝒜 := by
  have h : 𝒜.twistTaylor 0 T = 𝒜.taylor := by
    rw [← hT.twistTaylor_eq (Nat.le_succ T), twistTaylor, Finset.sum_range_succ']
    simp [insertionTaylor, zero_insertions]
  exact ext_of_taylor (twist_grading ..) (by rw [twist_taylor, h])

/-! ### Deformations of algebras of bounded arity -/

variable (𝒜) in
/-- If the operations vanish above arity `N`, then on the words of length `N` the deformed Taylor
map is the Taylor map: every insertion lengthens the word beyond `N`. -/
theorem twistTaylor_of_of_m_eq_zero {N : ℕ} (hN : ∀ n, N < n → 𝒜.m n = 0) {b : A} {T : ℕ}
    (hT : 𝒜.IsInsertionBound b T) (z : TensorPower R N A) :
    𝒜.twistTaylor b T (of R A N z) = 𝒜.taylor (of R A N z) := by
  rw [← hT.twistTaylor_eq (Nat.le_succ T), twistTaylor_apply, Finset.sum_range_succ',
    Finset.sum_eq_zero fun t _ ↦ 𝒜.insertionTaylor_of_eq_zero_of_m_eq_zero b (hN _ (by omega)) z,
    zero_add, insertionTaylor_zero]

variable (𝒜) in
/-- **Deformation preserves bounded arity**: if the operations of `𝒜` vanish above arity `N`, so
do the deformed operations. -/
theorem twist_m_eq_zero_of_m_eq_zero {N : ℕ} (hN : ∀ n, N < n → 𝒜.m n = 0) (b : A)
    (hb : b ∈ 𝒜.grading.piece 1) (T : ℕ) (hT : 𝒜.IsInsertionBound b T) {n : ℕ} (hn : N < n) :
    (𝒜.twist b hb T hT).m n = 0 := by
  ext x
  rw [twist_m_apply b hb T hT (by omega : 0 < n), twistTaylor_apply, _root_.zero_apply]
  exact Finset.sum_eq_zero fun t _ ↦
    𝒜.insertionTaylor_of_eq_zero_of_m_eq_zero b (hN _ (by omega)) _

variable (𝒜) in
/-- If the operations of `𝒜` vanish above arity `N`, the deformed operation of arity `N` is the
original one. -/
theorem twist_m_of_m_eq_zero {N : ℕ} (hN : ∀ n, N < n → 𝒜.m n = 0) (b : A)
    (hb : b ∈ 𝒜.grading.piece 1) (T : ℕ) (hT : 𝒜.IsInsertionBound b T) :
    (𝒜.twist b hb T hT).m N = 𝒜.m N := by
  ext x
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · rw [m_zero_apply, m_zero_apply, ← taylor_one, ← taylor_one, twist_taylor, one_eq_of_zero,
      𝒜.twistTaylor_of_of_m_eq_zero hN hT]
  · rw [twist_m_apply b hb T hT hpos, 𝒜.twistTaylor_of_of_m_eq_zero hN hT,
      ← m_apply_eq_taylor_of_tprod_koszulTwist _ hpos]

/-! ### The deformed curvature -/

variable (𝒜) in
/-- On `n` copies of an element of degree one, the Taylor map is the operation of arity `n` with
the Maurer--Cartan sign `(-1)^{n(n-1)/2}`, the Koszul sign of `s^{⊗n}` on letters of degree one;
for `n = 0` it is the curvature. -/
theorem taylor_of_tprod_const {b : A} (hb : b ∈ 𝒜.grading.piece 1) (n : ℕ) :
    𝒜.taylor (of R A n (PiTensorProduct.tprod R fun _ ↦ b)) =
      negOnePowCast R (n.choose 2) • 𝒜.m n fun _ ↦ b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [← cons_pow_apply_one_eq_of, pow_zero, one_apply_eq_self, taylor_one, m_zero_apply,
      Nat.choose_zero_succ, Nat.cast_zero, negOnePowCast_zero, one_smul]
  have h := (AInfinity.isSuspension_def _ _ _).1
    (AInfinity.isSuspension_suspensionTaylor 𝒜.grading 𝒜.m) n hn (fun _ ↦ 1) (fun _ ↦ b)
    (fun _ _ ↦ hb)
  rw [MultilinearMap.evalNat_suspend, MultilinearMap.suspExp_const, mul_one,
    MultilinearMap.evalNat_def] at h
  rw [taylor_apply, reducedProjection_of_of_pos R A hn, counit_of_of_ne_zero R A hn.ne',
    zero_smul, add_zero, h]

/-- **The deformed curvature** is `m₀^b = ∑_{n < T} (-1)^{n(n-1)/2} mₙ(b, …, b)`, the curvature
`m₀` included as the term `n = 0`. -/
theorem curvature_twist (b : A) (hb : b ∈ 𝒜.grading.piece 1) (T : ℕ)
    (hT : 𝒜.IsInsertionBound b T) :
    (𝒜.twist b hb T hT).curvature =
      ∑ n ∈ Finset.range T, negOnePowCast R (n.choose 2) • 𝒜.m n fun _ ↦ b := by
  rw [← taylor_one, twist_taylor, twistTaylor_apply]
  simp only [insertionTaylor_apply_one, 𝒜.taylor_of_tprod_const hb]

end CurvedAInfinityAlgebra

/-! ### Comparison with the uncurved twist -/

namespace AInfinityAlgebra

open TensorWords

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]
  (𝒜 : AInfinityAlgebra R A)

/-- The Taylor map of an uncurved `A∞` algebra regarded as a curved one is its suspended Taylor
map on the words of positive length, and zero on the empty word. -/
@[simp]
theorem taylor_toCurvedAInfinityAlgebra :
    𝒜.toCurvedAInfinityAlgebra.taylor = 𝒜.taylor ∘ₗ reducedProjection R A := by
  refine LinearMap.ext fun w ↦ ?_
  rw [CurvedAInfinityAlgebra.taylor_apply, curvature_toCurvedAInfinityAlgebra, smul_zero, add_zero,
    toCurvedAInfinityAlgebra_grading, toCurvedAInfinityAlgebra_m,
    (AInfinity.isSuspension_suspensionTaylor _ _).taylor_eq 𝒜.taylor_isSuspension,
    LinearMap.comp_apply]

/-- The insertion Taylor maps of an uncurved `A∞` algebra regarded as a curved one are its
insertion Taylor maps. -/
@[simp]
theorem insertionTaylor_toCurvedAInfinityAlgebra (α : A) (t : ℕ) :
    𝒜.toCurvedAInfinityAlgebra.insertionTaylor α t = 𝒜.insertionTaylor α t :=
  LinearMap.ext fun w ↦ by
    rw [CurvedAInfinityAlgebra.insertionTaylor_apply, taylor_toCurvedAInfinityAlgebra,
      insertionTaylor_apply, LinearMap.comp_apply]

/-- The insertion bounds of an element of an uncurved `A∞` algebra are those for it as a curved
one. -/
@[simp]
theorem isInsertionBound_toCurvedAInfinityAlgebra_iff (α : A) (T : ℕ) :
    𝒜.toCurvedAInfinityAlgebra.IsInsertionBound α T ↔ 𝒜.IsInsertionBound α T := by
  simp [CurvedAInfinityAlgebra.isInsertionBound_iff, isInsertionBound_iff]

/-- **The deformation of an uncurved `A∞` algebra by a Maurer--Cartan element is its twist**: the
deformed curvature vanishes, and the deformed operations are the twisted ones. -/
theorem toCurvedAInfinityAlgebra_twist {α : A} (hα : 𝒜.IsMaurerCartan α) {T : ℕ}
    (hT : 𝒜.IsInsertionBound α T) (hα' : α ∈ 𝒜.toCurvedAInfinityAlgebra.grading.piece 1)
    (hT' : 𝒜.toCurvedAInfinityAlgebra.IsInsertionBound α T) :
    𝒜.toCurvedAInfinityAlgebra.twist α hα' T hT' =
      (𝒜.twist α hα T hT).toCurvedAInfinityAlgebra := by
  refine CurvedAInfinityAlgebra.ext_of_taylor (by simp) ?_
  rw [CurvedAInfinityAlgebra.twist_taylor, taylor_toCurvedAInfinityAlgebra, twist_taylor]
  -- On the empty word the deformed Taylor map is the Maurer--Cartan sum, which vanishes.
  have h1 : 𝒜.toCurvedAInfinityAlgebra.twistTaylor α T 1 = 0 := by
    rw [CurvedAInfinityAlgebra.twistTaylor_apply]
    simp only [insertionTaylor_toCurvedAInfinityAlgebra]
    exact hT.sum_insertionTaylor_one hα
  refine LinearMap.ext fun w ↦ ?_
  conv_lhs => rw [← reducedInclusion_reducedProjection_add_algebraMap_counit R A w]
  rw [map_add, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero, add_zero,
    LinearMap.comp_apply, CurvedAInfinityAlgebra.twistTaylor_apply, twistTaylor_apply]
  simp only [insertionTaylor_toCurvedAInfinityAlgebra]

end AInfinityAlgebra

/-! ### Curved differential graded algebras -/

namespace IsCurvedDGAlgebra

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}

open TensorWords CurvedAInfinityAlgebra

/-- In a curved differential graded algebra, the Taylor map vanishes once three copies of any
element are inserted. -/
theorem isInsertionBound_toCurvedAInfinityAlgebra (h : IsCurvedDGAlgebra 𝒜 d w) (b : A) :
    h.toCurvedAInfinityAlgebra.IsInsertionBound b 3 :=
  h.toCurvedAInfinityAlgebra.isInsertionBound_of_m_eq_zero (N := 2)
    (fun _ hn ↦ h.toCurvedAInfinityAlgebra_m_of_three_le hn) b

/-- **The deformed curvature of a curved differential graded algebra** is `w + d b - b b`. -/
theorem curvature_twist_toCurvedAInfinityAlgebra (h : IsCurvedDGAlgebra 𝒜 d w) {b : A}
    (hb : b ∈ h.toCurvedAInfinityAlgebra.grading.piece 1) :
    (h.toCurvedAInfinityAlgebra.twist b hb 3
        (h.isInsertionBound_toCurvedAInfinityAlgebra b)).curvature = w + d b - b * b := by
  rw [curvature_twist]
  simp [Finset.sum_range_succ, sub_eq_add_neg]

/-- The deformed differential of a curved differential graded algebra on a homogeneous element of
degree `p` is `d x - b x + (-1)^p x b`. -/
private theorem twist_m_one_apply_of_mem (h : IsCurvedDGAlgebra 𝒜 d w) {b : A}
    (hb : b ∈ h.toCurvedAInfinityAlgebra.grading.piece 1) {p : ℤ} {x : A} (hx : x ∈ 𝒜 p) :
    (h.toCurvedAInfinityAlgebra.twist b hb 3
        (h.isInsertionBound_toCurvedAInfinityAlgebra b)).m 1 ![x] =
      d x - b * x + p.negOnePow • (x * b) := by
  have hb₁ : b ∈ 𝒜 1 := by simpa using hb
  -- Inserting two letters into a one-letter word gives words of length three.
  have hins : h.toCurvedAInfinityAlgebra.insertionTaylor b 2 (cons R A x 1) = 0 := by
    rw [cons_one_eq_of]
    exact h.toCurvedAInfinityAlgebra.insertionTaylor_of_eq_zero_of_m_eq_zero b
      (h.toCurvedAInfinityAlgebra_m_of_three_le le_rfl) _
  rw [← taylor_cons_one, twist_taylor, twistTaylor_apply, Finset.sum_range_succ, hins, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, insertionTaylor_apply,
    insertions_cons, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, pow_zero, pow_one, one_apply_eq_self, insertions_apply_one, map_add,
    taylor_cons_cons_one, taylor_cons_one]
  simp only [toCurvedAInfinityAlgebra_m_one_apply, toCurvedAInfinityAlgebra_m_two_apply,
    toCurvedAInfinityAlgebra_grading,
    InternalGrading.koszulTwist_ofDecomposition_apply_of_mem _ hb₁,
    InternalGrading.koszulTwist_ofDecomposition_apply_of_mem _ hx, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, neg_one_smul, neg_mul, Units.smul_def]
  rw [smul_mul_assoc, Int.cast_smul_eq_zsmul]
  abel

/-- **The deformed differential of a curved differential graded algebra** is the change of
connection by `-b`: `d^b x = d x - b x + (-1)^|x| x b`. -/
theorem differential_twist_toCurvedAInfinityAlgebra (h : IsCurvedDGAlgebra 𝒜 d w) {b : A}
    (hb : b ∈ h.toCurvedAInfinityAlgebra.grading.piece 1) :
    (h.toCurvedAInfinityAlgebra.twist b hb 3
        (h.isInsertionBound_toCurvedAInfinityAlgebra b)).differential =
      TauCeti.connectionChange 𝒜 d (-b) := by
  refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun p x hx ↦ ?_
  rw [InternalGrading.ofDecomposition_piece] at hx
  rw [differential_apply, twist_m_one_apply_of_mem h hb hx, connectionChange_apply_of_mem 𝒜 hx]
  simp [sub_eq_add_neg]

/-- **Deforming a curved differential graded algebra by `b` is changing its connection by `-b`**:
the deformed curved `A∞` algebra is the curved `A∞` algebra of `(A, d + [-b, -], w + d b - b b)`. -/
theorem twist_toCurvedAInfinityAlgebra (h : IsCurvedDGAlgebra 𝒜 d w) {b : A} (hb₁ : b ∈ 𝒜 1)
    (hb : b ∈ h.toCurvedAInfinityAlgebra.grading.piece 1) :
    h.toCurvedAInfinityAlgebra.twist b hb 3 (h.isInsertionBound_toCurvedAInfinityAlgebra b) =
      (h.connectionChange (neg_mem hb₁)).toCurvedAInfinityAlgebra := by
  have hN (n : ℕ) (hn : 2 < n) : h.toCurvedAInfinityAlgebra.m n = 0 :=
    h.toCurvedAInfinityAlgebra_m_of_three_le hn
  refine CurvedAInfinityAlgebra.ext (by simp) (funext fun n ↦ ?_)
  rcases n with _ | _ | _ | n
  · ext x
    rw [m_zero_apply, m_zero_apply, curvature_twist_toCurvedAInfinityAlgebra,
      curvature_toCurvedAInfinityAlgebra, map_neg, neg_mul_neg, sub_neg_eq_add]
  · ext x
    rw [toCurvedAInfinityAlgebra_m_one_apply, ← differential_twist_toCurvedAInfinityAlgebra h hb,
      differential_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  · ext x
    rw [h.toCurvedAInfinityAlgebra.twist_m_of_m_eq_zero hN, toCurvedAInfinityAlgebra_m_two_apply,
      toCurvedAInfinityAlgebra_m_two_apply]
  · rw [h.toCurvedAInfinityAlgebra.twist_m_eq_zero_of_m_eq_zero hN _ _ _ _ (by omega),
      toCurvedAInfinityAlgebra_m_add_three]

end IsCurvedDGAlgebra

end TauCeti
