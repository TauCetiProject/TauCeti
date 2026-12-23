/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.CoaugmentedBar
public import TauCeti.Algebra.Homology.AInfinity.Curved.Algebra
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Insertion
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.OddSquare

/-!
# The bar coderivation of a curved `A∞` algebra

The operations `mₙ`, `n ≥ 0`, of a curved `A∞` algebra `A`, suspended, are the Taylor components
of a single degree-one coderivation `D` of the coaugmented tensor coalgebra `Tᶜ(sA)`, the
coderivation `TauCeti.TensorWords.gradedCoderiv` with that Taylor map, constant coefficient
included. On a word `D` is the bar coderivation of the operations of positive arity, extended by
zero on the empty word, plus the insertion of the curvature `m₀` once into every gap of the word,
with the Koszul sign of the letters it passes. In particular `D` sends the empty word to the
one-letter word `m₀`, so unlike the bar differential of an uncurved `A∞` algebra
(`TauCeti.AInfinityAlgebra.coaugmentedBarDifferential`) it does not annihilate the empty word, and
it is not the extension of a coderivation of the reduced tensor coalgebra.

The main result is that **`D` squares to zero exactly when the curved Stasheff identities hold**
(`TauCeti.AInfinity.curvedBarDifferential_comp_self_eq_zero_iff`). The proof does not expand the
square on every word: `D` anticommutes with the Koszul twist, so `D ∘ D` is a coderivation
(`TauCeti.TensorWords.IsGradedCoderivation.comp_self`), determined by its letter component. On the
word `x₁ ⋯ xₙ` of homogeneous letters that component is the suspended curved Stasheff sum of
arity `n`: the bar coderivation of the operations of positive arity contributes the terms of
positive inner arity, and the insertions of the curvature the terms of inner arity zero. On the
empty word it is `m₁(m₀)`.

So the curved Stasheff identities of a family of operations of degree `2 - n` say exactly that its
bar coderivation, whose value on the empty word is the curvature, squares to zero
(`TauCeti.CurvedAInfinityAlgebra.barDifferential_sq` and
`TauCeti.CurvedAInfinityAlgebra.ofBarDifferential`). For curvature zero the bar coderivation is the
bar differential of the uncurved algebra
(`TauCeti.AInfinityAlgebra.barDifferential_toCurvedAInfinityAlgebra`). Here the tensor coalgebra
is the algebraic direct sum of the tensor powers, so every word is finite and every sum above is
finite; no completion is needed to state or prove the equivalence.

The Taylor map of `D`, the curvature on the empty word included, is
`TauCeti.CurvedAInfinityAlgebra.taylor`, and `D` is the graded coderivation with that Taylor map.
Conversely a map `F : Tᶜ(sA) ⟶ sA` of degree one whose graded coderivation squares to zero is the
Taylor map of a curved `A∞` algebra (`TauCeti.CurvedAInfinityAlgebra.ofTaylor`), whose operations
are the curved desuspension of `F` (`TauCeti.AInfinity.curvedDesuspension`) and whose curvature is
`F 1`.

## Main definitions

* `TauCeti.AInfinity.curvedBarDifferential`: the coderivation of the coaugmented tensor coalgebra
  whose Taylor components are the suspensions of a family of operations, the nullary one
  included.
* `TauCeti.CurvedAInfinityAlgebra.barDifferential`: the bar coderivation of a curved `A∞` algebra.
* `TauCeti.CurvedAInfinityAlgebra.ofBarDifferential`: a curved `A∞` algebra from operations whose
  bar coderivation squares to zero.
* `TauCeti.CurvedAInfinityAlgebra.taylor`: the suspended Taylor map of a curved `A∞` algebra, the
  curvature on the empty word included.
* `TauCeti.AInfinity.curvedDesuspension`: the operations with a given Taylor map.
* `TauCeti.CurvedAInfinityAlgebra.ofTaylor`: a curved `A∞` algebra from a Taylor map of degree one
  whose graded coderivation squares to zero.

## Main results

* `TauCeti.AInfinity.isGradedCoderivation_curvedBarDifferential` and
  `TauCeti.AInfinity.isHomogeneous_curvedBarDifferential`: it is a graded coderivation of degree
  one.
* `TauCeti.AInfinity.letter_reducedProjection_curvedBarDifferential`: the letter component of the
  coderivation is the suspended Taylor map plus the curvature on the empty word.
* `TauCeti.AInfinity.letter_reducedProjection_curvedBarDifferential_comp_self_of_tprod`: the letter
  component of its square on a word of homogeneous letters is the suspended curved Stasheff sum.
* `TauCeti.AInfinity.curvedBarDifferential_comp_self_eq_zero_iff`: the coderivation squares to
  zero exactly when the curved Stasheff identities hold on homogeneous inputs.
* `TauCeti.CurvedAInfinityAlgebra.barDifferential_sq`: the bar coderivation of a curved `A∞`
  algebra squares to zero.
* `TauCeti.AInfinityAlgebra.barDifferential_toCurvedAInfinityAlgebra`: for an uncurved `A∞`
  algebra it is the coaugmented bar differential.
* `TauCeti.AInfinity.curvedBarDifferential_curvedDesuspension`: the curved bar coderivation of the
  curved desuspension of `F` is the graded coderivation with Taylor map `F`.
* `TauCeti.CurvedAInfinityAlgebra.barDifferential_eq_gradedCoderiv` and
  `TauCeti.CurvedAInfinityAlgebra.taylor_barDifferential`: the bar coderivation is the graded
  coderivation with Taylor map `TauCeti.CurvedAInfinityAlgebra.taylor`, which vanishes after it.
* `TauCeti.CurvedAInfinityAlgebra.taylor_of_tprod_const`: on the word `b ⋯ b` of length `n` in an
  element of degree one, the Taylor map is `(-1)^{n(n-1)/2} mₙ(b, …, b)`.
* `TauCeti.CurvedAInfinityAlgebra.ext_of_taylor`: a curved `A∞` algebra is determined by its grading
  and its Taylor map.
* `TauCeti.AInfinityAlgebra.taylor_toCurvedAInfinityAlgebra`: for an uncurved `A∞` algebra the
  Taylor map is the uncurved one on the words of positive length.

## References

* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Lagrangian intersection Floer theory: anomaly and
  obstruction, Part I*, AMS/IP Studies in Advanced Mathematics 46.1, 2009, Section 3.2, for curved
  (filtered) `A∞` algebras as coderivations of the tensor coalgebra.
* E. Getzler and J. D. S. Jones, *A-infinity algebras and the cyclic bar complex*, Sections 1--2.
* B. Keller, *Introduction to A-infinity algebras and modules*, Sections 3.1 and 3.6.
-/

public section

open scoped TensorProduct

universe uR uA

namespace TauCeti

namespace AInfinity

open TensorWords

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]

/-- The **curved bar coderivation** of a family of operations `mₙ`, `n ≥ 0`, on an internally
graded module `A`: the graded coderivation of the coaugmented tensor coalgebra of the suspension
`sA` whose Taylor map is the suspension of the operations of positive arity on the words of
positive length and the curvature `m₀` on the empty word. -/
noncomputable def curvedBarDifferential (G : InternalGrading R A ℤ)
    (m : ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A) :
    TensorWords R A →ₗ[R] TensorWords R A :=
  gradedCoderiv (G.shift 1)
    (suspensionTaylor G m ∘ₗ reducedProjection R A + (counit R A).smulRight (m 0 ![])) 1

variable (G : InternalGrading R A ℤ)
  (m : ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A)

/-- The curved bar coderivation is the graded coderivation whose Taylor map is the suspension of
the operations of positive arity plus the curvature on the empty word. -/
theorem curvedBarDifferential_def :
    curvedBarDifferential G m = gradedCoderiv (G.shift 1)
      (suspensionTaylor G m ∘ₗ reducedProjection R A + (counit R A).smulRight (m 0 ![])) 1 :=
  (rfl)

/-- The curved bar coderivation is the extension by zero on the empty word of the bar coderivation
of the operations of positive arity, plus the insertion of the curvature into every gap of a word,
with the Koszul sign of the letters before it. -/
theorem curvedBarDifferential_eq_add :
    curvedBarDifferential G m =
      extendReduced (ReducedTensorWords.gradedCoderiv (G.shift 1) (suspensionTaylor G m) 1) +
        twistedInsert R ((G.shift 1).koszulTwist 1) (m 0 ![]) := by
  have hF : (suspensionTaylor G m ∘ₗ reducedProjection R A +
      (counit R A).smulRight (m 0 ![])) ∘ₗ reducedInclusion R A = suspensionTaylor G m :=
    LinearMap.ext fun z ↦ by simp
  rw [curvedBarDifferential_def, gradedCoderiv_def, hF]
  simp

/-- The curved bar coderivation sends the empty word to the one-letter word of the curvature. -/
@[simp]
theorem curvedBarDifferential_one : curvedBarDifferential G m 1 = cons R A (m 0 ![]) 1 := by
  rw [curvedBarDifferential_def, gradedCoderiv_one]
  simp

/-- The curved bar coderivation is a graded coderivation of twist parameter one for the
suspended grading. -/
theorem isGradedCoderivation_curvedBarDifferential :
    IsGradedCoderivation (G.shift 1) 1 (curvedBarDifferential G m) :=
  isGradedCoderivation_gradedCoderiv _ _ 1

/-- **The Taylor map of the curved bar coderivation**: its letter component is the suspended
Taylor map of the operations of positive arity, plus the curvature on the empty word. -/
@[simp]
theorem letter_reducedProjection_curvedBarDifferential (w : TensorWords R A) :
    ReducedTensorWords.letter R A (reducedProjection R A (curvedBarDifferential G m w)) =
      suspensionTaylor G m (reducedProjection R A w) + counit R A w • m 0 ![] := by
  rw [curvedBarDifferential_def, letter_reducedProjection_gradedCoderiv]
  simp

variable {G m}

/-- The curvature `m₀` of operations of degree `2 - n` has degree two, that is degree one in the
suspended grading. -/
private theorem curvature_mem_shift_piece
    (hm : ∀ n, MultilinearMap.IsHomogeneous (m n) (fun _ ↦ G.piece) G.piece (2 - n)) :
    m 0 ![] ∈ (G.shift 1).piece 1 := by
  simpa [InternalGrading.shift_piece, one_add_one_eq_two] using
    (hm 0).map_mem (fun i ↦ i.elim0) ![] fun i ↦ i.elim0

/-- For operations of degree `2 - n`, the curved bar coderivation raises the total degree of the
suspended words by one. -/
theorem isHomogeneous_curvedBarDifferential
    (hm : ∀ n, MultilinearMap.IsHomogeneous (m n) (fun _ ↦ G.piece) G.piece (2 - n)) :
    LinearMap.IsHomogeneous (curvedBarDifferential G m) (gradedPiece (G.shift 1))
    (gradedPiece (G.shift 1)) 1 := by
  have hsusp : LinearMap.IsHomogeneous (suspensionTaylor G m ∘ₗ reducedProjection R A)
      (gradedPiece (G.shift 1)) (G.shift 1).piece 1 := by
    simpa using ((isSuspension_suspensionTaylor G m).isHomogeneous fun n _ ↦ hm n).comp
      (isHomogeneous_reducedProjection _)
  -- The counit vanishes off degree zero, where the curvature has degree one.
  have hcurv : LinearMap.IsHomogeneous ((counit R A).smulRight (m 0 ![]))
      (gradedPiece (G.shift 1)) (G.shift 1).piece 1 := by
    refine LinearMap.isHomogeneous_def.2 fun p w hw ↦ ?_
    rcases eq_or_ne p 0 with rfl | hp
    · simpa using Submodule.smul_mem _ (counit R A w) (curvature_mem_shift_piece hm)
    · simp [counit_eq_zero_of_mem_gradedPiece _ hw hp]
  exact isHomogeneous_gradedCoderiv _ _ 1 1 (hsusp.add hcurv)

/-- **The curved bar coderivation is odd**: for operations of degree `2 - n`, it anticommutes with
the letterwise Koszul twist of the suspended grading. -/
theorem map_koszulTwist_curvedBarDifferential
    (hm : ∀ n, MultilinearMap.IsHomogeneous (m n) (fun _ ↦ G.piece) G.piece (2 - n))
    (w : TensorWords R A) :
    map ((G.shift 1).koszulTwist 1) (curvedBarDifferential G m w) =
      -curvedBarDifferential G m (map ((G.shift 1).koszulTwist 1) w) := by
  have hD := isHomogeneous_curvedBarDifferential hm
  rw [← grading_piece] at hD
  rw [← koszulTwist_grading]
  simpa using hD.koszulTwist_apply 1 w

/-- The part of the letter component of the square coming from the operations of positive arity:
on a word of homogeneous letters it is the suspended uncurved Stasheff sum. -/
private theorem suspensionTaylor_gradedCoderiv_reducedProjection_of_tprod
    (hm : ∀ n, MultilinearMap.IsHomogeneous (m n) (fun _ ↦ G.piece) G.piece (2 - n))
    (n : ℕ) (d : ℕ → ℤ) (x : ℕ → A) (hx : ∀ i < n, x i ∈ G.piece (d i)) :
    suspensionTaylor G m (ReducedTensorWords.gradedCoderiv (G.shift 1) (suspensionTaylor G m) 1
      (reducedProjection R A (of R A n (PiTensorProduct.tprod R fun i : Fin n ↦ x i)))) =
      suspendedStasheffSum m d x n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [reducedProjection_of_zero, map_zero, map_zero, suspendedStasheffSum_zero]
  rw [reducedProjection_of_of_pos R A hn, ← IsSuspension.taylorComponent_comp_self_apply
    (isSuspension_suspensionTaylor G m) (fun s _ _ ↦ hm s) hn d x hx,
    LinearMap.taylorComponent_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply (ReducedTensorWords.letter R A),
    ReducedTensorWords.letter_comp_gradedCoderiv]

/-- Twisting the letters before position `r` of a homogeneous word with an inserted letter
multiplies each of them by its suspended Koszul sign. -/
private theorem replaceBlock_twist_eq_smul {n r : ℕ} (hr : r ≤ n) (d : ℕ → ℤ) (x : ℕ → A)
    (hx : ∀ i < n, x i ∈ G.piece (d i)) (c : A) (i : Fin (n + 1)) :
    replaceBlock (fun j ↦ if j < r then (G.shift 1).koszulTwist 1 (x j) else x j) r 0 c i =
      (if (i : ℕ) < r then negOnePowCast R (d i - 1) else 1) • replaceBlock x r 0 c i := by
  rcases lt_trichotomy (i : ℕ) r with h | h | h
  · have hxi : x i ∈ (G.shift 1).piece (d i - 1) := by
      rw [InternalGrading.shift_piece, sub_add_cancel]
      exact hx i (by omega)
    rw [replaceBlock_of_lt _ _ _ _ h, replaceBlock_of_lt _ _ _ _ h]
    simp only [h, ↓reduceIte]
    rw [InternalGrading.koszulTwist_apply_of_mem _ hxi, one_mul, negOnePowCast_eq_intCast]
  · simp only [h, replaceBlock_self, lt_irrefl, ↓reduceIte, one_smul]
  · rw [replaceBlock_of_gt _ _ _ _ h, replaceBlock_of_gt _ _ _ _ h]
    simp only [show ¬(i : ℕ) < r by omega, show ¬(i : ℕ) + 0 - 1 < r by omega, ↓reduceIte,
      one_smul]

/-- The part of the letter component of the square coming from the insertions of the curvature:
on a word of homogeneous letters it is the sum of the suspended Stasheff terms of inner arity
zero. -/
private theorem suspensionTaylor_reducedProjection_twistedInsert_of_tprod
    (hm : ∀ n, MultilinearMap.IsHomogeneous (m n) (fun _ ↦ G.piece) G.piece (2 - n))
    (n : ℕ) (d : ℕ → ℤ) (x : ℕ → A) (hx : ∀ i < n, x i ∈ G.piece (d i)) :
    suspensionTaylor G m (reducedProjection R A (twistedInsert R ((G.shift 1).koszulTwist 1)
      (m 0 ![]) (of R A n (PiTensorProduct.tprod R fun i : Fin n ↦ x i)))) =
      ∑ p ∈ Finset.range (n + 1), suspendedStasheffTerm m d x p 0 (n - p) := by
  have hc : m 0 ![] ∈ G.piece 2 := by
    simpa [InternalGrading.shift_piece] using curvature_mem_shift_piece hm
  rw [twistedInsert_of_tprod, _root_.map_sum, _root_.map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  -- Pull the Koszul signs of the twisted letters out of the word.
  have hsign : ∏ i : Fin (n + 1), (if (i : ℕ) < r then negOnePowCast R (d i - 1) else 1) =
      negOnePowCast R (∑ i ∈ Finset.range r, (d i - 1)) := by
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ if i < r then negOnePowCast R (d i - 1) else 1),
      ← Finset.prod_filter, negOnePowCast_sum]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [reducedProjection_of_of_pos R A (Nat.succ_pos n),
    funext (replaceBlock_twist_eq_smul hrn d x hx _), (PiTensorProduct.tprod R).map_smul_univ,
    map_smul, map_smul]
  simp only [RingHom.id_apply]
  rw [hsign,
    (isSuspension_def _ _ _).1 (isSuspension_suspensionTaylor G m) (n + 1) (Nat.succ_pos n)
      (replaceDeg d r 0) (replaceBlock x r 0 (m 0 ![])) fun i hi ↦
        replaceBlock_mem_replaceDeg_of_mem_blockDeg _ hx (by simpa [blockDeg_def] using hc)
          (by omega) (by omega),
    suspendedStasheffTerm_def, show r + 1 + (n - r) = n + 1 by omega]
  -- The inner operation of inner arity zero is the curvature.
  congr 3
  rw [MultilinearMap.evalNat_suspend, MultilinearMap.suspExp_zero, negOnePowCast_zero, one_smul,
    MultilinearMap.evalNat_def]
  exact congrArg (m 0) (Subsingleton.elim _ _)

/-- **The square of the curved bar coderivation computes the curved Stasheff sums.** On the word
of the first `n` letters of a family `x` of homogeneous elements, the letter component of the
square of the curved bar coderivation is the suspended curved Stasheff sum of arity `n`. For
`n = 0` this is `m₁(m₀)`. -/
theorem letter_reducedProjection_curvedBarDifferential_comp_self_of_tprod
    (hm : ∀ n, MultilinearMap.IsHomogeneous (m n) (fun _ ↦ G.piece) G.piece (2 - n))
    (n : ℕ) (d : ℕ → ℤ) (x : ℕ → A) (hx : ∀ i < n, x i ∈ G.piece (d i)) :
    ReducedTensorWords.letter R A (reducedProjection R A
      ((curvedBarDifferential G m ∘ₗ curvedBarDifferential G m)
        (of R A n (PiTensorProduct.tprod R fun i : Fin n ↦ x i)))) =
      curvedSuspendedStasheffSum m d x n := by
  rw [curvedSuspendedStasheffSum_eq_suspendedStasheffSum_add,
    ← suspensionTaylor_gradedCoderiv_reducedProjection_of_tprod hm n d x hx,
    ← suspensionTaylor_reducedProjection_twistedInsert_of_tprod hm n d x hx, LinearMap.comp_apply,
    letter_reducedProjection_curvedBarDifferential,
    (isGradedCoderivation_curvedBarDifferential G m).counit_apply]
  -- The counit kills the values of a coderivation, so only the Taylor map of the square remains.
  simp [curvedBarDifferential_eq_add]

/-- **A curved `A∞` structure is a square-zero coderivation.** For operations of degree `2 - n`,
the curved bar coderivation squares to zero exactly when the curved Stasheff identities hold on
homogeneous inputs, in every arity, the arity zero included. -/
theorem curvedBarDifferential_comp_self_eq_zero_iff
    (hm : ∀ n, MultilinearMap.IsHomogeneous (m n) (fun _ ↦ G.piece) G.piece (2 - n)) :
    curvedBarDifferential G m ∘ₗ curvedBarDifferential G m = 0 ↔
      ∀ (n : ℕ) (d : ℕ → ℤ) (x : ℕ → A), (∀ i < n, x i ∈ G.piece (d i)) →
        curvedStasheffSum m d x n = 0 := by
  rw [(isGradedCoderivation_curvedBarDifferential G m).comp_self_eq_zero_iff
    (LinearMap.ext fun w ↦ by simp [map_koszulTwist_curvedBarDifferential hm])]
  refine ⟨fun h n d x hx ↦ ?_, fun h w ↦ ?_⟩
  · rw [← curvedSuspendedStasheffSum_eq_zero_iff,
      ← letter_reducedProjection_curvedBarDifferential_comp_self_of_tprod hm n d x hx]
    exact h _
  -- The letter component of the square is linear, so it suffices to test it on the words of
  -- homogeneous letters, which span the tensor coalgebra.
  have hz : ReducedTensorWords.letter R A ∘ₗ reducedProjection R A ∘ₗ
      (curvedBarDifferential G m ∘ₗ curvedBarDifferential G m) = 0 := by
    refine DirectSum.linearMap_ext R fun n ↦
      InternalGrading.piTensorProduct_ext (fun _ ↦ G) fun q ↦ ?_
    -- Record the letters and their degrees as families indexed by `ℕ`.
    let x : ℕ → A := fun i ↦ if h : i < n then (q ⟨i, h⟩).2 else 0
    let d : ℕ → ℤ := fun i ↦ if h : i < n then (q ⟨i, h⟩).1 else 0
    have hx : ∀ i < n, x i ∈ G.piece (d i) := fun i hi ↦ by
      simpa only [x, d, hi, dite_true] using (q ⟨i, hi⟩).2.property
    have hq := letter_reducedProjection_curvedBarDifferential_comp_self_of_tprod hm n d x hx
    rw [(curvedSuspendedStasheffSum_eq_zero_iff m d x n).2 (h n d x hx)] at hq
    simpa only [x, Fin.isLt, dite_true, LinearMap.comp_apply, LinearMap.zero_apply,
      ← of_def] using hq
  exact LinearMap.congr_fun hz w

/-! ### Operations from a Taylor map -/

section Desuspension

variable (G) (F : TensorWords R A →ₗ[R] A)

/-- The **curved desuspension** of a Taylor map `F : Tᶜ(sA) ⟶ sA` on the coaugmented tensor
coalgebra: the operations whose curved bar coderivation is the graded coderivation with Taylor map
`F`. In arity zero it is the constant `F 1`, the curvature; in positive arity it is the
desuspension of the restriction of `F` to the words of positive length. -/
noncomputable def curvedDesuspension :
    ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) _ (F 1)
  | n + 1 => desuspension G (F ∘ₗ reducedInclusion R A) (n + 1)

/-- In arity zero, the curved desuspension of `F` is the constant `F 1`. -/
@[simp]
theorem curvedDesuspension_zero_apply (x : Fin 0 → A) : curvedDesuspension G F 0 x = F 1 :=
  (rfl)

/-- In positive arity, the curved desuspension of `F` is the desuspension of the restriction of `F`
to the words of positive length. -/
theorem curvedDesuspension_of_pos {n : ℕ} (hn : 0 < n) :
    curvedDesuspension G F n = desuspension G (F ∘ₗ reducedInclusion R A) n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rfl

/-- The curved desuspension evaluates `F` on the word of Koszul-twisted letters; in arity zero
that word is the empty word. -/
theorem curvedDesuspension_apply {n : ℕ} (x : Fin n → A) :
    curvedDesuspension G F n x =
      F (of R A n (PiTensorProduct.tprod R fun i ↦ G.koszulTwist ((n : ℤ) - 1 - i) (x i))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [curvedDesuspension_zero_apply, one_eq_of_zero]
    congr 3
    exact funext fun i ↦ i.elim0
  rw [curvedDesuspension_of_pos G F hn, desuspension_apply G _ hn, LinearMap.comp_apply,
    reducedInclusion_of]

/-- Suspending the curved desuspension of `F` gives back `F` on the words of positive length. -/
@[simp]
theorem suspensionTaylor_curvedDesuspension :
    suspensionTaylor G (curvedDesuspension G F) = F ∘ₗ reducedInclusion R A := by
  rw [← suspensionTaylor_desuspension G (F ∘ₗ reducedInclusion R A)]
  refine ReducedTensorWords.linearMap_ext R A fun n x ↦ ?_
  rw [suspensionTaylor_of_tprod, suspensionTaylor_of_tprod,
    curvedDesuspension_of_pos G F n.property]

/-- **The curved bar coderivation of the curved desuspension of `F` is the graded coderivation with
Taylor map `F`**, constant coefficient included. -/
@[simp]
theorem curvedBarDifferential_curvedDesuspension :
    curvedBarDifferential G (curvedDesuspension G F) = gradedCoderiv (G.shift 1) F 1 := by
  rw [curvedBarDifferential_def, suspensionTaylor_curvedDesuspension,
    curvedDesuspension_zero_apply,
    comp_reducedInclusion_comp_reducedProjection_add_smulRight]

variable {G F} in
/-- The curved desuspension of a Taylor map of degree one for the suspended grading has, in each
arity `n`, the degree `2 - n` of a curved `A∞` operation. -/
theorem isHomogeneous_curvedDesuspension
    (hF : LinearMap.IsHomogeneous F (gradedPiece (G.shift 1)) (G.shift 1).piece 1) (n : ℕ) :
    MultilinearMap.IsHomogeneous (curvedDesuspension G F n) (fun _ ↦ G.piece) G.piece (2 - n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine MultilinearMap.isHomogeneous_def.2 fun d x _ ↦ ?_
    simpa [InternalGrading.shift_piece, one_add_one_eq_two] using
      hF.map_mem (one_mem_gradedPiece (G.shift 1))
  · rw [curvedDesuspension_of_pos G F hn]
    exact isHomogeneous_desuspension (LinearMap.isHomogeneous_def.2 fun _ _ hw ↦
      hF.map_mem (mem_gradedPiece_of_reducedInclusion hw))

end Desuspension

end AInfinity

/-! ### The bar coderivation of a curved `A∞` algebra -/

namespace CurvedAInfinityAlgebra

open TensorWords

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]
  (𝒜 : CurvedAInfinityAlgebra R A)

/-- The **bar coderivation** of a curved `A∞` algebra: the coderivation of the coaugmented tensor
coalgebra of its suspension whose Taylor components are its suspended operations, the curvature
included. -/
noncomputable def barDifferential : TensorWords R A →ₗ[R] TensorWords R A :=
  AInfinity.curvedBarDifferential 𝒜.grading 𝒜.m

/-- The bar coderivation of a curved `A∞` algebra is the curved bar coderivation of its
operations. -/
theorem barDifferential_def :
    𝒜.barDifferential = AInfinity.curvedBarDifferential 𝒜.grading 𝒜.m :=
  (rfl)

/-- The bar coderivation sends the empty word to the one-letter word of the curvature. -/
@[simp]
theorem barDifferential_one : 𝒜.barDifferential 1 = cons R A 𝒜.curvature 1 := by
  rw [barDifferential_def, AInfinity.curvedBarDifferential_one, m_zero_apply]

/-- The bar coderivation is a graded coderivation of twist parameter one for the suspended
grading. -/
theorem isGradedCoderivation_barDifferential :
    IsGradedCoderivation (𝒜.grading.shift 1) 1 𝒜.barDifferential :=
  AInfinity.isGradedCoderivation_curvedBarDifferential _ _

/-- The bar coderivation raises the total degree of the suspended words by one. -/
theorem isHomogeneous_barDifferential :
    LinearMap.IsHomogeneous 𝒜.barDifferential (gradedPiece (𝒜.grading.shift 1))
      (gradedPiece (𝒜.grading.shift 1)) 1 :=
  AInfinity.isHomogeneous_curvedBarDifferential 𝒜.m_degree

/-- The letter component of the bar coderivation is the suspended Taylor map of the operations of
positive arity, plus the curvature on the empty word. -/
@[simp]
theorem letter_reducedProjection_barDifferential (w : TensorWords R A) :
    ReducedTensorWords.letter R A (reducedProjection R A (𝒜.barDifferential w)) =
      AInfinity.suspensionTaylor 𝒜.grading 𝒜.m (reducedProjection R A w) +
        counit R A w • 𝒜.curvature := by
  rw [barDifferential_def, AInfinity.letter_reducedProjection_curvedBarDifferential,
    m_zero_apply]

/-- The Koszul twist of the suspended words anticommutes with the bar coderivation. -/
theorem map_koszulTwist_barDifferential (w : TensorWords R A) :
    map ((𝒜.grading.shift 1).koszulTwist 1) (𝒜.barDifferential w) =
      -𝒜.barDifferential (map ((𝒜.grading.shift 1).koszulTwist 1) w) :=
  AInfinity.map_koszulTwist_curvedBarDifferential 𝒜.m_degree w

/-- **The bar coderivation of a curved `A∞` algebra squares to zero.** -/
@[simp]
theorem barDifferential_sq : 𝒜.barDifferential ∘ₗ 𝒜.barDifferential = 0 :=
  (AInfinity.curvedBarDifferential_comp_self_eq_zero_iff 𝒜.m_degree).2 𝒜.stasheff

/-- The curved `A∞` algebra of operations of degree `2 - n` whose curved bar coderivation squares
to zero. -/
def ofBarDifferential (G : InternalGrading R A ℤ)
    (m : ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A)
    (hm : ∀ n, MultilinearMap.IsHomogeneous (m n) (fun _ ↦ G.piece) G.piece (2 - n))
    (hsq : AInfinity.curvedBarDifferential G m ∘ₗ AInfinity.curvedBarDifferential G m = 0) :
    CurvedAInfinityAlgebra R A where
  grading := G
  m := m
  m_degree := hm
  stasheff := (AInfinity.curvedBarDifferential_comp_self_eq_zero_iff hm).1 hsq

@[simp]
theorem ofBarDifferential_grading (G : InternalGrading R A ℤ)
    (m : ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A) (hm hsq) :
    (ofBarDifferential G m hm hsq).grading = G :=
  (rfl)

@[simp]
theorem ofBarDifferential_m (G : InternalGrading R A ℤ)
    (m : ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A) (hm hsq) :
    (ofBarDifferential G m hm hsq).m = m :=
  (rfl)

/-- The bar coderivation of the curved `A∞` algebra constructed from a square-zero curved bar
coderivation is that coderivation. -/
@[simp]
theorem barDifferential_ofBarDifferential (G : InternalGrading R A ℤ)
    (m : ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A) (hm hsq) :
    (ofBarDifferential G m hm hsq).barDifferential = AInfinity.curvedBarDifferential G m :=
  (rfl)

/-- A curved `A∞` algebra is recovered from its operations and the vanishing of the square of its
bar coderivation. -/
@[simp]
theorem ofBarDifferential_self (hsq) : ofBarDifferential 𝒜.grading 𝒜.m 𝒜.m_degree hsq = 𝒜 :=
  ext rfl rfl

/-! ### The Taylor map -/

/-- The **suspended Taylor map** of a curved `A∞` algebra, on the coaugmented tensor coalgebra of
its suspension: the suspension of the operations of positive arity on the words of positive
length, and the curvature on the empty word. It is the letter component of the bar coderivation
(`TauCeti.CurvedAInfinityAlgebra.letter_reducedProjection_barDifferential_eq_taylor`), which is
the graded coderivation with this Taylor map
(`TauCeti.CurvedAInfinityAlgebra.barDifferential_eq_gradedCoderiv`). -/
noncomputable def taylor : TensorWords R A →ₗ[R] A :=
  AInfinity.suspensionTaylor 𝒜.grading 𝒜.m ∘ₗ reducedProjection R A +
    (counit R A).smulRight 𝒜.curvature

theorem taylor_apply (w : TensorWords R A) :
    𝒜.taylor w = AInfinity.suspensionTaylor 𝒜.grading 𝒜.m (reducedProjection R A w) +
      counit R A w • 𝒜.curvature :=
  (rfl)

/-- On the empty word the Taylor map is the curvature. -/
@[simp]
theorem taylor_one : 𝒜.taylor 1 = 𝒜.curvature := by
  simp [taylor_apply]

/-- On the words of positive length the Taylor map is the suspension of the operations. -/
@[simp]
theorem taylor_reducedInclusion (z : ReducedTensorWords R A) :
    𝒜.taylor (reducedInclusion R A z) = AInfinity.suspensionTaylor 𝒜.grading 𝒜.m z := by
  simp [taylor_apply]

/-- On a pure tensor word the Taylor map is the operation of that arity, with the `i`-th letter
twisted by the Koszul twist of parameter `n - 1 - i`; on the empty word it is the curvature. -/
theorem taylor_of_tprod {n : ℕ} (x : Fin n → A) :
    𝒜.taylor (of R A n (PiTensorProduct.tprod R x)) =
      𝒜.m n fun i ↦ 𝒜.grading.koszulTwist ((n : ℤ) - 1 - i) (x i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [m_zero_apply, ← taylor_one, one_eq_of_zero]
    congr 3
    exact funext fun i ↦ i.elim0
  rw [taylor_apply, reducedProjection_of_of_pos R A hn, AInfinity.suspensionTaylor_of_tprod,
    counit_of_of_ne_zero R A hn.ne', zero_smul, add_zero]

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

/-- On a one-letter word the Taylor map is the unary operation. -/
@[simp]
theorem taylor_cons_one (x : A) : 𝒜.taylor (cons R A x 1) = 𝒜.m 1 ![x] := by
  rw [cons_one_eq_of, 𝒜.taylor_of_tprod]
  congr 1
  funext i
  fin_cases i
  simp [InternalGrading.koszulTwist_zero]

/-- On a two-letter word the Taylor map is the binary operation, with the suspension sign carried
by the degree-one Koszul twist of the first letter. -/
@[simp]
theorem taylor_cons_cons_one (x y : A) :
    𝒜.taylor (cons R A x (cons R A y 1)) = 𝒜.m 2 ![𝒜.grading.koszulTwist 1 x, y] := by
  rw [cons_one_eq_of, cons_of_tprod]
  -- The word has length `1 + 1`, which is `2` by computation.
  refine (𝒜.taylor_of_tprod (n := 2) (Fin.cons x ![y])).trans ?_
  congr 1
  funext i
  fin_cases i <;> simp [InternalGrading.koszulTwist_zero]

/-- The Taylor map vanishes on the words of length `n` when the operation of arity `n` vanishes;
for `n = 0` that operation is the curvature. -/
theorem taylor_of_eq_zero_of_m_eq_zero {n : ℕ} (h : 𝒜.m n = 0) (z : TensorPower R n A) :
    𝒜.taylor (of R A n z) = 0 := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul, map_smul, 𝒜.taylor_of_tprod, h, _root_.zero_apply, smul_zero]
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', add_zero]

/-- `𝒜.m n x` evaluates the Taylor map on the pure tensor word whose `i`-th letter is twisted by the
Koszul twist of parameter `n - 1 - i`; in arity zero that word is the empty word. -/
theorem m_apply_eq_taylor_of_tprod_koszulTwist {n : ℕ} (x : Fin n → A) :
    𝒜.m n x = 𝒜.taylor (of R A n
      (PiTensorProduct.tprod R fun i ↦ 𝒜.grading.koszulTwist ((n : ℤ) - 1 - i) (x i))) := by
  rw [taylor_of_tprod 𝒜]
  congr 1
  funext i
  rw [← LinearMap.comp_apply (𝒜.grading.koszulTwist _), InternalGrading.koszulTwist_comp_self,
    LinearMap.id_apply]

/-- The letter component of the bar coderivation is the Taylor map. -/
theorem letter_reducedProjection_barDifferential_eq_taylor (w : TensorWords R A) :
    ReducedTensorWords.letter R A (reducedProjection R A (𝒜.barDifferential w)) = 𝒜.taylor w := by
  rw [letter_reducedProjection_barDifferential, taylor_apply]

/-- The bar coderivation is the graded coderivation whose Taylor map is the Taylor map of the
algebra, constant coefficient included. -/
theorem barDifferential_eq_gradedCoderiv :
    𝒜.barDifferential = gradedCoderiv (𝒜.grading.shift 1) 𝒜.taylor 1 := by
  rw [barDifferential_def, AInfinity.curvedBarDifferential_def, m_zero_apply]
  rfl

/-- The Taylor map vanishes after the bar coderivation: this is the letter component of the
equation `D ∘ D = 0`. -/
@[simp]
theorem taylor_barDifferential (w : TensorWords R A) : 𝒜.taylor (𝒜.barDifferential w) = 0 := by
  rw [← letter_reducedProjection_barDifferential_eq_taylor, ← LinearMap.comp_apply
    𝒜.barDifferential, barDifferential_sq, LinearMap.zero_apply, map_zero, map_zero]

/-- The Taylor map has degree one for the suspended grading, its value on the empty word
included. -/
theorem isHomogeneous_taylor :
    LinearMap.IsHomogeneous 𝒜.taylor (gradedPiece (𝒜.grading.shift 1))
      (𝒜.grading.shift 1).piece 1 :=
  LinearMap.isHomogeneous_def.2 fun D w hw ↦ by
    rw [← letter_reducedProjection_barDifferential_eq_taylor]
    simpa using (ReducedTensorWords.isHomogeneous_letter _).map_mem
      ((isHomogeneous_reducedProjection _).map_mem (𝒜.isHomogeneous_barDifferential.map_mem hw))

/-- Curved `A∞` algebras are determined by their grading and their Taylor map. -/
theorem ext_of_taylor {𝒜 𝒜' : CurvedAInfinityAlgebra R A} (hG : 𝒜.grading = 𝒜'.grading)
    (h : 𝒜.taylor = 𝒜'.taylor) : 𝒜 = 𝒜' := by
  refine ext hG (funext fun n ↦ ?_)
  ext x
  rw [m_apply_eq_taylor_of_tprod_koszulTwist 𝒜, m_apply_eq_taylor_of_tprod_koszulTwist 𝒜', h, hG]

/-- The curved `A∞` algebra whose suspended Taylor map is `F`, a map of degree one for the
suspended grading whose graded coderivation squares to zero. Its operations are the curved
desuspension of `F`; in particular its curvature is `F 1`. -/
noncomputable def ofTaylor (G : InternalGrading R A ℤ) (F : TensorWords R A →ₗ[R] A)
    (hF : LinearMap.IsHomogeneous F (gradedPiece (G.shift 1)) (G.shift 1).piece 1)
    (hsq : gradedCoderiv (G.shift 1) F 1 ∘ₗ gradedCoderiv (G.shift 1) F 1 = 0) :
    CurvedAInfinityAlgebra R A :=
  ofBarDifferential G (AInfinity.curvedDesuspension G F)
    (AInfinity.isHomogeneous_curvedDesuspension hF)
    (by rwa [AInfinity.curvedBarDifferential_curvedDesuspension])

@[simp]
theorem ofTaylor_grading (G : InternalGrading R A ℤ) (F : TensorWords R A →ₗ[R] A) (hF hsq) :
    (ofTaylor G F hF hsq).grading = G :=
  (rfl)

@[simp]
theorem ofTaylor_m (G : InternalGrading R A ℤ) (F : TensorWords R A →ₗ[R] A) (hF hsq) :
    (ofTaylor G F hF hsq).m = AInfinity.curvedDesuspension G F :=
  (rfl)

/-- The curvature of the curved `A∞` algebra with Taylor map `F` is `F 1`. -/
@[simp]
theorem curvature_ofTaylor (G : InternalGrading R A ℤ) (F : TensorWords R A →ₗ[R] A) (hF hsq) :
    (ofTaylor G F hF hsq).curvature = F 1 := by
  rw [← m_zero_apply _ ![], ofTaylor_m, AInfinity.curvedDesuspension_zero_apply]

/-- The bar coderivation of the curved `A∞` algebra with Taylor map `F` is the graded
coderivation with Taylor map `F`. -/
@[simp]
theorem barDifferential_ofTaylor (G : InternalGrading R A ℤ) (F : TensorWords R A →ₗ[R] A)
    (hF hsq) : (ofTaylor G F hF hsq).barDifferential = gradedCoderiv (G.shift 1) F 1 :=
  AInfinity.curvedBarDifferential_curvedDesuspension G F

/-- The Taylor map of the curved `A∞` algebra with Taylor map `F` is `F`. -/
@[simp]
theorem taylor_ofTaylor (G : InternalGrading R A ℤ) (F : TensorWords R A →ₗ[R] A) (hF hsq) :
    (ofTaylor G F hF hsq).taylor = F :=
  LinearMap.ext fun w ↦ by
    rw [← letter_reducedProjection_barDifferential_eq_taylor, barDifferential_ofTaylor,
      letter_reducedProjection_gradedCoderiv]

/-- A curved `A∞` algebra is the curved `A∞` algebra with its own Taylor map. -/
@[simp]
theorem ofTaylor_taylor (hF hsq) : ofTaylor 𝒜.grading 𝒜.taylor hF hsq = 𝒜 :=
  ext_of_taylor rfl (taylor_ofTaylor ..)

end CurvedAInfinityAlgebra

namespace AInfinityAlgebra

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]

/-- **The bar coderivation of an uncurved `A∞` algebra, regarded as a curved one, is its
coaugmented bar differential.** -/
@[simp]
theorem barDifferential_toCurvedAInfinityAlgebra (𝒜 : AInfinityAlgebra R A) :
    𝒜.toCurvedAInfinityAlgebra.barDifferential = 𝒜.coaugmentedBarDifferential := by
  rw [CurvedAInfinityAlgebra.barDifferential_def, AInfinity.curvedBarDifferential_eq_add,
    coaugmentedBarDifferential_def, barDifferential_def]
  simp [𝒜.m_zero, (AInfinity.isSuspension_suspensionTaylor _ _).taylor_eq 𝒜.taylor_isSuspension]

/-- The Taylor map of an uncurved `A∞` algebra regarded as a curved one is its suspended Taylor
map on the words of positive length, and zero on the empty word. -/
@[simp]
theorem taylor_toCurvedAInfinityAlgebra (𝒜 : AInfinityAlgebra R A) :
    𝒜.toCurvedAInfinityAlgebra.taylor = 𝒜.taylor ∘ₗ TensorWords.reducedProjection R A := by
  refine LinearMap.ext fun w ↦ ?_
  rw [CurvedAInfinityAlgebra.taylor_apply, curvature_toCurvedAInfinityAlgebra, smul_zero, add_zero,
    toCurvedAInfinityAlgebra_grading, toCurvedAInfinityAlgebra_m,
    (AInfinity.isSuspension_suspensionTaylor _ _).taylor_eq 𝒜.taylor_isSuspension,
    LinearMap.comp_apply]

end AInfinityAlgebra

end TauCeti
