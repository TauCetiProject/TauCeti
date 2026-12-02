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

## Main definitions

* `TauCeti.AInfinity.curvedBarDifferential`: the coderivation of the coaugmented tensor coalgebra
  whose Taylor components are the suspensions of a family of operations, the nullary one
  included.
* `TauCeti.CurvedAInfinityAlgebra.barDifferential`: the bar coderivation of a curved `A∞` algebra.
* `TauCeti.CurvedAInfinityAlgebra.ofBarDifferential`: a curved `A∞` algebra from operations whose
  bar coderivation squares to zero.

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
  rw [curvedBarDifferential_eq_add]
  exact (isHomogeneous_extendReduced (ReducedTensorWords.isHomogeneous_gradedCoderiv _
    (suspensionTaylor G m) 1 1
    ((isSuspension_suspensionTaylor G m).isHomogeneous fun n _ ↦ hm n))).add
    (isHomogeneous_twistedInsert (curvature_mem_shift_piece hm) 1)

/-- **The curved bar coderivation is odd**: for operations of degree `2 - n`, it anticommutes with
the letterwise Koszul twist of the suspended grading. -/
theorem curvedBarDifferential_comp_map_koszulTwist_add
    (hm : ∀ n, MultilinearMap.IsHomogeneous (m n) (fun _ ↦ G.piece) G.piece (2 - n)) :
    curvedBarDifferential G m ∘ₗ map ((G.shift 1).koszulTwist 1) +
      map ((G.shift 1).koszulTwist 1) ∘ₗ curvedBarDifferential G m = 0 := by
  have hD := isHomogeneous_curvedBarDifferential hm
  rw [← grading_piece] at hD
  refine LinearMap.ext fun w ↦ ?_
  have hDw := hD.koszulTwist_apply 1 w
  simp only [koszulTwist_grading] at hDw
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hDw, LinearMap.zero_apply]
  simp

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
  rw [LinearMap.comp_apply, letter_reducedProjection_curvedBarDifferential,
    (isGradedCoderivation_curvedBarDifferential G m).counit_apply, zero_smul, add_zero,
    curvedBarDifferential_eq_add, LinearMap.add_apply, map_add, map_add, extendReduced_apply,
    reducedProjection_reducedInclusion,
    suspensionTaylor_gradedCoderiv_reducedProjection_of_tprod hm n d x hx,
    suspensionTaylor_reducedProjection_twistedInsert_of_tprod hm n d x hx,
    curvedSuspendedStasheffSum_eq_suspendedStasheffSum_add]

/-- **A curved `A∞` structure is a square-zero coderivation.** For operations of degree `2 - n`,
the curved bar coderivation squares to zero exactly when the curved Stasheff identities hold on
homogeneous inputs, in every arity, the arity zero included. -/
theorem curvedBarDifferential_comp_self_eq_zero_iff
    (hm : ∀ n, MultilinearMap.IsHomogeneous (m n) (fun _ ↦ G.piece) G.piece (2 - n)) :
    curvedBarDifferential G m ∘ₗ curvedBarDifferential G m = 0 ↔
      ∀ (n : ℕ) (d : ℕ → ℤ) (x : ℕ → A), (∀ i < n, x i ∈ G.piece (d i)) →
        curvedStasheffSum m d x n = 0 := by
  rw [(isGradedCoderivation_curvedBarDifferential G m).comp_self_eq_zero_iff
    (curvedBarDifferential_comp_map_koszulTwist_add hm)]
  refine ⟨fun h n d x hx ↦ ?_, fun h w ↦ ?_⟩
  · rw [← curvedSuspendedStasheffSum_eq_zero_iff,
      ← letter_reducedProjection_curvedBarDifferential_comp_self_of_tprod hm n d x hx]
    exact h _
  -- The letter component of the square is linear, so it suffices to test it on the words of
  -- homogeneous letters, which span the tensor coalgebra.
  have hw : w ∈ ⨆ D : ℤ, gradedPiece (G.shift 1) D := by
    rw [iSup_gradedPiece_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun w ↦ ReducedTensorWords.letter R A
      (reducedProjection R A ((curvedBarDifferential G m ∘ₗ curvedBarDifferential G m) w)) = 0)
    hw (fun D w hw ↦ ?_) (by simp) fun u v hu hv ↦ by simp only [map_add, hu, hv, add_zero]
  refine gradedPiece_induction (motive := fun w ↦ ReducedTensorWords.letter R A
      (reducedProjection R A ((curvedBarDifferential G m ∘ₗ curvedBarDifferential G m) w)) = 0)
    hw (fun n 𝒟 x hx _ ↦ ?_) (by simp)
    (fun u v _ _ hu hv ↦ by simp only [map_add, hu, hv, add_zero])
    fun a u _ hu ↦ by simp only [map_smul, hu, smul_zero]
  -- Record the letters and their unsuspended degrees as families indexed by `ℕ`.
  let y : ℕ → A := fun i ↦ if h : i < n then x ⟨i, h⟩ else 0
  let e : ℕ → ℤ := fun i ↦ if h : i < n then 𝒟 ⟨i, h⟩ + 1 else 0
  have hy : ∀ i < n, y i ∈ G.piece (e i) := fun i hi ↦ by
    simpa only [y, e, hi, dite_true, InternalGrading.shift_piece] using hx ⟨i, hi⟩
  have hxy : of R A n (PiTensorProduct.tprod R x) =
      of R A n (PiTensorProduct.tprod R fun i : Fin n ↦ y i) :=
    of_tprod_congr R A fun i ↦ by simp [y]
  rw [hxy, letter_reducedProjection_curvedBarDifferential_comp_self_of_tprod hm n e y hy,
    curvedSuspendedStasheffSum_eq_zero_iff]
  exact h n e y hy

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
      -𝒜.barDifferential (map ((𝒜.grading.shift 1).koszulTwist 1) w) := by
  have h := LinearMap.congr_fun (AInfinity.curvedBarDifferential_comp_map_koszulTwist_add
    𝒜.m_degree) w
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_right h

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

end CurvedAInfinityAlgebra

namespace AInfinityAlgebra

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]

/-- **The bar coderivation of an uncurved `A∞` algebra, regarded as a curved one, is its
coaugmented bar differential.** -/
@[simp]
theorem barDifferential_toCurvedAInfinityAlgebra (𝒜 : AInfinityAlgebra R A) :
    𝒜.toCurvedAInfinityAlgebra.barDifferential = 𝒜.coaugmentedBarDifferential := by
  rw [CurvedAInfinityAlgebra.barDifferential_def, AInfinity.curvedBarDifferential_eq_add,
    toCurvedAInfinityAlgebra_grading, toCurvedAInfinityAlgebra_m, 𝒜.m_zero,
    zero_apply, _root_.map_zero, add_zero, coaugmentedBarDifferential_def,
    barDifferential_def, (AInfinity.isSuspension_suspensionTaylor 𝒜.grading 𝒜.m).taylor_eq
      𝒜.taylor_isSuspension]

end AInfinityAlgebra

end TauCeti
