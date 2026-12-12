/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Free.Enveloping
public import TauCeti.Algebra.Lie.Subalgebra.LieSpan
public import TauCeti.Algebra.Lie.UniversalEnveloping.Dynkin
import Mathlib.Algebra.Lie.Graded

/-!
# Dynkin–Specht–Wever bracketing for free Lie algebras

In the enveloping algebra of a free Lie algebra, the right Dynkin operator sends
a nonempty associative word in the generators to its right-normed Lie bracket.
On the image of the homogeneous Lie piece of degree `n`, it acts as multiplication
by `n`. This is the Dynkin–Specht–Wever identity used to read Lie polynomials
from associative series such as the logarithm of a product of exponentials.

The construction uses the Euler derivation for the word-length grading and
the antipode convolution from
`TauCeti.HopfAlgebra.dynkinOperator`. The antipode converts the left-normed
convolution recurrence to the right-normed convention. Dividing by the length
in each positive degree gives `truncatedDynkinBracketing`, which recovers Lie
elements modulo the discarded degrees.

## References

* C. Reutenauer, *Free Lie Algebras*, Oxford University Press (1993), Theorem 1.4(v).
* The use of the Euler derivation with antipode convolution follows
  `Mei/Algebra/Lie/UniversalEnveloping/Dynkin/Reconstruction.lean` in
  [Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
-/

public section

namespace TauCeti.FreeLieAlgebra

open _root_.FreeLieAlgebra (of)
open _root_.UniversalEnvelopingAlgebra (ι)
open TauCeti.UniversalEnvelopingAlgebra (envelopingDerivation isPrimitiveElem_ι)

variable (R : Type*) [CommRing R] (S : Type*)

local notation "F" => _root_.FreeLieAlgebra R S
local notation "U" => _root_.UniversalEnvelopingAlgebra R F
local notation "ε" => Bialgebra.counitAlgHom R U
local notation "antip" => _root_.HopfAlgebraStruct.antipode R (A := U)
local notation "E" => LieDerivation.ofGrading (homogeneousSubmodule R S) (Nat.castAddMonoidHom R)
local notation "Y" => envelopingDerivation R F E

-- The canonical inclusion takes Lie brackets to associative commutators.
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The right Dynkin operator for the word-length grading, sending associative words
to right-normed brackets of free generators. -/
noncomputable def dynkinBracketing : U →ₗ[R] U :=
  -((TauCeti.HopfAlgebra.dynkinOperator Y).comp antip)

/-- The right Dynkin operator kills the empty word. -/
@[simp]
theorem dynkinBracketing_one : dynkinBracketing R S 1 = 0 := by
  simp [dynkinBracketing]

/-- On homogeneous Lie elements, right Dynkin bracketing acts by the word length. -/
theorem dynkinBracketing_ι_of_mem {n : ℕ} {x : F} (hx : x ∈ homogeneousSubmodule R S n) :
    dynkinBracketing R S (ι R x) = n • ι R x := by
  have hp := isPrimitiveElem_ι R F x
  rw [dynkinBracketing, LinearMap.neg_apply, LinearMap.comp_apply, hp.antipode_eq_neg,
    map_neg, neg_neg, TauCeti.HopfAlgebra.dynkinOperator_of_isPrimitiveElem _ hp,
    TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_ι,
    LieDerivation.ofGrading_apply_apply _ _ hx]
  rw [map_smul]
  exact Nat.cast_smul_eq_nsmul R n _

/-- The right Dynkin operator fixes each free generator in the enveloping algebra. -/
-- Apply this rule before `UniversalEnvelopingAlgebra.ι_apply` rewrites the input.
@[simp↓]
theorem dynkinBracketing_ι_of (s : S) :
    dynkinBracketing R S (ι R (of R s)) = ι R (of R s) := by
  simpa only [one_nsmul] using dynkinBracketing_ι_of_mem R S (of_mem_homogeneousSubmodule_one R s)

/-- On an input with zero counit, left multiplication by the image of a Lie element
becomes bracketing with that image under the right Dynkin operator. -/
theorem dynkinBracketing_ι_mul (x : F) (a : U) (ha : ε a = 0) :
    dynkinBracketing R S (ι R x * a) = ⁅ι R x, dynkinBracketing R S a⁆ := by
  have hp := isPrimitiveElem_ι R F x
  have hc : Coalgebra.counit (R := R) (antip a) = 0 := by simpa using ha
  simp only [dynkinBracketing, LinearMap.neg_apply, LinearMap.comp_apply,
    _root_.HopfAlgebra.antipode_mul_antidistrib, hp.antipode_eq_neg, mul_neg, map_neg, neg_neg,
    TauCeti.HopfAlgebra.dynkinOperator_mul_primitive _ _ hp, hc, zero_smul, add_zero,
    Ring.lie_def, neg_mul]
  rw [neg_sub_neg]

/-- On a nonempty associative word, the right Dynkin operator brackets the letters
from the right. The trailing letter is `s`. -/
theorem dynkinBracketing_list_prod_mul_ι_of (s : S) (w : List S) :
    dynkinBracketing R S ((w.map (ι R ∘ of R)).prod * ι R (of R s)) =
      ι R (rightNormedBracket (of R) s w) := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul, rightNormedBracket_nil, dynkinBracketing_ι_of]
  | cons t w ih =>
    rw [List.map_cons, List.prod_cons, Function.comp_apply, mul_assoc,
      dynkinBracketing_ι_mul R S (of R t) _ (by simp), ih,
      rightNormedBracket_cons, LieHom.map_lie]

section Rational

variable {R} [Algebra ℚ R]

local notation "𝒰" => TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule
  (homogeneousSubmodule R S)
local notation "J" => HopfIdeal.toIdeal (HopfIdeal.augmentation R U)

/-- Apply the right Dynkin operator to each component through degree `c` and divide
its value in each positive degree by the degree. -/
noncomputable def truncatedDynkinBracketing (c : ℕ) : U →ₗ[R] U :=
  ∑ n ∈ Finset.range (c + 1), algebraMap ℚ R (n : ℚ)⁻¹ •
    (dynkinBracketing R S).comp (GradedAlgebra.proj 𝒰 n)

/-- On a homogeneous input of positive degree through the cutoff, the normalized operator
divides the bracket by the degree. Degree zero and degrees above the cutoff contribute zero. -/
theorem truncatedDynkinBracketing_of_mem (c : ℕ) {n : ℕ} {a : U} (ha : a ∈ 𝒰 n) :
    truncatedDynkinBracketing S c a =
      if n ≤ c then algebraMap ℚ R (n : ℚ)⁻¹ • dynkinBracketing R S a else 0 := by
  have hoff (i : ℕ) (hi : i ≠ n) : GradedAlgebra.proj 𝒰 i a = 0 := by
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne 𝒰 ha hi.symm]
  simp only [truncatedDynkinBracketing, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range_succ_iff.mpr h)]
    · simp [DirectSum.decompose_of_mem_same 𝒰 ha]
    · intro i _ hi
      simp only [hoff i hi, map_zero, smul_zero]
  · apply Finset.sum_eq_zero
    intro i hi
    have hne : i ≠ n := by
      rintro rfl
      exact h (Finset.mem_range_succ_iff.mp hi)
    simp only [hoff i hne, map_zero, smul_zero]

/-- The length-zero word contributes zero to normalized bracketing. -/
@[simp]
theorem truncatedDynkinBracketing_one (c : ℕ) :
    truncatedDynkinBracketing S c (1 : U) = 0 := by
  rw [truncatedDynkinBracketing_of_mem S c (SetLike.one_mem_graded 𝒰)]
  simp

/-- In a retained nonempty word, normalized bracketing divides the right-normed
bracket by the word's length. Words above the cutoff contribute zero. -/
theorem truncatedDynkinBracketing_list_prod_mul_ι_of (c : ℕ) (s : S) (w : List S) :
    truncatedDynkinBracketing S c ((w.map (ι R ∘ of R)).prod * ι R (of R s)) =
      if w.length + 1 ≤ c then
        algebraMap ℚ R ((w.length + 1 : ℕ) : ℚ)⁻¹ • ι R (rightNormedBracket (of R) s w)
      else 0 := by
  have h (t : S) : ι R (of R t) ∈ 𝒰 1 :=
    TauCeti.UniversalEnvelopingAlgebra.ι_mem_homogeneousSubmodule (homogeneousSubmodule R S)
      (of_mem_homogeneousSubmodule_one R t)
  have hw : (w.map (ι R ∘ of R)).prod ∈ 𝒰 w.length := by
    simpa using
      SetLike.list_prod_map_mem_graded (A := 𝒰) w (fun _ => 1) (ι R ∘ of R) (fun t _ => h t)
  rw [truncatedDynkinBracketing_of_mem S c (SetLike.mul_mem_graded hw (h s)),
    dynkinBracketing_list_prod_mul_ι_of]

/-- The normalized bracketing depends only on the class of its argument modulo the
`(c + 1)`-st power of the augmentation ideal. -/
theorem truncatedDynkinBracketing_eq_of_mk_eq (c : ℕ) {a b : U}
    (h : Ideal.Quotient.mk (J ^ (c + 1)) a = Ideal.Quotient.mk (J ^ (c + 1)) b) :
    truncatedDynkinBracketing S c a = truncatedDynkinBracketing S c b := by
  have hmem : a - b ∈ J ^ (c + 1) := Ideal.Quotient.eq.mp h
  rw [← sub_eq_zero, ← map_sub]
  simp only [truncatedDynkinBracketing, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [GradedAlgebra.proj_apply, (mem_augmentation_pow_iff R S).mp hmem i (Finset.mem_range.mp hi),
    map_zero, smul_zero]

private theorem mk_truncatedDynkinBracketing_ι_of_mem (c : ℕ) {n : ℕ} {x : F}
    (hx : x ∈ homogeneousSubmodule R S n) :
    Ideal.Quotient.mk (J ^ (c + 1)) (truncatedDynkinBracketing S c (ι R x)) =
      Ideal.Quotient.mk (J ^ (c + 1)) (ι R x) := by
  have hi := TauCeti.UniversalEnvelopingAlgebra.ι_mem_homogeneousSubmodule
    (homogeneousSubmodule R S) hx
  rw [truncatedDynkinBracketing_of_mem S c hi]
  split_ifs with h
  · rcases n with _ | n
    · have hzero : x = 0 := by simpa only [homogeneousSubmodule_zero, Submodule.mem_bot] using hx
      simp [hzero]
    · rw [dynkinBracketing_ι_of_mem R S hx, ← Nat.cast_smul_eq_nsmul R, smul_smul,
        ← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ (by positivity),
        map_one, one_smul]
  · have hmem : ι R x ∈ J ^ (c + 1) :=
      (mem_augmentation_pow_iff R S).2 fun i hlt => by
        rw [DirectSum.decompose_of_mem_ne 𝒰 hi (by omega : n ≠ i)]
    rw [map_zero, Ideal.Quotient.eq_zero_iff_mem.mpr hmem]

/-- Normalized bracketing fixes a Lie element modulo the discarded degrees. -/
theorem mk_truncatedDynkinBracketing_ι (c : ℕ) (x : F) :
    Ideal.Quotient.mk (J ^ (c + 1)) (truncatedDynkinBracketing S c (ι R x)) =
      Ideal.Quotient.mk (J ^ (c + 1)) (ι R x) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose (homogeneousSubmodule R S) x]
  conv_rhs => rw [← DirectSum.sum_support_decompose (homogeneousSubmodule R S) x]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    mk_truncatedDynkinBracketing_ι_of_mem S c (DirectSum.decompose _ x i).property

end Rational

end TauCeti.FreeLieAlgebra
