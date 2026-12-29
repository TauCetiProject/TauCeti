/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.Algebra.TwistedCommutator
public import TauCeti.GroupTheory.Coxeter.Hecke.DiagramAutomorphism
public import TauCeti.GroupTheory.Coxeter.ReductionPolynomial
import TauCeti.GroupTheory.Coxeter.StrongExchange
import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism.Length

/-!
# The twisted cocenter of an Iwahori–Hecke algebra

Let `(W, S)` be a Coxeter system and let `σ` be the automorphism of `W` induced by an automorphism
of its Coxeter diagram. It also acts on the Hecke algebra `H` with quadratic relations
`T_s² = c T_s + 1`, by `T_w ↦ T_{σ(w)}`. The **`σ`-twisted cocenter** of `H` is the quotient of `H`
by the span `[H, H]_σ` of the twisted commutators `x y - y σ(x)`. This file computes the classes of
the elements `T_w` in it, following He and Nie:

* if `s w σ(s)` has the length of `w`, then `T_w ≡ T_{s w σ(s)}`;
* if `s w σ(s)` is shorter than `w` by two, then `T_w ≡ c T_{s w} + T_{s w σ(s)}`.

Therefore `T_w ≡ ∑ x, f_x(c) T_x` for all reduction polynomials `f` of `w`, as defined in
`CoxeterSystem.HasReductionPolynomials`. The sum is over terminal elements `x`, those from which no
sequence of length-preserving conjugations `w ↦ s w σ(s)` leads to an element that such a
conjugation shortens. So the classes of the `T_x` with `x` terminal span the twisted cocenter. The
file does not address whether these classes are linearly independent once repetitions are removed.

The congruences are stated modulo the submodule `TauCeti.twistedCommutatorSubmodule`. The ring `R`
and the parameter `c` are arbitrary, and so is the Coxeter group.

## Main results

* `CoxeterMatrix.HeckeAlgebra.Tw_sModEq_of_mul_eq`: `T_x ≡ T_{x'}` if `x` and `x'` have the same
  length and `y x = x' σ(y)` for some `y` with `ℓ(y x) = ℓ(y) + ℓ(x)`.
* `CoxeterMatrix.HeckeAlgebra.Tw_sModEq_of_length_eq`,
  `CoxeterMatrix.HeckeAlgebra.Tw_sModEq_of_length_add_two`: the two congruences above.
* `CoxeterSystem.HasReductionPolynomials.Tw_sModEq`: the expansion of the class of `T_w` in terms
  of reduction polynomials.
* `CoxeterMatrix.HeckeAlgebra.exists_Tw_sModEq_of_hasReductionPath`: a reduction path from `w` to
  `x` with `n` steps `w ↦ s w` gives `T_w ≡ cⁿ T_x` up to a combination of the `T_v` whose
  coefficients are polynomials in `c` with coefficients in `ℕ`.
* `CoxeterMatrix.HeckeAlgebra.span_image_Tw_isTwistedTerminal_sup`: the elements `T_x` with `x`
  terminal span `H` modulo `[H, H]_σ`.

## References

* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), 1903–1927, §5.
* M. Geck and G. Pfeiffer, *Characters of Finite Coxeter Groups and Iwahori–Hecke Algebras*,
  OUP (2000), §8.2.
-/

public section

open CoxeterSystem Polynomial TauCeti

namespace CoxeterMatrix.HeckeAlgebra

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {R : Type*} [CommRing R] (c : R)
  (cs : CoxeterSystem M W) (e : B ≃ B) (he : ∀ i j, M (e i) (e j) = M i j)

local prefix:100 "ℓ " => cs.length

local notation "σ" => cs.diagramAut e he

/-- The twisted commutators of the Hecke algebra. -/
local notation "𝒞" => twistedCommutatorSubmodule R (RingHomClass.toRingHom (diagramAut c e he))

/-- **Strongly conjugate elements have the same class in the twisted cocenter.** If `x` and `x'`
have the same length and `y x = x' σ(y)` for some `y` with `ℓ(y x) = ℓ(y) + ℓ(x)`, then
`T_x ≡ T_{x'}` modulo twisted commutators. -/
theorem Tw_sModEq_of_mul_eq {x x' y : W} (h : y * x = x' * σ y) (hx : ℓ (y * x) = ℓ y + ℓ x)
    (hx' : ℓ x' = ℓ x) : Tw c cs x ≡ Tw c cs x' [SMOD 𝒞] := by
  refine sModEq_twistedCommutatorSubmodule_of_isUnit_of_mul_eq R (isUnit_Tw c cs y) ?_
  rw [RingHom.coe_coe, diagramAut_Tw, Tw_mul_Tw hx, Tw_mul_Tw, h]
  rw [← h, hx, hx', cs.length_diagramAut, add_comm]

/-- **Length-preserving conjugation by a simple reflection.** If `s w σ(s)` has the length of `w`,
then `T_w ≡ T_{s w σ(s)}` modulo twisted commutators. -/
theorem Tw_sModEq_of_length_eq {w : W} {i : B}
    (h : ℓ (cs.simple i * w * cs.simple (e i)) = ℓ w) :
    Tw c cs w ≡ Tw c cs (cs.simple i * w * cs.simple (e i)) [SMOD 𝒞] := by
  have hσ : σ (cs.simple i) = cs.simple (e i) := cs.diagramAut_simple e he i
  rcases cs.length_simple_mul w i with h₁ | h₁
  · exact Tw_sModEq_of_mul_eq c cs e he (y := cs.simple i) (by simp [hσ])
      (by rw [h₁, cs.length_simple, add_comm]) h
  rcases cs.length_mul_simple w (e i) with h₂ | h₂
  · refine (Tw_sModEq_of_mul_eq c cs e he (y := cs.simple i) ?_ ?_ h.symm).symm
    · simp [hσ, mul_assoc]
    · rw [mul_assoc, cs.simple_mul_simple_cancel_left, h₂, ← mul_assoc, h, cs.length_simple,
        add_comm]
  · rw [cs.simple_mul_eq_mul_simple_of_length_eq h (by omega), cs.simple_mul_simple_cancel_right]

/-- **Conjugation by a simple reflection that lowers the length.** If `s w σ(s)` is shorter than `w`
by two, then `T_w ≡ c T_{s w} + T_{s w σ(s)}` modulo twisted commutators. -/
theorem Tw_sModEq_of_length_add_two {w : W} {i : B}
    (h : ℓ (cs.simple i * w * cs.simple (e i)) + 2 = ℓ w) :
    Tw c cs w ≡ c • Tw c cs (cs.simple i * w) +
      Tw c cs (cs.simple i * w * cs.simple (e i)) [SMOD 𝒞] := by
  have h₁ := cs.length_simple_mul w i
  have h₂ := cs.length_mul_simple (cs.simple i * w) (e i)
  have key := mul_sModEq_mul_map R (RingHomClass.toRingHom (diagramAut c e he)) (T M c i)
    (Tw c cs (cs.simple i * w))
  rwa [RingHom.coe_coe, diagramAut_T,
    T_mul_Tw_of_not_isLeftDescent (cs.not_isLeftDescent_iff.mpr (by
      rw [cs.simple_mul_simple_cancel_left]; omega)), cs.simple_mul_simple_cancel_left,
    Tw_mul_T_of_isRightDescent (cs.isRightDescent_iff.mpr (by omega))] at key

/-- **The class of `T_w` in the twisted cocenter.** If `f` consists of reduction polynomials of `w`,
then `T_w ≡ ∑ x, f_x(c) T_x` modulo twisted commutators. -/
theorem _root_.CoxeterSystem.HasReductionPolynomials.Tw_sModEq {w : W} {f : W →₀ ℕ[X]}
    (h : cs.HasReductionPolynomials (σ : W →* W) w f) :
    Tw c cs w ≡ f.sum fun x p ↦ aeval c p • Tw c cs x [SMOD 𝒞] := by
  induction h with
  | of_isTwistedTerminal => simp
  | conj hw _ ih =>
    simp only [MonoidHom.coe_ofClass, cs.diagramAut_simple] at hw ih
    exact (Tw_sModEq_of_length_eq c cs e he hw).trans ih
  | @reduce w i _ _ hw hw' _ _ ihf ihg =>
    simp only [MonoidHom.coe_ofClass, cs.diagramAut_simple] at hw' ihg
    refine (Tw_sModEq_of_length_add_two c cs e he (i := i) (by omega)).trans ?_
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_smul]),
      Finsupp.sum_smul_index' (by simp)]
    refine .add ?_ ihg
    simpa [Finsupp.smul_sum, smul_smul] using ihf.smul c

/-- **A reduction path bounds the class of `T_w` from below.** If there is a reduction path from
`w` to `x` with `n` steps `w ↦ s w`, then modulo twisted commutators `T_w` is the sum of `cⁿ T_x`
and of a combination of the `T_v` whose coefficients are polynomials in `c` with coefficients in
`ℕ`. -/
theorem exists_Tw_sModEq_of_hasReductionPath {n : ℕ} {w x : W}
    (h : (σ : W →* W).HasReductionPath cs.length cs.simple n w x) :
    ∃ p : W →₀ ℕ[X],
      Tw c cs w ≡ c ^ n • Tw c cs x + p.sum fun v q ↦ aeval c q • Tw c cs v [SMOD 𝒞] := by
  have hσ i : ∃ j, (σ : W →* W) (cs.simple i) = cs.simple j := ⟨e i, by simp⟩
  obtain ⟨g, hg⟩ := cs.exists_hasReductionPolynomials (σ : W →* W) hσ x
  obtain ⟨p, hp⟩ := exists_hasReductionPolynomials_add hσ h hg
  refine ⟨p, (hp.Tw_sModEq c cs e he).trans ?_⟩
  rw [Finsupp.sum_add_index' (by simp) (by simp [add_smul]), Finsupp.sum_smul_index' (by simp)]
  refine .add ?_ .rfl
  simpa [Finsupp.smul_sum, smul_smul] using ((hg.Tw_sModEq c cs e he).smul (c ^ n)).symm

/-- **The elements `T_x` with `x` terminal span the Hecke algebra modulo twisted commutators.** -/
theorem span_image_Tw_isTwistedTerminal_sup :
    Submodule.span R (Tw c cs '' {x | (σ : W →* W).IsTwistedTerminal cs.length cs.simple x}) ⊔ 𝒞 =
      ⊤ := by
  rw [eq_top_iff, ← span_range_Tw c cs, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  obtain ⟨f, hf⟩ := cs.exists_hasReductionPolynomials (σ : W →* W) (fun i ↦ ⟨e i, by simp⟩) w
  have key := SModEq.sub_mem.mp (hf.Tw_sModEq c cs e he)
  rw [← sub_add_cancel (Tw c cs w) (f.sum fun x p ↦ aeval c p • Tw c cs x), add_comm]
  exact Submodule.add_mem_sup (Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨x, hf.isTwistedTerminal hx, rfl⟩)) key

end CoxeterMatrix.HeckeAlgebra
