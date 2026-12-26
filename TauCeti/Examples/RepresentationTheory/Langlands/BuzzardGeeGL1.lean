/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Norm

/-!
# The Buzzard–Gee involution for split GL₁

Pull back the character `sign^m |·|^n` along the real Weil norm. Its algebraic extension
on the split Deligne torus is `A(x,y) = (xy)^n`. The dual coordinate of the involution
of Buzzard and Gee (Lemma 2.3.2) is `A(i,i) χ(j)`, giving respectively `1`, `-1` and `-1`
for the trivial, sign and absolute value characters. Evaluating at the real point instead
gives `A(i,-i) χ(j)`, which misses the sign contributed by an odd weight.
-/

noncomputable section

namespace TauCeti.ClassFieldTheory.WeilGroupReal

example (m n : ℤ) (i : ℂˣ) (hi : i ^ 2 = -1) :
    let χ := fun w ↦ Units.map (Complex.ofRealHom : ℝ →* ℂ)
      ((norm w / (absNorm w : ℝˣ)) ^ m * (absNorm w : ℝˣ) ^ n)
    let A := fun x y : ℂˣ ↦ (x * y) ^ n
    (∀ z : ℂˣ, χ (includeComplex z) = A z (star z)) ∧
      χ j = (-1) ^ m ∧ A i i * χ j = (-1) ^ (n + m) ∧ A i (-i) * χ j = (-1) ^ m := by
  intro χ A
  have hj : χ j = (-1) ^ m := by
    simp [χ, norm_j, absNorm_j, map_zpow]
  refine ⟨fun z ↦ ?_, hj, ?_, ?_⟩
  · have h : norm (includeComplex z) = (absNorm (includeComplex z) : ℝˣ) := by
      apply Units.ext
      simp [Complex.normSq_eq_norm_sq]
    simp only [χ, h, div_self', one_zpow, one_mul, map_zpow, A]
    congr 1
    apply Units.ext
    simp [Complex.mul_conj']
  · rw [hj, zpow_add]
    simp only [A, ← sq, hi]
  · rw [hj]
    simp [A, ← sq, hi]

end TauCeti.ClassFieldTheory.WeilGroupReal
