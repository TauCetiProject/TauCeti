/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Polynomial.Cubic.ProjectiveZeros.Basic
import Mathlib.RingTheory.Localization.Integer
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Algebra.Polynomial.Cubic.BinaryForm

/-!
# Projective zeros over a fraction field

Let `R` be an integral domain with fraction field `K` and `f` a binary cubic form over `R`. A zero
of `f` on the projective line `ℙ¹(K)` can be scaled to a nonzero zero in `R²` by clearing
denominators, and conversely. Hence `f` has no projective zero over `K` exactly when `f(x, y) ≠ 0`
for every nonzero `(x, y) ∈ R²`; over `R = ℤ`, these are the integral forms without a rational
linear factor.

## Main results

* `Cubic.projectiveZeros_map_eq_empty_iff`: a form over an integral domain has no projective zero
  over the fraction field iff it has no nonzero zero over the domain.
-/

public section

namespace Cubic

/-- **Projective zeros over the fraction field.** A binary cubic form over an integral domain `R`
has no zero on the projective line over the fraction field `K` iff it has no nonzero zero in
`R²`: a zero over `K` becomes an integral zero after clearing denominators. -/
theorem projectiveZeros_map_eq_empty_iff {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] {P : Cubic R} :
    (P.map (algebraMap R K)).projectiveZeros = ∅ ↔
      ∀ v : Fin 2 → R, v ≠ 0 → MvPolynomial.eval v (P.toPoly.homogenize 3) ≠ 0 := by
  have : IsDomain R :=
    (IsFractionRing.isDomain_iff_isField (R := R) (K := K)).mpr (Field.toIsField K)
  have heval (v : Fin 2 → R) : MvPolynomial.eval (algebraMap R K ∘ v)
      ((P.map (algebraMap R K)).toPoly.homogenize 3) =
        algebraMap R K (MvPolynomial.eval v (P.toPoly.homogenize 3)) := by
    simp [eval_homogenize_toPoly, map_a, map_b, map_c, map_d]
  have hinj := IsFractionRing.injective R K
  refine ⟨fun h v hv hzero ↦ ?_, fun h ↦ Set.eq_empty_of_forall_notMem fun z hz ↦ ?_⟩
  · have hv' : algebraMap R K ∘ v ≠ 0 := fun h0 ↦ hv <| funext fun i ↦
      hinj (by simpa using congr_fun h0 i)
    have hmem := (mk_mem_projectiveZeros_iff _ hv').mpr (by rw [heval, hzero, map_zero])
    simp [h] at hmem
  -- Clear the denominators of a representative of `z`.
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ z.rep
  choose w hw using fun i ↦ hc i (Finset.mem_univ i)
  have hwv : algebraMap R K ∘ w = (c : R) • z.rep := funext fun i ↦ hw i
  have hc0 : algebraMap R K c ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors c.property
  refine h w (fun hw0 ↦ z.rep_ne_zero ?_) (hinj ?_)
  · have := congr_fun hwv
    funext i
    simpa [hw0, Algebra.smul_def, hc0] using (this i).symm
  · rw [map_zero, ← heval, hwv, ← algebraMap_smul K (c : R) z.rep,
      ((P.map (algebraMap R K)).toPoly.isHomogeneous_homogenize).eval_smul,
      (mem_projectiveZeros_iff_eval_rep z).mp hz, mul_zero]

end Cubic
