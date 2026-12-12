/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.AffineProd
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Theorem

/-!
# Finiteness of the two-variable S-unit equation

For nonzero coefficients `a` and `b` in a number field, there are only finitely many pairs
of S-units satisfying `a x + b y = 1`. Both the infinite places and the finite places in S
enter the application of the Subspace Theorem.

At each place, replace a coordinate form of maximal absolute value by the equation form
`a X + b Y`. Its value at a solution is one. The S-unit product formula then gives the
affine product `H(x, y)⁻¹` for the resulting system of two forms. There are finitely many
choices of system. A solution is determined by the line it spans, since the equation fixes
the value of the linear form on the solution to one.

## References

* J.-H. Evertse, *Notes on Diophantine Approximation*, Theorem 11.1.6 (Lang's theorem).
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press,
  2006, Theorem 7.4.2.
-/

public section

open Finset Height IsDedekindDomain Module _root_.NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K]

/-- Replace the coordinate form at `j` by the equation form. -/
private def twoVariableForms (a b : K) (j : Fin 2) : Fin 2 → Dual K (Fin 2 → K) :=
  Function.update LinearMap.proj j (dotProductEquiv K (Fin 2) ![a, b])

private theorem linearIndependent_twoVariableForms (a b : Kˣ) (j : Fin 2) :
    LinearIndependent K (twoVariableForms (a : K) (b : K) j) := by
  let e := Pi.basisFun K (Fin 2)
  let l := dotProductEquiv K (Fin 2) ![(a : K), (b : K)]
  have hproj : ⇑e.dualBasis = LinearMap.proj := by
    funext i
    ext x
    simp [e]
  have hcoeff : e.dualBasis.repr l j ≠ 0 := by
    rw [Basis.dualBasis_repr]
    fin_cases j <;> simp [e, l, dotProduct, Fin.sum_univ_two, Pi.basisFun_apply]
  have hind := e.dualBasis.linearIndependent.update j l
    ⟨1, one_mem _, e.dualBasis.repr l, mem_nonZeroDivisors_iff_ne_zero.mpr hcoeff,
      by rw [one_smul, Basis.linearCombination_repr]⟩
  simpa only [hproj, l, twoVariableForms] using hind

private theorem prod_twoVariableForms {a b : K} {u : Fin 2 → Kˣ}
    (heq : a * (u 0 : K) + b * (u 1 : K) = 1) (v : AbsoluteValue K ℝ)
    {j : Fin 2} (hj : v (u j : K) = ⨆ i, v (u i : K)) :
    ∏ i, v (twoVariableForms a b j i (fun k ↦ (u k : K))) =
      v ((u 0 * u 1 : Kˣ) : K) / (⨆ i, v (u i : K)) := by
  rw [← hj, Fin.prod_univ_two, Units.val_mul, map_mul]
  fin_cases j <;> simp [twoVariableForms, dotProduct, Fin.sum_univ_two, heq]

variable [NumberField K]

private theorem affineProd_twoVariableForms
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a b : K) (u : Fin 2 → Kˣ)
    (hu : ∀ i, u i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (heq : a * (u 0 : K) + b * (u 1 : K) = 1) (j : AbsoluteValue K ℝ → Fin 2)
    (hInf : ∀ v : InfinitePlace K, v (u (j v.val) : K) = ⨆ i, v (u i : K))
    (hFin : ∀ v ∈ S, FinitePlace.mk v (u (j (FinitePlace.mk v).val) : K) =
      ⨆ i, FinitePlace.mk v (u i : K)) :
    affineProd S id (fun v ↦ twoVariableForms a b (j v)) (fun i ↦ (u i : K)) =
      (mulHeight (fun i ↦ (u i : K)))⁻¹ := by
  have h0 : (fun i ↦ (u i : K)) ≠ 0 := fun h ↦ (u 0).ne_zero (congrFun h 0)
  have hunit (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) (i : Fin 2) :
      FinitePlace.mk v (u i : K) = 1 :=
    (Set.mem_unit_iff_finitePlace _ _).mp (hu i) v hv
  have hH := mulHeight_eq_prod_of_forall_iSup_eq_one S h0 fun v hv ↦ by
    simp only [hunit v hv, ciSup_const]
  have hp := prod_abs_eq_one_of_mem_unit S (mul_mem (hu 0) (hu 1))
  simp only [affineProd_def, id_eq, Algebra.algebraMap_self_apply]
  calc
    _ = (∏ v : InfinitePlace K,
          (v ((u 0 * u 1 : Kˣ) : K) / (⨆ i, v (u i : K))) ^ v.mult) *
        ∏ v ∈ S, FinitePlace.mk v ((u 0 * u 1 : Kˣ) : K) /
          (⨆ i, FinitePlace.mk v (u i : K)) := by
      congr 1
      · exact prod_congr rfl fun v _ ↦
          congrArg (· ^ v.mult) (prod_twoVariableForms heq v.val (hInf v))
      · exact prod_congr rfl fun v hv ↦
          prod_twoVariableForms heq (FinitePlace.mk v).val (hFin v hv)
    _ = _ := by
      rw [← one_div]
      simp only [div_pow, prod_div_distrib, div_mul_div_comm, hp, ← hH]

private theorem exists_finset_submodule_of_unitEquation
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a b : Kˣ) :
    ∃ T : Finset (Submodule K (Fin 2 → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ u : Fin 2 → Kˣ, (∀ i, u i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
        (a : K) * u 0 + (b : K) * u 1 = 1 → ∃ W ∈ T, (fun i ↦ (u i : K)) ∈ W := by
  classical
  -- Only the choices at the selected places enter the product, so the systems form a finite family.
  let Sfin := S.image (FinitePlace.mk (K := K))
  let P : Finset (AbsoluteValue K ℝ) :=
    (univ : Finset (InfinitePlace K)).image (fun v ↦ v.val) ∪ Sfin.image (fun v ↦ v.val)
  let extend (j : P → Fin 2) (v : AbsoluteValue K ℝ) := if h : v ∈ P then j ⟨v, h⟩ else 0
  have hcover (j : P → Fin 2) :=
    exists_finset_submodule_of_approxProd_le univ Sfin
      (fun v ↦ twoVariableForms (a : K) (b : K) (extend j v))
      (fun _ _ ↦ linearIndependent_twoVariableForms a b _)
      (fun _ _ ↦ linearIndependent_twoVariableForms a b _) (zero_lt_one (α := ℝ))
  choose T hproper hT using hcover
  refine ⟨univ.biUnion T, ?_, fun u hu heq ↦ ?_⟩
  · intro W hW
    obtain ⟨j, -, hj⟩ := mem_biUnion.mp hW
    exact hproper j W hj
  choose j hj using fun v : P ↦
    exists_eq_ciSup_of_finite (f := fun i : Fin 2 ↦ v.val (u i : K))
  have hmax {v : AbsoluteValue K ℝ} (hv : v ∈ P) :
      v (u (extend j v) : K) = ⨆ i, v (u i : K) := by
    simpa only [extend, dite_eq_left hv] using hj ⟨v, hv⟩
  have hAffine := affineProd_twoVariableForms S (a : K) (b : K) u hu heq (extend j)
    (fun v ↦ hmax (mem_union_left _ (mem_image_of_mem _ (mem_univ v))))
    (fun v hv ↦ hmax (mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ hv))))
  have hInt (i : Fin 2) : (u i : K) ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K :=
    (Set.unitEquivUnitsInteger _ _ ⟨u i, hu i⟩).val.property
  have hApprox := approxProd_le_of_affineProd_le S id
    (fun v ↦ twoVariableForms (a : K) (b : K) (extend j v)) hInt (ε := 1)
    (by rw [hAffine, Real.rpow_neg_one])
  obtain ⟨W, hW, huW⟩ := hT j _ (fun h ↦ (u 0).ne_zero (congrFun h 0)) hApprox
  exact ⟨W, mem_biUnion.mpr ⟨j, mem_univ _, hW⟩, huW⟩

/-- The two-variable S-unit equation (Siegel, Mahler, Lang). For nonzero coefficients `a` and
`b`, only finitely many pairs of S-units over a number field satisfy `a x + b y = 1`. -/
theorem finite_setOf_unit_add_unit_eq_one (S : Finset (HeightOneSpectrum (𝓞 K))) (a b : Kˣ) :
    {p : Kˣ × Kˣ | p.1 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      p.2 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      (a : K) * p.1 + (b : K) * p.2 = 1}.Finite := by
  classical
  obtain ⟨T, hproper, hT⟩ := exists_finset_submodule_of_unitEquation S a b
  let vec (p : Kˣ × Kˣ) : Fin 2 → K := fun i ↦ ↑(![p.1, p.2] i)
  refine Set.Finite.of_injOn (f := fun p ↦ K ∙ vec p) ?_ ?_ T.finite_toSet
  · rintro p ⟨h₁, h₂, hEq⟩
    obtain ⟨W, hW, hpW⟩ := hT ![p.1, p.2] (fun i ↦ by fin_cases i <;> assumption) hEq
    have hp0 : vec p ≠ 0 := fun h ↦ p.1.ne_zero (congrFun h 0)
    have hle : K ∙ vec p ≤ W := (Submodule.span_singleton_le_iff_mem _ _).mpr hpW
    have hdim : finrank K W < 2 := by
      simpa using Submodule.finrank_lt (hproper W hW)
    have hspan := Submodule.eq_of_le_of_finrank_le hle (by
      rw [finrank_span_singleton hp0]
      omega)
    simpa only [hspan, mem_coe] using hW
  · rintro p ⟨-, -, hp⟩ q ⟨-, -, hq⟩ heq
    have hline : K ∙ vec p = K ∙ vec q := heq
    have hmem : vec q ∈ K ∙ vec p := hline.symm ▸ Submodule.mem_span_singleton_self (vec q)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    let l := dotProductEquiv K (Fin 2) ![(a : K), (b : K)]
    have hp' : l (vec p) = 1 := by simpa [l, vec, dotProduct, Fin.sum_univ_two] using hp
    have hq' : l (vec q) = 1 := by simpa [l, vec, dotProduct, Fin.sum_univ_two] using hq
    have hc1 : c = 1 := by
      simpa only [map_smul, hp', hq', smul_eq_mul, mul_one] using congrArg l hc
    rw [hc1, one_smul] at hc
    exact Prod.ext (Units.ext (congrFun hc 0)) (Units.ext (congrFun hc 1))

end TauCeti.NumberField
