/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger

import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.Data.Int.GCD
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.AffineProd
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Theorem

/-!
# Finiteness of the two-variable S-unit equation

Given a finite set `S` of finite places of a number field, `finite_setOf_unit_add_unit_eq_one`
shows that there are finitely many pairs `(x, y)` satisfying `a x + b y = 1` for which both
coordinates have absolute value one at every finite place outside `S`. The coefficients `a`
and `b` can be any nonzero elements of the number field.

Siegel's identity reduces the simultaneous S-unit conditions on three pairwise nonproportional
linear forms to this equation. The resulting finiteness theorem for primitive integer pairs is
`finite_setOf_isCoprime_linear_mem_unit`.

## References

* J.-H. Evertse, *Notes on Diophantine Approximation*, Theorem 11.1.6 (Lang's theorem).
* Zannier's largest-coordinate argument, as presented by E. Bombieri and W. Gubler,
  *Heights in Diophantine Geometry*, Cambridge University Press, 2006, proof of Theorem 7.4.2.
-/

public section

open Finset Height IsDedekindDomain Module _root_.NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K]

/-- Replace the coordinate form at `j` by the equation form. This is the coordinate-replacement
case of `TauCeti.unitEquationForms` in two variables with arbitrary coefficients. -/
private def twoVariableForms (a b : K) (j : Fin 2) : Fin 2 → Dual K (Fin 2 → K) :=
  Function.update LinearMap.proj j (dotProductEquiv K (Fin 2) ![a, b])

private theorem twoVariableEquation_apply (a b : K) (x : Fin 2 → K) :
    dotProductEquiv K (Fin 2) ![a, b] x = a * x 0 + b * x 1 := by
  simp [dotProductEquiv_apply_apply, dotProduct, Fin.sum_univ_two]

private theorem linearIndependent_twoVariableForms (a b : Kˣ) (j : Fin 2) :
    LinearIndependent K (twoVariableForms (a : K) (b : K) j) := by
  unfold twoVariableForms
  apply Dual.linearIndependent_update_proj
  rw [dotProductEquiv_apply_apply, dotProduct_single_one]
  fin_cases j <;> simp

private theorem prod_twoVariableForms {a b : K} {u : Fin 2 → Kˣ}
    (heq : a * (u 0 : K) + b * (u 1 : K) = 1) (v : AbsoluteValue K ℝ)
    {j : Fin 2} (hj : v (u j : K) = ⨆ i, v (u i : K)) :
    ∏ i, v (twoVariableForms a b j i (fun k ↦ (u k : K))) =
      v ((u 0 * u 1 : Kˣ) : K) / (⨆ i, v (u i : K)) := by
  -- Express evaluation as composition so `Function.comp_update` applies inside the product.
  change (∏ i, ((fun l : Dual K (Fin 2 → K) ↦ v (l (fun k ↦ (u k : K)))) ∘
    twoVariableForms a b j) i) = _
  rw [twoVariableForms, Function.comp_update, prod_update_of_mem (mem_univ j)]
  simp only [Function.comp_apply, LinearMap.proj_apply, twoVariableEquation_apply, heq, map_one,
    one_mul, sdiff_singleton_eq_erase]
  have hprod : (∏ i, v (u i : K)) = v ((u 0 * u 1 : Kˣ) : K) := by
    rw [Fin.prod_univ_two, Units.val_mul, map_mul]
  rw [← hj, ← hprod,
    ← prod_erase_mul univ (fun i ↦ v (u i : K)) (mem_univ j),
    mul_div_cancel_right₀ _ ((map_ne_zero v).mpr (u j).ne_zero)]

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
      · refine prod_congr rfl fun v _ ↦ ?_
        simpa only [InfinitePlace.coe_apply] using
          congrArg (· ^ v.mult) (prod_twoVariableForms heq v.val (hInf v))
      · refine prod_congr rfl fun v hv ↦ ?_
        simpa only [FinitePlace.coe_apply] using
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
  let extend (j : P → Fin 2) := Function.extend Subtype.val j (fun _ ↦ 0)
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
    simpa only [extend, Subtype.val_injective.extend_apply j _ ⟨v, hv⟩] using hj ⟨v, hv⟩
  have hAffine := affineProd_twoVariableForms S (a : K) (b : K) u hu heq (extend j)
    (fun v ↦ by
      simpa only [InfinitePlace.coe_apply] using
        hmax (mem_union_left _ (mem_image_of_mem _ (mem_univ v))))
    (fun v hv ↦ by
      simpa only [FinitePlace.coe_apply] using
        hmax (mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ hv))))
  have hInt (i : Fin 2) : (u i : K) ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K :=
    fun v hv ↦ (hu i v hv).le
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
  have hvec₀ (p : Kˣ × Kˣ) : vec p 0 = (p.1 : K) := by simp [vec]
  have hvec₁ (p : Kˣ × Kˣ) : vec p 1 = (p.2 : K) := by simp [vec]
  have hne (p : Kˣ × Kˣ) : vec p ≠ 0 := fun h ↦
    p.1.ne_zero (by simpa only [hvec₀, Pi.zero_apply] using congrFun h 0)
  refine Set.Finite.of_injOn (f := fun p ↦ K ∙ vec p) ?_ ?_ T.finite_toSet
  · rintro p ⟨h₁, h₂, hEq⟩
    obtain ⟨W, hW, hpW⟩ := hT ![p.1, p.2]
      (by simpa only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
        And.intro h₁ h₂)
      (by simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hEq)
    have hle : K ∙ vec p ≤ W := (Submodule.span_singleton_le_iff_mem _ _).mpr hpW
    have hmin := Submodule.finrank_mono hle
    rw [finrank_span_singleton (hne p)] at hmin
    have hdim : finrank K W < 2 := by
      simpa using Submodule.finrank_lt (hproper W hW)
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one (by omega) hpW (hne p)
    simpa only [hspan, mem_coe] using hW
  · rintro p ⟨-, -, hp⟩ q ⟨-, -, hq⟩ heq
    have hline : K ∙ vec p = K ∙ vec q := heq
    let l := dotProductEquiv K (Fin 2) ![(a : K), (b : K)]
    have hp' : l (vec p) = 1 := by simpa only [l, twoVariableEquation_apply, hvec₀, hvec₁] using hp
    have hq' : l (vec q) = 1 := by simpa only [l, twoVariableEquation_apply, hvec₀, hvec₁] using hq
    let x := Projectivization.mk K (vec p) (hne p)
    have hx : x.submodule = K ∙ vec p := Projectivization.submodule_mk _ _
    have hpMem : vec p ∈ x.submodule := hx ▸ Submodule.mem_span_singleton_self (vec p)
    have hqMem : vec q ∈ x.submodule := by
      rw [hx, hline]
      exact Submodule.mem_span_singleton_self (vec q)
    have hvec : vec p = vec q :=
      (Projectivization.eq_normalizedRep_of_mem_submodule hpMem hp').trans
        (Projectivization.eq_normalizedRep_of_mem_submodule hqMem hq').symm
    exact Prod.ext (Units.ext (by simpa only [hvec₀] using congrFun hvec 0))
      (Units.ext (by simpa only [hvec₁] using congrFun hvec 1))

/-- For three pairwise nonproportional binary linear forms over a number field, only finitely
many coprime integer pairs give S-unit values for all three forms. -/
theorem finite_setOf_isCoprime_linear_mem_unit (D : Finset (HeightOneSpectrum (𝓞 K)))
    {k l m : K × K} (hkl : k.1 * l.2 - k.2 * l.1 ≠ 0)
    (hkm : k.1 * m.2 - k.2 * m.1 ≠ 0) (hml : m.1 * l.2 - m.2 * l.1 ≠ 0) :
    {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧ ∀ r ∈ ({k, l, m} : Set (K × K)),
      ∃ u : Kˣ, u ∈ (D : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
        (u : K) = r.1 * p.1 + r.2 * p.2}.Finite := by
  let a := Units.mk0 _ (div_ne_zero hml hkl)
  let b := Units.mk0 _ (div_ne_zero hkm hkl)
  -- The first ratio determines the primitive pair up to simultaneous negation.
  have fiber (t : K) : {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧
      k.1 * p.1 + k.2 * p.2 = t * (m.1 * p.1 + m.2 * p.2)}.Finite := by
    by_contra h
    obtain ⟨p, hp⟩ := Set.Infinite.nonempty h
    refine h (((Set.finite_singleton (-p)).insert p).subset fun q hq ↦ ?_)
    have he : p.1 * q.2 = p.2 * q.1 := by
      have h : (p.1 : K) * q.2 = (p.2 : K) * q.1 := by
        apply mul_left_cancel₀ hkm
        linear_combination (m.1 * q.1 + m.2 * q.2) * hp.2 - (m.1 * p.1 + m.2 * p.2) * hq.2
      exact_mod_cast h
    rcases Int.eq_or_eq_neg_of_isCoprime_mul_eq hp.1 hq.1 he with h | h
    · exact .inl (Prod.ext h.1 h.2)
    · exact .inr (Prod.ext h.1 h.2)
  refine ((finite_setOf_unit_add_unit_eq_one D a b).biUnion
    (fun u _ ↦ fiber (u.1 : K))).subset ?_
  rintro p ⟨hp, hu⟩
  obtain ⟨x, hx, ex⟩ := hu k (by simp)
  obtain ⟨y, hy, ey⟩ := hu l (by simp)
  obtain ⟨z, hz, ez⟩ := hu m (by simp)
  refine Set.mem_iUnion₂.mpr ⟨(x / z, y / z), ⟨div_mem hx hz, div_mem hy hz, ?_⟩, hp, ?_⟩
  · -- Siegel's identity, with determinants in place of differences of roots.
    simp only [a, b, Units.val_mk0, Units.val_div_eq_div_val]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div,
      div_eq_one_iff_eq (mul_ne_zero hkl z.ne_zero),
      ex, ey, ez]
    ring
  · rw [Units.val_div_eq_div_val, ← ex, ← ez, div_mul_cancel₀ _ z.ne_zero]

end TauCeti.NumberField
