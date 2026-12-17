/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Enriques.Incidence
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Representative
import TauCeti.LinearAlgebra.Matrix.IsometryMatrices.Basic

/-!
# The square of a two-section in the first ten-curve lattice

For the first configuration of Schröer, *There is no Enriques surface over the integers*,
§12, Proposition 12.2, a generating two-section of even square meets opposite forks of
the affine `D₈` fibre. After exchanging tips its class is `C₈* + n R* + F*`, where `n`
is its intersection with `R`. Its square is `2n`.

The discriminant class alone does not determine the square. We use the actual component
pairings and transport the vector by the integral basis change of `exists_matrix_tipSwap`.
The resulting square formula applies in the original numbering.
-/

public section

namespace TauCeti.EnriquesTenCurve

open IntegralLattice AffineDynkinType
open _root_.Matrix

/-- The full fibre, with the affine marks as multiplicities, is twice the half-fibre. -/
theorem sum_marks_smul_componentVector :
    ∑ i, (D 8).marks i • componentVector i = (2 : ℤ) • Pi.single 9 1 := by
  simp only [componentVector_def, marks_D_apply]
  decide +kernel

/-- In the labelling where the two-section meets `C₀` and `C₈`, its only nonzero
component pairing in the Gram basis is with `C₈`. Together with degree one against `F`
this determines the vector up to the coefficient of `R*`. -/
theorem eq_firstDualVector_add_of_normalized_incidence {x : Fin 10 → ℚ}
    (hx : ∀ i : Fin 8, firstLattice.form x (Pi.single (i.castAdd 2) 1) =
      if i = 7 then 1 else 0)
    (hF : firstLattice.form x (Pi.single 9 1) = 1) :
    x = firstDualVector 7 + firstLattice.form x (Pi.single 8 1) • firstDualVector 8 +
      firstDualVector 9 := by
  apply firstLattice.form_nondegenerate.1.injective
  refine (Pi.basisFun ℚ (Fin 10)).ext fun i ↦ ?_
  rw [Pi.basisFun_apply, firstLattice.isSymm.eq (_ + _) (Pi.single i 1)]
  simp only [map_add (firstLattice.form _), map_smul (firstLattice.form _), smul_eq_mul,
    form_firstDualVector]
  refine Fin.addCases (m := 8) (n := 2) ?_ ?_ i
  · intro j
    rw [hx]
    fin_cases j <;> norm_num [Pi.single_apply]
  · intro j
    fin_cases j <;> norm_num [Pi.single_apply, hF]

/-- The full square of `C₈* + n R* + F*` in the first lattice, using matrix (14). -/
@[simp] theorem norm_firstDualVector_add_smul_add (n : ℚ) :
    firstLattice.norm (firstDualVector 7 + n • firstDualVector 8 + firstDualVector 9) =
      2 * n := by
  rw [norm_apply]
  simp only [map_add (firstLattice.form _), map_smul (firstLattice.form _), smul_eq_mul,
    form_firstDualVector, Pi.add_apply, Pi.smul_apply, firstDualVector_apply]
  norm_num [firstGramTwiceInverse]
  ring

variable {a : Fin (D 8).nodes → ℕ}

/-- Pairing the full fibre with a vector of half-fibre degree one gives an incidence
vector of weighted degree two. -/
theorem mem_weightedDegreeVectors_two_of_form_componentVector {x : Fin 10 → ℚ}
    (hx : ∀ i, firstLattice.form x (fun j ↦ (componentVector i j : ℚ)) = a i)
    (hF : firstLattice.form x (Pi.single 9 1) = 1) :
    a ∈ (D 8).weightedDegreeVectors 2 := by
  have he : ∑ i, (D 8).marks i • (fun j ↦ (componentVector i j : ℚ)) =
      (2 : ℤ) • (Pi.single 9 1 : Fin 10 → ℚ) := by
    funext j
    have hj := congrFun sum_marks_smul_componentVector j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    simp only [zsmul_eq_mul]
    exact_mod_cast hj
  have h := congrArg (firstLattice.form x) he
  simp only [map_sum, map_zsmul, hx, hF] at h
  simp only [zsmul_eq_mul, mul_one] at h
  rw [mem_weightedDegreeVectors]
  exact_mod_cast h

-- Transform the vector by the inverse basis change. Since the integral matrix is an
-- involution, pairing the new vector with a component reads the old pairing at the swapped tip.
private theorem exists_norm_eq_of_tipSwap (x : Fin 10 → ℚ) (l r : Bool) :
    ∃ y, firstLattice.norm y = firstLattice.norm x ∧
      firstLattice.form y (Pi.single 8 1) = firstLattice.form x (Pi.single 8 1) ∧
      firstLattice.form y (Pi.single 9 1) = firstLattice.form x (Pi.single 9 1) ∧
      ∀ i, firstLattice.form y (fun j ↦ (componentVector i j : ℚ)) =
        firstLattice.form x (fun j ↦ (componentVector (tipSwap l r i) j : ℚ)) := by
  obtain ⟨P, hP, hc, hR, hF, hG, -⟩ := exists_matrix_tipSwap l r
  let f := Int.castRingHom ℚ
  let Q := P.map f
  have hQ : Q * Q = 1 := by simp [Q, ← Matrix.map_mul, hP]
  have hform (u v : Fin 10 → ℚ) :
      firstLattice.form (Q *ᵥ u) (Q *ᵥ v) = firstLattice.form u v := by
    rw [form_firstLattice_apply, form_firstLattice_apply]
    exact mulVec_dotProduct_mulVec_mulVec_of_mem_isometryMatrices
      (map_mem_isometryMatrices_map f (mem_isometryMatrices.mpr hG)) u v
  have hpair (v : Fin 10 → ℤ) :
      firstLattice.form (Q *ᵥ x) (fun j ↦ (v j : ℚ)) =
        firstLattice.form x (fun j ↦ ((P *ᵥ v) j : ℚ)) := by
    have hcast : (fun j ↦ ((P *ᵥ v) j : ℚ)) = Q *ᵥ (fun j ↦ (v j : ℚ)) :=
      funext (f.map_mulVec P v)
    rw [hcast, ← hform, mulVec_mulVec, hQ, one_mulVec]
  have hs := Pi.single_op (fun _ : Fin 10 ↦ Int.cast (R := ℚ)) (fun _ ↦ Int.cast_zero)
  refine ⟨Q *ᵥ x, (by rw [norm_apply, norm_apply, hform]), ?_, ?_, fun i ↦ ?_⟩
  · simpa only [hR, ← hs, Int.cast_one] using hpair (Pi.single 8 1)
  · simpa only [hF, ← hs, Int.cast_one] using hpair (Pi.single 9 1)
  · rw [hpair, hc]

/-- **The two-section square formula.** For any nonzero isotropic discriminant class in
the first lattice, a representative with nonnegative component pairings and half-fibre
degree one has square twice its pairing with `R`. No choice of fork labelling is needed. -/
theorem norm_eq_two_mul_form_of_incidence (x : firstLattice.dualCarrier)
    (hx : ∀ i, firstLattice.form x (fun j ↦ (componentVector i j : ℚ)) = a i)
    (hF : firstLattice.form x (Pi.single 9 1) = 1)
    (hne : (Submodule.Quotient.mk x : firstLattice.DiscriminantGroup) ≠ 0)
    (hq : firstLattice.discriminantQuadraticMap isEven_firstLattice
      (Submodule.Quotient.mk x) = 0) :
    firstLattice.norm x = 2 * firstLattice.form x (Pi.single 8 1) := by
  have ha := mem_weightedDegreeVectors_two_of_form_componentVector hx hF
  have hs := Pi.single_op (fun _ : Fin 10 ↦ Int.cast (R := ℚ)) (fun _ ↦ Int.cast_zero)
  have hb (i : Fin 8) : firstLattice.form x (Pi.single (i.castAdd 2) 1) =
      a (![7, 1, 2, 3, 4, 5, 6, 8] i) := by
    rw [← hx, componentVector_basis, ← hs, Int.cast_one]
  obtain ⟨l, r, hswap⟩ := (nonzero_isotropic_firstLattice_iff x ha hb).mp ⟨hne, hq⟩
  obtain ⟨y, hy, hR, hF', hc⟩ := exists_norm_eq_of_tipSwap x l r
  have hnorm (i : Fin 8) : firstLattice.form y (Pi.single (i.castAdd 2) 1) =
      if i = 7 then 1 else 0 := by
    let j : Fin (D 8).nodes := ![7, 1, 2, 3, 4, 5, 6, 8] i
    have h := hc j
    rw [hx, ← Function.comp_apply (f := a), hswap] at h
    unfold j at h
    rw [componentVector_basis, ← hs, Int.cast_one] at h
    rw [h]
    fin_cases i <;> norm_num [Pi.single_apply]
  rw [← hy, ← hR]
  conv_lhs => rw [eq_firstDualVector_add_of_normalized_incidence hnorm (hF'.trans hF)]
  exact norm_firstDualVector_add_smul_add _

/-- **Square formula modulo numerical equivalence.** Suppose ten classes have Gram matrix
`N₁` for a symmetric integral pairing `B`. Let `x` represent a nonzero torsion class modulo
their span and the radical of `B`. If `x` has even square, pairs to one with `F` and
meets all nine components nonnegatively, its square is twice its intersection with `R`. -/
theorem apply_self_eq_two_mul_of_firstGram {M : Type*} [AddCommGroup M] [Module ℤ M]
    {B : LinearMap.BilinForm ℤ M} (hB : B.IsSymm)
    {b : Fin 10 → M} (hb : ∀ i j, B (b i) (b j) = firstGram i j)
    {x : M} (hx : B x ∉ Submodule.span ℤ (Set.range (B ∘ b)))
    {n : ℤ} (hn : n ≠ 0) (hnx : n • B x ∈ Submodule.span ℤ (Set.range (B ∘ b)))
    (heven : Even (B x x)) (hF : B x (b 9) = 1)
    (hc : ∀ i, 0 ≤ B x (Fintype.linearCombination ℤ b (componentVector i))) :
    B x x = 2 * B x (b 8) := by
  have h := exists_ne_zero_discriminantGroup_mk_of_smul_mem_span
    firstGram_isSymm hB hb hx hn hnx
  rw [← firstLattice_def] at h
  obtain ⟨y, hy, hsq, hpair⟩ := h
  have hb' (i : Fin 10) : firstLattice.form y (Pi.single i 1) = B x (b i) := by
    have hs := Pi.single_op (fun _ : Fin 10 ↦ Int.cast (R := ℚ)) (fun _ ↦ Int.cast_zero)
    simpa only [← hs, Int.cast_one, Fintype.linearCombination_apply_single, map_smul,
      smul_eq_mul, one_mul] using hpair (Pi.single i 1)
  let a := fun i ↦ (B x (Fintype.linearCombination ℤ b (componentVector i))).toNat
  have ha (i) : firstLattice.form y (fun j ↦ (componentVector i j : ℚ)) = a i := by
    rw [hpair, ← Int.cast_natCast]
    simp only [a, Int.toNat_of_nonneg (hc i)]
  have hq : firstLattice.discriminantQuadraticMap isEven_firstLattice
      (Submodule.Quotient.mk y) = 0 := by
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp heven
    exact (firstLattice.discriminantQuadraticMap_mk_eq_zero_iff _ y).mpr
      ⟨m, by rw [hsq, hm]⟩
  have hyF := (hb' 9).trans (by rw [hF, Int.cast_one])
  have he := norm_eq_two_mul_form_of_incidence y ha hyF hy hq
  rw [norm_apply, hsq, hb'] at he
  exact_mod_cast he

end TauCeti.EnriquesTenCurve
