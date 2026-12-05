/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.IdealLattice
public import TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial

/-!
# Cyclic modular equations for sublattices of squarefree index

For period lattices of squarefree relative index, the invariant of the smaller lattice is
a root of the cyclic-isogeny polynomial attached to the larger lattice. For fractional ideals
of an imaginary quadratic order, the relative index can be computed before embedding in ℂ.

## Provenance

The lattice criterion adapts the cyclic-sublattice implication in Xiangmiao Yin’s Lean proof of
[Theorem 11.23][lattices] of D. A. Cox, *Primes of the Form x² + ny²*. The application to
fractional ideals follows Yin’s [prime-norm ideal argument][ideals] for Theorem 11.1(ii).

[lattices]: https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/CyclicSublattice/Classification.lean#L189-L218
[ideals]: https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L263-L279
-/

public section

open NumberField UpperHalfPlane Matrix FixedDetMatrices
open scoped MatrixGroups

namespace UpperHalfPlane

/-- A normalized sublattice of positive relative index gives an integral matrix of
that determinant carrying the ambient period to the sublattice period. -/
theorem exists_smul_eq_of_relIndex {τ z : ℍ} {u : ℂˣ} {n : ℕ}
    (hn : n ≠ 0) (hle : (u • z.periodPair).lattice ≤ τ.periodPair.lattice)
    (hidx : (u • z.periodPair).lattice.toAddSubgroup.relIndex
      τ.periodPair.lattice.toAddSubgroup = n) :
    ∃ A : FixedDetMatrix (Fin 2) ℤ n, toGLReal (Int.natCast_ne_zero.mpr hn) A • τ = z := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hle (u • z.periodPair).ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (hle (u • z.periodPair).ω₂_mem_lattice)
  have hdet := (PeriodPair.relIndex_lattice_smul_eq_natAbs u (L := z.periodPair)
    (L' := τ.periodPair) hab hcd).symm.trans hidx
  simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, periodPair_ω₁, periodPair_ω₂, mul_one]
    at hab hcd
  let δ := a * d - b * c
  have hδ : δ ≠ 0 := Int.natAbs_ne_zero.mp (hdet.trans_ne hn)
  let B : FixedDetMatrix (Fin 2) ℤ δ := ⟨!![a, b; c, d], det_fin_two_of ..⟩
  let g := toGLReal hδ B
  have hnum : num g τ = u * (z : ℂ) := by
    simpa only [g, num, toGLReal_apply, Complex.ofReal_intCast] using! hab
  have hden : denom g τ = u := by
    simpa only [g, denom, toGLReal_apply, Complex.ofReal_intCast] using! hcd
  have hratio : num g τ / denom g τ = z := by rw [hnum, hden, mul_div_cancel_left₀ _ u.ne_zero]
  have hpos : 0 < (g.det : ℝ) := by
    have him := moebius_im g τ
    rw [hratio] at him
    exact pos_of_mul_pos_left ((div_pos_iff_of_pos_right (normSq_denom_pos g τ.im_ne_zero)).mp
      (him ▸ z.im_pos)) τ.im_pos.le
  have hδpos : 0 < δ := by
    simpa only [g, det_toGLReal, Int.cast_pos] using hpos
  have heq : δ = (n : ℤ) := by rw [← hdet, Int.natCast_natAbs, abs_of_pos hδpos]
  refine ⟨⟨B.val, B.property.trans heq⟩, UpperHalfPlane.ext ?_⟩
  have hg : toGLReal (Int.natCast_ne_zero.mpr hn) ⟨B.val, B.property.trans heq⟩ = g := by
    ext i j
    exact (toGLReal_apply (Int.natCast_ne_zero.mpr hn) ⟨B.val, B.property.trans heq⟩ i j).trans
      (toGLReal_apply hδ B i j).symm
  rw [hg, coe_smul_of_det_pos hpos, hratio]

end UpperHalfPlane

namespace PeriodPair

/-- A sublattice of squarefree index gives a cyclic-isogeny equation for the
elliptic invariant of the sublattice. -/
theorem exists_isRoot_cyclicIsogenyPolynomial_of_relIndex {L M : PeriodPair}
    {n : ℕ} (hn : Squarefree n) (hle : M.lattice ≤ L.lattice)
    (hidx : M.lattice.toAddSubgroup.relIndex L.lattice.toAddSubgroup = n) :
    have : NeZero n := ⟨hn.ne_zero⟩
    ∃ τ : ℍ, L.weierstrassCurve.j = TauCeti.ModularForm.j τ ∧
      (TauCeti.ModularForm.cyclicIsogenyPolynomial n TauCeti.ModularForm.j τ).IsRoot
        M.weierstrassCurve.j := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨v, τ, hτ⟩ := L.exists_lattice_eq_smul_periodPair
  obtain ⟨w, z, hz⟩ := M.exists_lattice_eq_smul_periodPair
  rw [hτ, hz] at hle hidx
  have hle' := Submodule.map_mono (f := LinearMap.mulLeft ℤ (↑v⁻¹ : ℂ)) hle
  rw [← lattice_smul, ← lattice_smul, inv_smul_smul, smul_smul] at hle'
  have hidx' : (v⁻¹ • w • z.periodPair).lattice.toAddSubgroup.relIndex
      (v⁻¹ • v • τ.periodPair).lattice.toAddSubgroup = n := by
    refine Eq.trans ?_ hidx
    simp only [lattice_smul, Submodule.map_toAddSubgroup]
    exact AddSubgroup.relIndex_map_map_of_injective _ _ (mul_right_injective₀ v⁻¹.ne_zero)
  rw [inv_smul_smul, smul_smul] at hidx'
  obtain ⟨A, hA⟩ := exists_smul_eq_of_relIndex hn.ne_zero hle' hidx'
  refine ⟨τ, ?_, ?_⟩
  · rw [weierstrassCurve_j_eq_of_lattice_eq_smul hτ, weierstrassCurve_j_periodPair]
  · rw [weierstrassCurve_j_eq_of_lattice_eq_smul hz, weierstrassCurve_j_periodPair, ← hA]
    exact TauCeti.ModularForm.isRoot_cyclicIsogenyPolynomial TauCeti.ModularForm.j_smul_SL2Z
      (isPrimitive_of_squarefree (Int.squarefree_natCast.mpr hn) A) τ

end PeriodPair

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}

/-- A subideal of squarefree relative index gives the cyclic modular equation
for its invariant and that of the ambient ideal. -/
theorem exists_isRoot_cyclicIsogenyPolynomial_of_relIndex (hK : Module.finrank ℚ K = 2)
    {σ : K →+* ℂ} (hσ : ¬ ComplexEmbedding.IsReal σ) {I J : O.nonzeroFractionalIdeals}
    {n : ℕ} (hn : Squarefree n) (hle : J.val ≤ I.val)
    (hidx : J.val.coeToSubmodule.toAddSubgroup.relIndex
      I.val.coeToSubmodule.toAddSubgroup = n) :
    have : NeZero n := ⟨hn.ne_zero⟩
    ∃ τ : ℍ, O.jInvariant hK hσ I = TauCeti.ModularForm.j τ ∧
      (TauCeti.ModularForm.cyclicIsogenyPolynomial n TauCeti.ModularForm.j τ).IsRoot
        (O.jInvariant hK hσ J) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨L, hL⟩ := exists_periodPair_lattice_eq hK hσ (nonZeroDivisors.ne_zero I.property)
  obtain ⟨M, hM⟩ := exists_periodPair_lattice_eq hK hσ (nonZeroDivisors.ne_zero J.property)
  rw [jInvariant_eq hK hσ I hL, jInvariant_eq hK hσ J hM]
  apply PeriodPair.exists_isRoot_cyclicIsogenyPolynomial_of_relIndex hn
  · change (M.lattice : Set ℂ) ⊆ L.lattice
    rw [hL, hM]
    exact Set.image_mono hle
  · have hL' : L.lattice.toAddSubgroup =
        I.val.coeToSubmodule.toAddSubgroup.map σ.toAddMonoidHom :=
      SetLike.coe_injective hL
    have hM' : M.lattice.toAddSubgroup =
        J.val.coeToSubmodule.toAddSubgroup.map σ.toAddMonoidHom :=
      SetLike.coe_injective hM
    rwa [hL', hM', AddSubgroup.relIndex_map_map_of_injective _ _ σ.injective]

end TauCeti.GlobalNumberFields.NumberFieldOrder
