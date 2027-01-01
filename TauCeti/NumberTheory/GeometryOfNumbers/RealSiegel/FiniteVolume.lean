/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.SpecialLinearGroup
public import TauCeti.MeasureTheory.Group.Lattice
public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Domain
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.StrictlyTriangular
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.DiagSL
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Iwasawa
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MaximalCompact
import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup
import TauCeti.MeasureTheory.Group.OrbitCutoff.Iwasawa
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Integral.Exp.Chamber
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.Haar.Matrix.UnipotentRadical
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.CompactPowers
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Siegel domains have finite volume in `SLₙ(ℝ)`, and `SLₙ(ℤ)` is a lattice

Write a matrix of `SLₙ(ℝ)` as `v * a * k` with `v` upper unitriangular, `a = diag(a₁, …, aₙ)`
positive and `k` orthogonal. The Siegel domain `Σₙ(u, t)` bounds the entries of `v` above the
diagonal by `u` and requires `t ≤ aᵢ / aᵢ₊₁`. In these coordinates the Haar measure of `SLₙ(ℝ)` is
`e^{-2ρ(log a)} dv da dk`, where `2ρ` is the sum of the roots `log (aᵢ / aⱼ)` for `i < j`, a
combination of the simple roots `log (aᵢ / aᵢ₊₁)` with positive coefficients. The factors `v` and
`k` stay in compact sets, and the exponential is integrable over the chamber of the `a` that occur.
So the elements of `SLₙ(ℝ)` in `Σₙ(u, t)` have finite Haar measure for `t > 0`.

By Lenstra–Lenstra–Lovász reduction (`TauCeti.RealSiegel.exists_map_mul_mem_standardDomain`) the
Siegel domain `Σₙ(1 / 2, 1 / √2)` meets every orbit of `GLₙ(ℤ)` on `GLₙ(ℝ)`. A Siegel domain is
stable under left translation by diagonal matrices with entries `±1`, so its part in `SLₙ(ℝ)` meets
every orbit of `SLₙ(ℤ)`. Hence `SLₙ(ℤ)` is a lattice in `SLₙ(ℝ)`.

## Main results

* `TauCeti.RealSiegel.measure_preimage_toGL_standardDomain_lt_top`: the matrices of determinant one
  in `Σₙ(u, t)` have finite Haar measure for `t > 0`.
* `TauCeti.RealSiegel.exists_map_mul_mem_preimage_standardDomain`: every orbit of `SLₙ(ℤ)` on
  `SLₙ(ℝ)` meets `Σₙ(1 / 2, 1 / √2)`.
* `Matrix.SpecialLinearGroup.isLattice_range_map_intCast`: `SLₙ(ℤ)` is a lattice in `SLₙ(ℝ)`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Section 5.
* V. Platonov, A. Rapinchuk, I. Rapinchuk, *Algebraic Groups and Number Theory*, volume 1, second
  edition, Cambridge University Press, 2023, Section 4.2.
-/

public section

open MeasureTheory Measure Set Matrix
open scoped ENNReal Finset

namespace TauCeti.RealSiegel

variable {m : ℕ}

/-- The logarithms `x₀, …, xₘ` of the entries of the positive diagonal matrix of determinant one
with `xₖ - xₖ₊₁ = yₖ`. -/
private noncomputable def logDiag : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
  let s : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    .pi fun i ↦ ∑ k with i ≤ Fin.castSucc k, .proj k
  s - .pi fun _ ↦ (m + 1 : ℝ)⁻¹ • ∑ j, .proj j ∘ₗ s

private theorem sum_logDiag (y : Fin m → ℝ) : ∑ i, logDiag y i = 0 := by
  have : (m + 1 : ℝ) ≠ 0 := by positivity
  simp [logDiag, Finset.sum_sub_distrib, mul_inv_cancel_left₀ this]

/-- For `i < j` the difference `xᵢ - xⱼ` is the sum of the `yₖ` with `i ≤ k < j`. -/
private theorem logDiag_sub_logDiag (y : Fin m → ℝ) {i j : Fin (m + 1)} (hij : i < j) :
    logDiag y i - logDiag y j = ∑ k with i ≤ Fin.castSucc k ∧ Fin.castSucc k < j, y k := by
  simp only [logDiag, LinearMap.sub_apply, Pi.sub_apply, LinearMap.pi_apply,
    sub_sub_sub_cancel_right, LinearMap.sum_apply, LinearMap.proj_apply]
  rw [sub_eq_iff_eq_add, ← Finset.sum_filter_add_sum_filter_not _ (fun k ↦ Fin.castSucc k < j)]
  simp only [Finset.filter_filter, not_lt]
  congr 2
  ext k
  simpa using hij.le.trans

private theorem logDiag_castSucc_sub_logDiag_succ (y : Fin m → ℝ) (k : Fin m) :
    logDiag y k.castSucc - logDiag y k.succ = y k := by
  rw [logDiag_sub_logDiag y k.castSucc_lt_succ, Finset.sum_eq_single_of_mem k (by simp)]
  intro l hl hlk
  obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hl
  exact (hlk (le_antisymm (Fin.castSucc_lt_succ_iff.1 h₂) (Fin.castSucc_le_castSucc_iff.1 h₁))).elim

private theorem exists_logDiag_eq {x : Fin (m + 1) → ℝ} (hx : ∑ i, x i = 0) :
    ∃ y, logDiag y = x := by
  refine ⟨fun k ↦ x k.castSucc - x k.succ, ?_⟩
  set y := fun k : Fin m ↦ x k.castSucc - x k.succ
  have h (i) : logDiag y i - x i = logDiag y 0 - x 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ k ih => linarith [logDiag_castSucc_sub_logDiag_succ y k]
  have h₀ : ∑ i, (logDiag y i - x i) = 0 := by
    rw [Finset.sum_sub_distrib, sum_logDiag, hx, sub_zero]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_zero] at h₀
  ext i
  exact sub_eq_zero.1 ((h i).trans (h₀.resolve_left (by simp)))

/-- The entries `exp(xᵢ)` of the diagonal matrix with parameter `y`. -/
private noncomputable def expUnits (y : Fin m → ℝ) (i : Fin (m + 1)) : ℝˣ :=
  Units.mk0 (Real.exp (logDiag y i)) (Real.exp_ne_zero _)

private theorem val_expUnits (y : Fin m → ℝ) (i : Fin (m + 1)) :
    (expUnits y i : ℝ) = Real.exp (logDiag y i) :=
  Units.val_mk0 _

private theorem prod_expUnits (y : Fin m → ℝ) : ∏ i, expUnits y i = 1 :=
  Units.ext <| by simp [val_expUnits, ← Real.exp_sum, sum_logDiag]

/-- The positive diagonal matrices of determinant one, in the coordinates `log (aₖ / aₖ₊₁)`. -/
private noncomputable def expDiag :
    Multiplicative (Fin m → ℝ) →* SpecialLinearGroup (Fin (m + 1)) ℝ where
  toFun y := diagSL (expUnits y.toAdd) (prod_expUnits _)
  map_one' := Subtype.ext <| by simp [val_expUnits]
  map_mul' y z := by
    rw [diagSL_mul_diagSL]
    congr 1
    ext i
    simp [val_expUnits, Real.exp_add]

private theorem toGL_expDiag (y : Multiplicative (Fin m → ℝ)) :
    SpecialLinearGroup.toGL (expDiag y) = GeneralLinearGroup.diagonal (expUnits y.toAdd) :=
  toGL_diagSL _ _

private theorem continuous_expDiag : Continuous (expDiag (m := m)) := by
  have h : Continuous (logDiag (m := m)) := LinearMap.continuous_of_finiteDimensional _
  have hc : Continuous fun y : Multiplicative (Fin m → ℝ) ↦
      diagonal fun i ↦ Real.exp (logDiag y.toAdd i) :=
    .matrix_diagonal <| continuous_pi fun i ↦
      Real.continuous_exp.comp ((continuous_apply i).comp (h.comp continuous_toAdd))
  refine (Topology.IsInducing.subtypeVal
    (t := {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | A.det = 1})).continuous_iff.2 ?_
  exact hc.congr fun y ↦ (coe_diagSL (expUnits y.toAdd) (prod_expUnits _)).symm

/-- The coefficient of the `k`-th simple root in the sum `2ρ` of the positive roots: the number of
pairs `i ≤ k < j`. -/
private def twoRho (k : Fin m) : ℕ :=
  #{p : Fin (m + 1) × Fin (m + 1) | p.1 ≤ k.castSucc ∧ k.castSucc < p.2}

private theorem twoRho_pos (k : Fin m) : 0 < twoRho k :=
  Finset.card_pos.2 ⟨(k.castSucc, k.succ), by simp⟩

private theorem sum_logDiag_sub (y : Fin m → ℝ) :
    ∑ p : Fin (m + 1) × Fin (m + 1) with p.1 < p.2, (logDiag y p.1 - logDiag y p.2) =
      ∑ k, twoRho k * y k := by
  rw [Finset.sum_congr rfl fun p hp ↦ logDiag_sub_logDiag y (Finset.mem_filter.1 hp).2]
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_filter, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, twoRho, Finset.filter_filter]
  congr! 4 with p
  exact and_iff_right_of_imp fun h ↦ h.1.trans_lt h.2

/-- The upper unitriangular matrices, as a subgroup of `SLₘ₊₁(ℝ)`. -/
private noncomputable abbrev unipotent (m : ℕ) : Subgroup (SpecialLinearGroup (Fin (m + 1)) ℝ) :=
  (unitriangularSubgroup (id : Fin (m + 1) → Fin (m + 1)) ℝ).comap SpecialLinearGroup.toGL

/-- The upper unitriangular matrices form the same topological group in `SLₘ₊₁(ℝ)` and in
`GLₘ₊₁(ℝ)`. -/
private noncomputable def unipotentEquiv (m : ℕ) :
    unipotent m ≃ₜ* unitriangularSubgroup (id : Fin (m + 1) → Fin (m + 1)) ℝ :=
  let f := SpecialLinearGroup.toGL.subgroupComap (unitriangularSubgroup id ℝ)
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ Subtype.ext <| SpecialLinearGroup.toGL_injective <|
      congrArg Subtype.val h, fun u ↦ ?_⟩
    obtain ⟨g, hg⟩ := SpecialLinearGroup.range_toGL_eq_ker_det.ge
      (unitriangularSubgroup_le_ker_det _ u.property)
    exact ⟨⟨g, Subgroup.mem_comap.2 (hg ▸ u.property)⟩, Subtype.ext hg⟩
  have hf_ind : Topology.IsInducing f :=
    Topology.IsInducing.subtypeVal.of_comp_iff.1 <|
      SpecialLinearGroup.isInducing_toGL.comp .subtypeVal
  { MulEquiv.ofBijective f hf with
    continuous_toFun := hf_ind.continuous
    continuous_invFun :=
      ((Equiv.ofBijective f hf).toHomeomorphOfIsInducing hf_ind).symm.continuous }

private theorem toGL_unipotentEquiv_symm
    (u : unitriangularSubgroup (id : Fin (m + 1) → Fin (m + 1)) ℝ) :
    SpecialLinearGroup.toGL ((unipotentEquiv m).symm u).val = u.val :=
  congrArg Subtype.val ((unipotentEquiv m).apply_symm_apply u)

/-- The diagonal matrix with parameter `y`, as a block upper triangular matrix for the ranking
`id`. -/
private noncomputable def upperDiag (y : Fin m → ℝ) :
    blockTriangularGroup ℝ (id : Fin (m + 1) → Fin (m + 1)) :=
  Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id)
    (UpperTriangularGroup.diagonalHom (expUnits y))

private theorem coe_upperDiag (y : Fin m → ℝ) :
    (upperDiag y : GL (Fin (m + 1)) ℝ) = GeneralLinearGroup.diagonal (expUnits y) := by
  rw [upperDiag, Subgroup.coe_inclusion, UpperTriangularGroup.coe_diagonalHom]

/-- Conjugation by the diagonal matrix with parameter `y` has modulus `e^{2ρ(y)}` on `N`. -/
private theorem distribHaarChar_upperDiag (y : Fin m → ℝ) :
    (distribHaarChar ℝ (blockRadicalAdDet ℝ id (upperDiag y)) : ℝ) =
      Real.exp (∑ k, twoRho k * y k) := by
  have h : ((blockRadicalAdDet ℝ id (upperDiag y) : ℝˣ) : ℝ) = Real.exp (∑ k, twoRho k * y k) := by
    rw [upperDiag, blockRadicalAdDet_id, borelModulusChar_apply, ← sum_logDiag_sub, Real.exp_sum,
      Units.coe_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp [val_expUnits, Real.exp_sub, div_eq_mul_inv]
  rw [distribHaarChar_real_eq]
  simp [h]

private theorem expDiag_mul_symm_mul_inv (y : Multiplicative (Fin m → ℝ))
    (u : unitriangularSubgroup (id : Fin (m + 1) → Fin (m + 1)) ℝ) :
    expDiag y * (unipotentEquiv m).symm u * (expDiag y)⁻¹ =
      (unipotentEquiv m).symm ((unitriangularSubgroup id ℝ).normalizerConj
        (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup ℝ id)
          (upperDiag y.toAdd)) u) := by
  refine SpecialLinearGroup.toGL_injective ?_
  rw [map_mul, map_mul, map_inv, toGL_unipotentEquiv_symm, toGL_unipotentEquiv_symm, toGL_expDiag,
    Subgroup.coe_normalizerConj_apply, InvMemClass.coe_inv, Subgroup.coe_inclusion, coe_upperDiag]

private theorem isUpperUnitriangular_of_mem_unipotent (v : unipotent m) :
    (SpecialLinearGroup.toGL v.val).val.IsUpperUnitriangular := by
  have h := Subgroup.mem_comap.1 v.property
  rwa [unitriangularSubgroup_eq_upperUnitriangularGroup_of_strictMono strictMono_id,
    UpperUnitriangularGroup.mem_iff] at h

private theorem exists_eq_expDiag {g : SpecialLinearGroup (Fin (m + 1)) ℝ}
    (hg : SpecialLinearGroup.toGL g ∈ posDiagonalSubgroup (Fin (m + 1)) ℝ) :
    ∃ y, expDiag y = g := by
  obtain ⟨d, hd, hgd⟩ := mem_posDiagonalSubgroup_iff.1 hg
  obtain ⟨y, hy⟩ := exists_logDiag_eq (x := fun i ↦ Real.log (d i)) <| by
    have h : ∏ i, d i = 1 := by rw [← det_diagonal, ← hgd]; exact g.det_coe
    rw [← Real.log_prod fun i _ ↦ (hd i).ne', h, Real.log_one]
  refine ⟨.ofAdd y, SpecialLinearGroup.toGL_injective <| Units.ext ?_⟩
  rw [hgd, toGL_expDiag, GeneralLinearGroup.coe_diagonal_apply]
  simp [val_expUnits, hy, Real.exp_log (hd _)]

private theorem exists_eq_mul_expDiag_mul (g : SpecialLinearGroup (Fin (m + 1)) ℝ) :
    ∃ (v : unipotent m) (y : Multiplicative (Fin m → ℝ))
      (k : (unitarySubgroup (GL (Fin (m + 1)) ℝ)).comap SpecialLinearGroup.toGL),
      g = v * expDiag y * k := by
  obtain ⟨⟨k, a, v⟩, h, -⟩ := g⁻¹.existsUnique_iwasawa
  obtain ⟨y, hy⟩ := exists_eq_expDiag (Subgroup.mem_comap.1 (inv_mem a.property))
  have hv : (v : SpecialLinearGroup (Fin (m + 1)) ℝ) ∈ unipotent m := by
    rw [unipotent, unitriangularSubgroup_eq_upperUnitriangularGroup_of_strictMono strictMono_id]
    exact v.property
  refine ⟨⟨_, inv_mem hv⟩, y, ⟨_, inv_mem k.property⟩, ?_⟩
  rw [hy, ← _root_.inv_inj, ← h]
  simp [mul_assoc]

private local instance instMeasurableSpaceUnitriangular :
    MeasurableSpace (unitriangularSubgroup (id : Fin (m + 1) → Fin (m + 1)) ℝ) := borel _

private local instance instBorelSpaceUnitriangular :
    BorelSpace (unitriangularSubgroup (id : Fin (m + 1) → Fin (m + 1)) ℝ) := ⟨rfl⟩

/-- A Haar measure on the upper unitriangular matrices. -/
private noncomputable def unipotentHaar (m : ℕ) : Measure (unipotent m) :=
  haar.map (unipotentEquiv m).symm

private instance : LocallyCompactSpace (unipotent m) :=
  (unipotentEquiv m).toHomeomorph.isClosedEmbedding.locallyCompactSpace

private instance : (unipotentHaar m).IsHaarMeasure := by
  exact (unipotentEquiv m).symm.isHaarMeasure_map haar

private instance : (unipotentHaar m).IsMulRightInvariant := by
  refine isMulRightInvariant_of_modularCharacter_eq_one _ fun g ↦ ?_
  rw [← (unipotentEquiv m).modularCharacter_apply, modularCharacter_unitriangularSubgroup_eq_one,
    one_apply]

private theorem lintegral_expDiag_conj (y : Multiplicative (Fin m → ℝ))
    {f : SpecialLinearGroup (Fin (m + 1)) ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v : unipotent m, f (expDiag y * v * (expDiag y)⁻¹) ∂unipotentHaar m =
      .ofReal (Real.exp (-∑ k, twoRho k * y.toAdd k)) *
        ∫⁻ v : unipotent m, f v ∂unipotentHaar m := by
  have : SecondCountableTopology (unitriangularSubgroup (id : Fin (m + 1) → Fin (m + 1)) ℝ) :=
    (unipotentEquiv m).symm.toHomeomorph.secondCountableTopology
  set e := (unipotentEquiv m).symm
  have he : Measurable e := e.continuous_toFun.measurable
  set φ := (unitriangularSubgroup (id : Fin (m + 1) → Fin (m + 1)) ℝ).normalizerConj
    (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup ℝ id)
      (upperDiag y.toAdd)) with hφ
  have hφm : Measurable φ := φ.continuous_toFun.measurable
  set c := mulEquivHaarChar φ with hc_def
  have hc : (c : ℝ) = Real.exp (∑ k, twoRho k * y.toAdd k) := by
    rw [hc_def, hφ, mulEquivHaarChar_normalizerConj_unitriangularSubgroup,
      distribHaarChar_upperDiag]
  have h_map := mulEquivHaarChar_smul_map (haar : Measure (unitriangularSubgroup _ ℝ)) φ
  have hcw : ENNReal.ofReal (Real.exp (-∑ k, twoRho k * y.toAdd k)) * c = 1 := by
    rw [← ENNReal.ofReal_coe_nnreal, hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  have h_int : c * ∫⁻ u, f (e (φ u)) ∂haar = ∫⁻ u, f (e u) ∂haar := by
    rw [← lintegral_map (f := fun u ↦ f (e u)) (by fun_prop) hφm]
    conv_rhs => rw [← h_map]
    rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  rw [unipotentHaar, lintegral_map (by fun_prop) he, lintegral_map (by fun_prop) he]
  simp_rw [e, expDiag_mul_symm_mul_inv]
  rw [← h_int, ← mul_assoc, hcw, one_mul]

/-- The density `e^{-2ρ}` has finite integral over the chambers `{x | ∀ k, s < xₖ}`. -/
private theorem setLIntegral_exp_neg_twoRho_ne_top (s : ℝ) :
    ∫⁻ x : Fin m → ℝ in {x | ∀ k, s < x k}, .ofReal (Real.exp (-∑ k, twoRho k * x k)) ≠ ∞ := by
  simpa using (integrableOn_exp_neg_sum_basis volume (Pi.basisFun ℝ (Fin m)).dualBasis
    (fun k ↦ Nat.cast_pos.2 (twoRho_pos k)) fun _ ↦ s).lintegral_lt_top.ne

/-- The case `n = m + 1` of `measure_preimage_toGL_standardDomain_lt_top`. -/
private theorem measure_preimage_standardDomain_succ_lt_top
    (μ : Measure (SpecialLinearGroup (Fin (m + 1)) ℝ)) [μ.IsHaarMeasure] (u : ℝ) {t : ℝ}
    (ht : 0 < t) : μ (SpecialLinearGroup.toGL ⁻¹' standardDomain (m + 1) u t) < ∞ := by
  let K : Subgroup (SpecialLinearGroup (Fin (m + 1)) ℝ) :=
    (unitarySubgroup (GL (Fin (m + 1)) ℝ)).comap SpecialLinearGroup.toGL
  have : CompactSpace K :=
    isCompact_iff_compactSpace.1 SpecialLinearGroup.isCompact_comap_unitarySubgroup
  have hN : IsClosed (unipotent m : Set (SpecialLinearGroup (Fin (m + 1)) ℝ)) := by
    rw [unipotent, unitriangularSubgroup_eq_upperUnitriangularGroup_of_strictMono strictMono_id,
      Subgroup.coe_comap]
    exact (isClosed_upperUnitriangularGroup _ _).preimage SpecialLinearGroup.continuous_toGL
  let ν : Measure (Multiplicative (Fin m → ℝ)) := (volume : Measure (Fin m → ℝ))
  have : ν.IsHaarMeasure := instIsHaarMeasureMultiplicative (volume : Measure (Fin m → ℝ))
  refine measure_lt_top_of_iwasawa (K := K) (ν := ν) (lam := unipotentHaar m) μ hN (i := expDiag)
    (w := fun y ↦ Real.exp (-∑ k, (twoRho k : ℝ) * y.toAdd k)) (fun _ ↦ Real.exp_pos _)
    continuous_expDiag exists_eq_mul_expDiag_mul (fun y f hf ↦ lintegral_expDiag_conj y hf)
    (ω := {v | ∀ i j, i < j → |(SpecialLinearGroup.toGL v.val).val i j| ≤ u})
    (C := {y | ∀ k, Real.log t - 1 < y.toAdd k})
    ((isClosed_standardDomain _ _ _).preimage SpecialLinearGroup.continuous_toGL).measurableSet
    ?_ ?_ fun v y k h ↦ ?_
  · -- The unipotent coordinate is bounded.
    have hT := (SpecialLinearGroup.isClosedEmbedding_toGL.comp hN.isClosedEmbedding_subtypeVal)
      |>.isCompact_preimage (GeneralLinearGroup.isCompact_setOf_abs_apply_le_and_le_abs_det
        (ι := Fin (m + 1)) (max 1 u) one_pos)
    have : IsFiniteMeasureOnCompacts (unipotentHaar m) := IsHaarMeasure.toIsFiniteMeasureOnCompacts
    refine measure_ne_top_of_subset (fun v hv ↦ ?_) hT.measure_ne_top
    have hv' := isUpperUnitriangular_of_mem_unipotent v
    rw [mem_preimage, Function.comp_apply]
    refine ⟨fun i j ↦ ?_, (by rw [hv'.det_eq_one, abs_one])⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact (hv i j hij).trans (le_max_right _ _)
    · simp [hv'.apply_diag i]
    · simp [hv'.isUpperTriangular hij]
  · -- `Multiplicative` is a type tag, and `ν` is Lebesgue measure on the underlying space.
    have hν : MeasurePreserving Multiplicative.toAdd ν volume :=
      .id (volume : Measure (Fin m → ℝ))
    have hν_emb : MeasurableEmbedding (Multiplicative.toAdd : Multiplicative (Fin m → ℝ) → _) := .id
    exact (hν.setLIntegral_comp_preimage_emb hν_emb
      (fun x ↦ .ofReal (Real.exp (-∑ k, twoRho k * x k))) {x | ∀ k, Real.log t - 1 < x k}).trans_ne
        (setLIntegral_exp_neg_twoRho_ne_top _)
  · have hk := mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 (Subgroup.mem_comap.1 k.property)
    rw [mem_preimage, mem_standardDomain_iff_of_eq (isUpperUnitriangular_of_mem_unipotent v)
      (fun i ↦ Real.exp_pos (logDiag y.toAdd i)) hk ?_] at h
    · refine ⟨h.1, fun k ↦ ?_⟩
      have hk := h.2 k.castSucc k.succ (Fin.covBy_iff.2 (by simp))
      rw [← Real.exp_sub, logDiag_castSucc_sub_logDiag_succ] at hk
      linarith [(Real.log_le_iff_le_exp ht).2 hk]
    · rw [map_mul, map_mul, toGL_expDiag, Units.val_mul, Units.val_mul,
        GeneralLinearGroup.coe_diagonal_apply]
      simp only [val_expUnits]

/-- **Siegel domains have finite volume in `SLₙ(ℝ)`.** For `t > 0` the matrices of determinant one
in `Σₙ(u, t)` have finite Haar measure. -/
theorem measure_preimage_toGL_standardDomain_lt_top {n : ℕ}
    (μ : Measure (SpecialLinearGroup (Fin n) ℝ)) [μ.IsHaarMeasure] (u : ℝ) {t : ℝ} (ht : 0 < t) :
    μ (SpecialLinearGroup.toGL ⁻¹' standardDomain n u t) < ∞ := by
  cases n with
  | zero => exact (Set.subsingleton_of_subsingleton.isCompact).measure_lt_top
  | succ m => exact measure_preimage_standardDomain_succ_lt_top μ u ht

/-- **Every orbit of `SLₙ(ℤ)` on `SLₙ(ℝ)` meets the Siegel domain `Σₙ(1 / 2, 1 / √2)`.** -/
theorem exists_map_mul_mem_preimage_standardDomain {n : ℕ} (g : SpecialLinearGroup (Fin n) ℝ) :
    ∃ γ : SpecialLinearGroup (Fin n) ℤ, SpecialLinearGroup.map (Int.castRingHom ℝ) γ * g ∈
      SpecialLinearGroup.toGL ⁻¹' standardDomain n (1 / 2) (√2)⁻¹ := by
  obtain ⟨γ, hγ⟩ := exists_map_mul_mem_standardDomain (SpecialLinearGroup.toGL g)
  -- Correct the determinant of `γ` by a diagonal matrix with entries `±1`.
  obtain ⟨s, hs⟩ : ∃ s : Fin n → ℤˣ, ∏ i, s i = (GeneralLinearGroup.det γ)⁻¹ := by
    cases n with
    | zero => exact ⟨1, Units.ext (by simp [← map_inv])⟩
    | succ m => exact ⟨Pi.mulSingle 0 _, Fintype.prod_pi_mulSingle' 0 _⟩
  have hδ : (GeneralLinearGroup.diagonal s * γ).det = 1 := by
    rw [map_mul, det_diagGL, hs, inv_mul_cancel]
  obtain ⟨δ, hδγ⟩ := SpecialLinearGroup.range_toGL_eq_ker_det.ge (MonoidHom.mem_ker.2 hδ)
  refine ⟨δ, ?_⟩
  have h : SpecialLinearGroup.toGL (SpecialLinearGroup.map (Int.castRingHom ℝ) δ * g) =
      GeneralLinearGroup.diagonal (fun i ↦ Units.map (Int.castRingHom ℝ) (s i)) *
        (GeneralLinearGroup.map (Int.castRingHom ℝ) γ * SpecialLinearGroup.toGL g) := by
    rw [map_mul, SpecialLinearGroup.toGL_map, hδγ, map_mul, mul_assoc]
    congr 1
    exact (Int.castRingHom ℝ).unitsMap_mapMatrix_diagGL s
  rw [mem_preimage, h, diagonal_mul_mem_standardDomain_iff]
  · exact hγ
  · intro i
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]

end TauCeti.RealSiegel

namespace Matrix.SpecialLinearGroup

open TauCeti.RealSiegel

/-- **`SLₙ(ℤ)` is a lattice in `SLₙ(ℝ)`**: the quotient has finite volume. -/
theorem isLattice_range_map_intCast {n : ℕ} (μ : Measure (SpecialLinearGroup (Fin n) ℝ))
    [μ.IsHaarMeasure] : (map (n := Fin n) (Int.castRingHom ℝ)).range.IsLattice μ :=
  Subgroup.isLattice_of_forall_exists_mul_mem
    (measure_preimage_toGL_standardDomain_lt_top μ (1 / 2) (t := (√2)⁻¹) (by positivity)).ne
    fun g ↦ by
      obtain ⟨γ, hγ⟩ := exists_map_mul_mem_preimage_standardDomain g
      exact ⟨_, ⟨γ, rfl⟩, hγ⟩

end Matrix.SpecialLinearGroup
