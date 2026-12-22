/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Basic

/-!
# Gauge transformations of fusion bases

A normalized gauge `g` (an element of `TauCeti.FusionRules.gaugeGroup`) is a family of invertible
matrices `g^{ab}_c` on the fusion multiplicity spaces, equal to the identity whenever one factor is
the unit. It changes a fusion basis `φ` of a family of objects `S` by
`(g • φ)^{ab→c}_i = ∑ i', g^{ab}_c[i, i'] • φ^{ab→c}_{i'}`, keeping the identification of the
tensor unit; normalization of `g` is exactly what keeps the unit channels equal to the unitors.

This file shows that this is a group action on fusion bases, compatible with the action of the
gauge group on F-symbols: the F-symbols extracted in the basis `g • φ` are `g • F`, where `F` are
those extracted in `φ` (`TauCeti.FusionBasis.smul_fSymbols`). Conversely, any two fusion bases
with the same identification of the tensor unit differ by exactly one normalized gauge
(`TauCeti.FusionBasis.existsUnique_smul_eq_iff`). So the F-symbols of a split simple family are
determined by the family and the identification of the unit up to the gauge action.

## Main definitions

* `TauCeti.FusionBasis.instMulAction`: the action of normalized gauges on fusion bases.

## Main results

* `TauCeti.FusionBasis.smul_basis`: the basis vectors of `g • φ`.
* `TauCeti.FusionBasis.smul_left`, `TauCeti.FusionBasis.smul_right`: the left and right families
  of `g • φ` are obtained from those of `φ` by the block Kronecker matrices
  `TauCeti.FusionRules.gaugeGroup.left` and `TauCeti.FusionRules.gaugeGroup.right`.
* `TauCeti.FusionBasis.smul_fSymbols`: extraction of F-symbols is equivariant for the gauge
  action.
* `TauCeti.FusionBasis.smul_left_injective` and `TauCeti.FusionBasis.existsUnique_smul_eq_iff`:
  normalized gauges act simply transitively on the fusion bases with a fixed identification of
  the tensor unit.
* `TauCeti.FusionBasis.exists_fSymbols_eq_smul`: the F-symbols extracted in two such fusion bases
  differ by a normalized gauge.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, equations (239)–(242), pp. 90–91: the change of fusion basis and the
  resulting transformation `F' = G_L F G_R⁻¹` of the F-matrices, over `ℂ`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Module
open scoped Kronecker

universe w v u u'

namespace TauCeti.FusionBasis

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
variable {ι : Type u'} {S : ι → C} {N : FusionRules ι}

/-- Normalized gauges act on fusion bases by
`(g • φ)^{ab→c}_i = ∑ i', g^{ab}_c[i, i'] • φ^{ab→c}_{i'}` (`TauCeti.FusionBasis.smul_basis`),
keeping the identification of the tensor unit. -/
instance instSMul : SMul (N.gaugeGroup R) (FusionBasis R S N) where
  smul g φ :=
    { unitIso := φ.unitIso
      basis a b c := (φ.basis a b c).map
        (Matrix.toLinOfInv (φ.basis a b c) (φ.basis a b c)
          (M := (g.val a b c).val.transpose) (M' := (g.val a b c).inv.transpose)
          (by rw [← Matrix.transpose_mul, (g.val a b c).inv_val, Matrix.transpose_one])
          (by rw [← Matrix.transpose_mul, (g.val a b c).val_inv, Matrix.transpose_one]))
      basis_unitLeft a := by
        simp [Basis.map_apply, φ.basis_unitLeft]
      basis_unitRight a := by
        simp [Basis.map_apply, φ.basis_unitRight] }

variable (g : N.gaugeGroup R) (φ : FusionBasis R S N)

/-- A gauge keeps the identification of the tensor unit. -/
@[simp]
theorem smul_unitIso : (g • φ).unitIso = φ.unitIso := (rfl)

/-- The basis vectors of a fusion basis changed by a gauge. -/
@[simp]
theorem smul_basis (a b c : ι) (i : Fin (N.N a b c)) :
    (g • φ).basis a b c i = ∑ i', (g.val a b c).val i i' • φ.basis a b c i' := by
  -- The basis of `g • φ` is, by definition of `instSMul`, the basis of `φ` mapped along the
  -- automorphism with matrix the transpose of `g^{ab}_c`; there is no projection lemma to use.
  change (φ.basis a b c).map _ i = _
  simp [Basis.map_apply, Matrix.toLin_self]

/-- Normalized gauges act on fusion bases. -/
instance instMulAction : MulAction (N.gaugeGroup R) (FusionBasis R S N) where
  one_smul φ := by
    refine FusionBasis.ext (smul_unitIso _ _) (funext fun a ↦ funext fun b ↦ funext fun c ↦
      Basis.eq_of_apply_eq fun i ↦ ?_)
    simp [Matrix.one_apply, ite_smul]
  mul_smul g h φ := by
    refine FusionBasis.ext (by simp) (funext fun a ↦ funext fun b ↦ funext fun c ↦
      Basis.eq_of_apply_eq fun i ↦ ?_)
    simp only [smul_basis, Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, Matrix.mul_apply,
      Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm

section Families

variable [Fintype ι] [DecidableEq ι] [MonoidalPreadditive C] [MonoidalLinear R C]

/-- A block diagonal matrix of Kronecker blocks, applied to a family indexed by
`Σ e, m e × n e`, only involves the block of the row's internal label `e`. -/
private theorem sum_blockDiagonal'_kronecker_smul {M : Type*} [AddCommMonoid M] [Module R M]
    {m n : ι → Type*} [∀ e, Fintype (m e)] [∀ e, Fintype (n e)]
    (A : ∀ e, Matrix (m e) (m e) R) (B : ∀ e, Matrix (n e) (n e) R)
    (v : (Σ e, m e × n e) → M) (e : ι) (i : m e) (j : n e) :
    ∑ x, Matrix.blockDiagonal' (fun e ↦ A e ⊗ₖ B e) ⟨e, i, j⟩ x • v x =
      ∑ j', ∑ i', (B e j j' * A e i i') • v ⟨e, i', j'⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single e fun e' he' ↦ Finset.sum_eq_zero fun _ _ ↦ by
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ he'.symm, zero_smul]]
  simp only [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- The left family of `g • φ` is the left family of `φ` changed by the block Kronecker matrix
`TauCeti.FusionRules.gaugeGroup.left`. -/
theorem smul_left (a b c d : ι) (x : N.Left a b c d) :
    (g • φ).left a b c d x =
      ∑ x', (FusionRules.gaugeGroup.left g a b c d).val x x' • φ.left a b c d x' := by
  obtain ⟨e, i, j⟩ := x
  simp only [FusionRules.gaugeGroup.left_val, sum_blockDiagonal'_kronecker_smul, left_mk,
    smul_basis, sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, smul_smul, Finset.smul_sum]

/-- The right family of `g • φ` is the right family of `φ` changed by the block Kronecker matrix
`TauCeti.FusionRules.gaugeGroup.right`. -/
theorem smul_right (a b c d : ι) (y : N.Right a b c d) :
    (g • φ).right a b c d y =
      ∑ y', (FusionRules.gaugeGroup.right g a b c d).val y y' • φ.right a b c d y' := by
  obtain ⟨f, k, l⟩ := y
  simp only [FusionRules.gaugeGroup.right_val, sum_blockDiagonal'_kronecker_smul, right_mk,
    smul_basis, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, smul_smul, Finset.smul_sum]

variable [HasFiniteBiproducts C] (hS : IsSplitSimpleFamily R S)

/-- **Extraction is gauge equivariant.** The F-symbols extracted in the fusion basis `g • φ` are
the F-symbols extracted in `φ`, changed by the gauge `g`. -/
@[simp]
theorem smul_fSymbols : (g • φ).fSymbols hS = g • φ.fSymbols hS := by
  symm
  refine (g • φ).eq_fSymbols_of_left_eq hS fun a b c d x ↦ ?_
  -- Both sides are two successive changes of coordinates of the right family of `φ`, which
  -- compose to a single change by the product matrix.
  have hcomp {β : Type u'} [Fintype β] (A : Matrix (N.Left a b c d) β R)
      (B : Matrix β (N.Right a b c d) R) :
      ∑ y, A x y • ∑ z, B y z • φ.right a b c d z = ∑ z, (A * B) x z • φ.right a b c d z := by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  simp only [smul_left, φ.left_eq_fSymbols hS, ← Linear.comp_smul, ← Preadditive.comp_sum,
    hcomp, FusionRules.gaugeGroup.smul_fSymbols_F, smul_right]
  rw [FusionRules.gaugeGroup.change_def,
    Matrix.mul_assoc _ ((FusionRules.gaugeGroup.right g a b c d)⁻¹).val, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.mul_one]

end Families

section Transitive

/-- The gauge carrying a fusion basis `φ` to a fusion basis `ψ` with the same identification of
the tensor unit: its matrices are the coordinates of the vectors of `ψ` in `φ`. -/
private def transition (ψ : FusionBasis R S N) (h : ψ.unitIso = φ.unitIso) : N.gaugeGroup R where
  val a b c :=
    { val := ((φ.basis a b c).toMatrix (ψ.basis a b c)).transpose
      inv := ((ψ.basis a b c).toMatrix (φ.basis a b c)).transpose
      val_inv := by
        rw [← Matrix.transpose_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one] }
  property := (FusionRules.mem_gaugeGroup _).2 fun a ↦ by
    have hl : ψ.basis N.unit a a = φ.basis N.unit a a :=
      Basis.eq_of_apply_eq fun i ↦ by
        rw [Subsingleton.elim i (N.unitLeft a), ψ.basis_unitLeft, φ.basis_unitLeft, h]
    have hr : ψ.basis a N.unit a = φ.basis a N.unit a :=
      Basis.eq_of_apply_eq fun i ↦ by
        rw [Subsingleton.elim i (N.unitRight a), ψ.basis_unitRight, φ.basis_unitRight, h]
    exact ⟨Units.ext (by simp [hl]), Units.ext (by simp [hr])⟩

private theorem transition_smul (ψ : FusionBasis R S N) (h : ψ.unitIso = φ.unitIso) :
    transition φ ψ h • φ = ψ := by
  refine FusionBasis.ext (by rw [smul_unitIso, h]) (funext fun a ↦ funext fun b ↦ funext fun c ↦
    Basis.eq_of_apply_eq fun i ↦ ?_)
  simp only [smul_basis, transition, Matrix.transpose_apply, Basis.toMatrix_apply]
  exact (φ.basis a b c).sum_repr (ψ.basis a b c i)

/-- The action of normalized gauges on fusion bases is free: `g ↦ g • φ` is injective. -/
theorem smul_left_injective : Function.Injective fun g : N.gaugeGroup R ↦ g • φ := by
  intro g h hgh
  refine Subtype.ext (funext fun a ↦ funext fun b ↦ funext fun c ↦ Units.ext ?_)
  ext i i'
  have := congrArg (fun ψ : FusionBasis R S N ↦ (φ.basis a b c).repr (ψ.basis a b c i) i') hgh
  simpa only [smul_basis, Basis.repr_sum_self] using this

/-- **Normalized gauges act simply transitively on fusion bases with a fixed identification of
the tensor unit.** A fusion basis `ψ` is `g • φ` for exactly one normalized gauge `g` if and only
if `ψ` and `φ` identify the tensor unit with `S u` by the same isomorphism. -/
theorem existsUnique_smul_eq_iff (ψ : FusionBasis R S N) :
    (∃! g : N.gaugeGroup R, g • φ = ψ) ↔ ψ.unitIso = φ.unitIso := by
  refine ⟨fun ⟨g, hg, _⟩ ↦ hg ▸ smul_unitIso g φ, fun h ↦ ?_⟩
  exact ⟨transition φ ψ h, transition_smul φ ψ h, fun g hg ↦
    smul_left_injective φ (hg.trans (transition_smul φ ψ h).symm)⟩

variable [Fintype ι] [DecidableEq ι] [MonoidalPreadditive C] [MonoidalLinear R C]
  [HasFiniteBiproducts C]

/-- The F-symbols extracted in two fusion bases with the same identification of the tensor unit
differ by a normalized gauge. -/
theorem exists_fSymbols_eq_smul (hS : IsSplitSimpleFamily R S) (ψ : FusionBasis R S N)
    (h : ψ.unitIso = φ.unitIso) : ∃ g : N.gaugeGroup R, ψ.fSymbols hS = g • φ.fSymbols hS := by
  obtain ⟨g, hg, -⟩ := (φ.existsUnique_smul_eq_iff ψ).2 h
  exact ⟨g, hg ▸ smul_fSymbols g φ hS⟩

end Transitive

end TauCeti.FusionBasis
