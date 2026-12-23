/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Transport
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.Data.Matrix.Block

/-!
# The group of relabelings and gauges

Two groups act on the F-symbols with fixed fusion rules `N` over a commutative semiring: the
relabelings of `N`, that is, the automorphisms `N.Equiv N`, and the normalized gauges
`N.gaugeGroup R`. A relabeling also acts on the gauges, by moving the invertible matrix on each
fusion space to the relabeled fusion space, and relabeling F-symbols is equivariant for this action:
`(g • P).reindex σ = gaugeGroup.reindex σ g • P.reindex σ`. Hence the two actions combine to an
action of the semidirect product, in which `(g, σ)` sends `P` to `g • P.reindex σ`.

## Main definitions

* `TauCeti.FusionRules.gaugeGroup.reindex`: transport of normalized gauges along an isomorphism of
  fusion rules, as a group homomorphism.
* `TauCeti.FusionRules.RelabelingGaugeGroup`: the semidirect product of the normalized gauges and
  the automorphisms of the fusion rules.
* `TauCeti.FusionRules.RelabelingGaugeGroup.instMulActionFSymbols`: its action on F-symbols.

## Main results

* `TauCeti.FSymbols.reindex_smul`: relabeling F-symbols is equivariant for the gauge actions.
* `TauCeti.FusionRules.RelabelingGaugeGroup.smul_eq`: the pair of a gauge `g` and a relabeling `σ`
  sends `P` to `g • P.reindex σ`.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, eqs. (239)–(242), for the gauge action.
-/

public section

namespace TauCeti

universe u u' u'' v

variable {ι : Type u} {ι' : Type u'} {ι'' : Type u''} {N : FusionRules ι} {N' : FusionRules ι'}
  {N'' : FusionRules ι''}

namespace FusionRules

namespace gaugeGroup

section Semiring

variable {R : Type v} [Semiring R]

/-- The matrices of a gauge on fusion spaces with equal labels agree after the identifications of
their index sets with a common `Fin n`. -/
private theorem reindexGL_congr (g : N.gaugeGroup R) {a b c a' b' c' : ι} (ha : a = a')
    (hb : b = b') (hc : c = c') {n : ℕ} (h : N.N a b c = n) :
    (finCongr h).reindexGL R (g.val a b c) =
      (finCongr (by rw [← ha, ← hb, ← hc, h])).reindexGL R (g.val a' b' c') := by
  subst ha hb hc
  rfl

/-- Transport of normalized gauges along an isomorphism of fusion rules `σ : N.Equiv N'`: the
matrix on the fusion space of `a, b, c` is the original one on the fusion space of
`σ⁻¹ a, σ⁻¹ b, σ⁻¹ c`. -/
def reindex (σ : N.Equiv N') : N.gaugeGroup R →* N'.gaugeGroup R where
  toFun g := ⟨fun a b c ↦ (finCongr (σ.symm.map_N a b c)).reindexGL R
      (g.val (σ.symm a) (σ.symm b) (σ.symm c)), (mem_gaugeGroup _).mpr fun a ↦ by
    constructor
    · rw [reindexGL_congr g σ.symm.map_unit rfl rfl, unit_left, map_one]
    · rw [reindexGL_congr g rfl σ.symm.map_unit rfl, unit_right, map_one]⟩
  map_one' := Subtype.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ map_one _
  map_mul' g h := Subtype.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ map_mul _ _ _

private theorem reindex_apply (σ : N.Equiv N') (g : N.gaugeGroup R) (a b c : ι') :
    (reindex σ g).val a b c = (finCongr (σ.symm.map_N a b c)).reindexGL R
      (g.val (σ.symm a) (σ.symm b) (σ.symm c)) := rfl

/-- The matrices of a transported gauge. -/
@[simp]
theorem reindex_val (σ : N.Equiv N') (g : N.gaugeGroup R) (a b c : ι') :
    ((reindex σ g).val a b c).val = (g.val (σ.symm a) (σ.symm b) (σ.symm c)).val.submatrix
      (σ.symm.finCongr a b c) (σ.symm.finCongr a b c) := by
  ext i j
  simp only [reindex_apply, _root_.Equiv.coe_reindexGL, Matrix.submatrix_apply, finCongr_symm,
    finCongr_apply, Equiv.finCongr_apply]

/-- The inverse matrices of a transported gauge. -/
@[simp]
theorem reindex_inv_val (σ : N.Equiv N') (g : N.gaugeGroup R) (a b c : ι') :
    (((reindex σ g).val a b c)⁻¹).val =
      ((g.val (σ.symm a) (σ.symm b) (σ.symm c))⁻¹).val.submatrix
        (σ.symm.finCongr a b c) (σ.symm.finCongr a b c) := by
  simpa only [map_inv, Subgroup.coe_inv, Pi.inv_apply] using reindex_val σ g⁻¹ a b c

/-- Transport along the identity does nothing. -/
@[simp]
theorem reindex_refl (g : N.gaugeGroup R) : reindex (Equiv.refl N) g = g := by
  refine Subtype.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ ?_
  have h (x : ι) : (Equiv.refl N).symm x = x := by rw [Equiv.symm_refl, Equiv.refl_apply]
  rw [reindex_apply, reindexGL_congr g (h a) (h b) (h c), finCongr_refl,
    _root_.Equiv.reindexGL_refl, MulEquiv.refl_apply]

/-- Transport along the identity, as the unit of the group of automorphisms, does nothing. -/
@[simp]
theorem reindex_one (g : N.gaugeGroup R) : reindex (1 : N.Equiv N) g = g := by
  rw [Equiv.one_def, reindex_refl]

/-- Transport along a composite is the composite of the transports. -/
@[simp]
theorem reindex_reindex (σ : N.Equiv N') (τ : N'.Equiv N'') (g : N.gaugeGroup R) :
    reindex τ (reindex σ g) = reindex (σ.trans τ) g := by
  refine Subtype.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ ?_
  have h (x : ι'') : σ.symm (τ.symm x) = (σ.trans τ).symm x := by
    simp [← Equiv.coe_toEquiv_symm]
  rw [reindex_apply, reindex_apply, reindex_apply, ← MulEquiv.trans_apply,
    _root_.Equiv.reindexGL_trans_reindexGL]
  exact reindexGL_congr g (h a) (h b) (h c)
    ((σ.symm.map_N _ _ _).trans (τ.symm.map_N _ _ _))

/-- Relabelings act on normalized gauges by group automorphisms. -/
instance instMulDistribMulAction : MulDistribMulAction (N.Equiv N) (N.gaugeGroup R) where
  smul σ g := reindex σ g
  one_smul g := reindex_one g
  mul_smul σ τ g := (reindex_reindex τ σ g).symm
  smul_one σ := map_one (reindex σ)
  smul_mul σ g h := map_mul (reindex σ) g h

/-- The action of an automorphism of the fusion rules on gauges is transport along it. -/
@[simp]
theorem smul_eq_reindex (σ : N.Equiv N) (g : N.gaugeGroup R) : σ • g = reindex σ g := (rfl)

end Semiring

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {R : Type v} [CommSemiring R]

/-- The change of the left composite fusion basis commutes with relabeling. -/
theorem left_reindex (σ : N.Equiv N') (g : N.gaugeGroup R) (a b c d : ι') :
    left (reindex σ g) a b c d = (σ.symm.leftCongr a b c d).symm.reindexGL R
      (left g (σ.symm a) (σ.symm b) (σ.symm c) (σ.symm d)) := by
  ext1
  rw [_root_.Equiv.coe_reindexGL, _root_.Equiv.symm_symm, left_val, left_val,
    Equiv.coe_leftCongr, Matrix.submatrix_blockDiagonal'_sigmaMap _ (EquivLike.injective σ.symm)]
  simp only [reindex_val, Matrix.kroneckerMap_submatrix_submatrix]

/-- The change of the right composite fusion basis commutes with relabeling. -/
theorem right_reindex (σ : N.Equiv N') (g : N.gaugeGroup R) (a b c d : ι') :
    right (reindex σ g) a b c d = (σ.symm.rightCongr a b c d).symm.reindexGL R
      (right g (σ.symm a) (σ.symm b) (σ.symm c) (σ.symm d)) := by
  ext1
  rw [_root_.Equiv.coe_reindexGL, _root_.Equiv.symm_symm, right_val, right_val,
    Equiv.coe_rightCongr, Matrix.submatrix_blockDiagonal'_sigmaMap _ (EquivLike.injective σ.symm)]
  simp only [reindex_val, Matrix.kroneckerMap_submatrix_submatrix]

end gaugeGroup

end FusionRules

namespace FSymbols

open FusionRules

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {R : Type v} [CommSemiring R]

/-- **Relabeling is equivariant for the gauge actions**: changing the fusion bases by `g` and then
relabeling along `σ` is relabeling along `σ` and then changing the fusion bases by the transported
gauge. -/
@[simp]
theorem reindex_smul (σ : N.Equiv N') (g : N.gaugeGroup R) (P : FSymbols R N) :
    (g • P).reindex σ = gaugeGroup.reindex σ g • P.reindex σ := by
  ext1
  funext a b c d
  simp only [reindex_F, gaugeGroup.smul_fSymbols_F, gaugeGroup.change_def,
    gaugeGroup.left_reindex, gaugeGroup.right_reindex, ← map_inv,
    _root_.Equiv.coe_reindexGL, _root_.Equiv.symm_symm, Matrix.submatrix_mul_equiv]

end FSymbols

namespace FusionRules

/-- The **group of relabelings and gauges** of fusion rules `N` over `R`: the semidirect product of
the normalized gauges and the automorphisms of `N`, which act on the gauges by transport. -/
abbrev RelabelingGaugeGroup (N : FusionRules ι) (R : Type v) [Semiring R] : Type (max u v) :=
  N.gaugeGroup R ⋊[MulDistribMulAction.toMulAut (N.Equiv N) (N.gaugeGroup R)] N.Equiv N

namespace RelabelingGaugeGroup

variable [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]

/-- Relabelings and gauges act together on F-symbols: first relabel, then change the fusion
bases. -/
instance instSMulFSymbols : SMul (N.RelabelingGaugeGroup R) (FSymbols R N) where
  smul x P := x.left • P.reindex x.right

theorem smul_eq (x : N.RelabelingGaugeGroup R) (P : FSymbols R N) :
    x • P = x.left • P.reindex x.right := (rfl)

/-- The joint action of relabelings and gauges on F-symbols is a group action. -/
instance instMulActionFSymbols : MulAction (N.RelabelingGaugeGroup R) (FSymbols R N) where
  one_smul P := by
    rw [smul_eq, SemidirectProduct.one_left, SemidirectProduct.one_right,
      FSymbols.reindex_one, one_smul]
  mul_smul x y P := by
    rw [smul_eq, smul_eq, smul_eq, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
      gaugeGroup.smul_eq_reindex, Equiv.mul_def, mul_smul, FSymbols.reindex_smul,
      FSymbols.reindex_reindex]

/-- A gauge, as an element of the combined group, acts by the gauge action. -/
@[simp]
theorem inl_smul (g : N.gaugeGroup R) (P : FSymbols R N) :
    (SemidirectProduct.inl g : N.RelabelingGaugeGroup R) • P = g • P := by
  rw [smul_eq, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    FSymbols.reindex_one]

/-- An automorphism of the fusion rules, as an element of the combined group, acts by
relabeling. -/
@[simp]
theorem inr_smul (σ : N.Equiv N) (P : FSymbols R N) :
    (SemidirectProduct.inr σ : N.RelabelingGaugeGroup R) • P = P.reindex σ := by
  rw [smul_eq, SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_smul]

end RelabelingGaugeGroup

end FusionRules

end TauCeti
