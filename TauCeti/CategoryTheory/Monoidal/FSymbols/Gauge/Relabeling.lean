/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Transport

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
* `TauCeti.FusionRules.relabelingGaugeGroup`: the semidirect product of the normalized gauges and
  the automorphisms of the fusion rules.
* `TauCeti.FusionRules.relabelingGaugeGroup.instMulActionFSymbols`: its action on F-symbols.

## Main results

* `TauCeti.FSymbols.reindex_smul`: relabeling F-symbols is equivariant for the gauge actions.
* `TauCeti.FusionRules.relabelingGaugeGroup.smul_eq`: the pair of a gauge `g` and a relabeling `σ`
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

/-- Entries of the matrices of a gauge agree when their labels are equal and their indices have
equal values. -/
private theorem val_congr (g : N.gaugeGroup R) {a b c a' b' c' : ι} (ha : a = a') (hb : b = b')
    (hc : c = c') {i j : Fin (N.N a b c)} {i' j' : Fin (N.N a' b' c')} (hi : (i : ℕ) = i')
    (hj : (j : ℕ) = j') : (g.val a b c).val i j = (g.val a' b' c').val i' j' := by
  subst ha hb hc
  rw [Fin.ext hi, Fin.ext hj]

/-- Transport of normalized gauges along an isomorphism of fusion rules `σ : N.Equiv N'`: the
matrix on the fusion space of `a, b, c` is the original one on the fusion space of
`σ⁻¹ a, σ⁻¹ b, σ⁻¹ c`. -/
def reindex (σ : N.Equiv N') : N.gaugeGroup R →* N'.gaugeGroup R where
  toFun g := ⟨fun a b c ↦ Units.map
      (Matrix.reindexRingEquiv R (σ.symm.finCongr a b c).symm).toRingHom.toMonoidHom
      (g.val (σ.symm a) (σ.symm b) (σ.symm c)), (mem_gaugeGroup _).mpr <| by
    have key {a b c : ι} (h : g.val a b c = 1) {n : ℕ} (e : Fin (N.N a b c) ≃ Fin n) :
        Units.map (Matrix.reindexRingEquiv R e).toRingHom.toMonoidHom (g.val a b c) = 1 := by
      rw [h, map_one]
    have hu {u : ι} (hu : u = N.unit) (a : ι) : g.val u a a = 1 ∧ g.val a u a = 1 := by
      subst hu
      exact ⟨unit_left g a, unit_right g a⟩
    exact fun a ↦ ⟨key (hu σ.symm.map_unit _).1 _, key (hu σ.symm.map_unit _).2 _⟩⟩
  map_one' := Subtype.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ map_one _
  map_mul' g h := Subtype.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ map_mul _ _ _

/-- The matrices of a transported gauge. -/
@[simp]
theorem reindex_val (σ : N.Equiv N') (g : N.gaugeGroup R) (a b c : ι') :
    ((reindex σ g).val a b c).val = (g.val (σ.symm a) (σ.symm b) (σ.symm c)).val.submatrix
      (σ.symm.finCongr a b c) (σ.symm.finCongr a b c) := (rfl)

/-- The inverse matrices of a transported gauge. -/
theorem reindex_inv (σ : N.Equiv N') (g : N.gaugeGroup R) (a b c : ι') :
    ((reindex σ g).val a b c).inv = (g.val (σ.symm a) (σ.symm b) (σ.symm c)).inv.submatrix
      (σ.symm.finCongr a b c) (σ.symm.finCongr a b c) := (rfl)

/-- Transport along the identity does nothing. -/
@[simp]
theorem reindex_refl (g : N.gaugeGroup R) : reindex (Equiv.refl N) g = g := by
  refine Subtype.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ Units.ext ?_
  ext i j
  rw [reindex_val, Matrix.submatrix_apply]
  exact val_congr g (by simp) (by simp) (by simp) (Equiv.coe_finCongr _ _) (Equiv.coe_finCongr _ _)

/-- Transport along a composite is the composite of the transports. -/
@[simp]
theorem reindex_reindex (σ : N.Equiv N') (τ : N'.Equiv N'') (g : N.gaugeGroup R) :
    reindex τ (reindex σ g) = reindex (σ.trans τ) g := by
  refine Subtype.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ Units.ext ?_
  ext i j
  simp only [reindex_val, Matrix.submatrix_apply]
  exact val_congr g (by simp [← Equiv.coe_toEquiv_symm]) (by simp [← Equiv.coe_toEquiv_symm])
    (by simp [← Equiv.coe_toEquiv_symm]) (by simp) (by simp)

/-- Relabelings act on normalized gauges by group automorphisms. -/
instance instMulDistribMulAction : MulDistribMulAction (N.Equiv N) (N.gaugeGroup R) where
  smul σ g := reindex σ g
  one_smul g := reindex_refl g
  mul_smul σ τ g := (reindex_reindex τ σ g).symm
  smul_one σ := map_one (reindex σ)
  smul_mul σ g h := map_mul (reindex σ) g h

theorem smul_eq_reindex (σ : N.Equiv N) (g : N.gaugeGroup R) : σ • g = reindex σ g := (rfl)

end Semiring

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {R : Type v} [CommSemiring R]

/-- The change of the left composite fusion basis commutes with relabeling. -/
theorem left_reindex_val (σ : N.Equiv N') (g : N.gaugeGroup R) (a b c d : ι') :
    (left (reindex σ g) a b c d).val =
      (left g (σ.symm a) (σ.symm b) (σ.symm c) (σ.symm d)).val.submatrix
        (σ.symm.leftCongr a b c d) (σ.symm.leftCongr a b c d) := by
  ext ⟨e, i, j⟩ ⟨e', i', j'⟩
  rw [left_val, left_val, Matrix.submatrix_apply, Equiv.leftCongr_mk, Equiv.leftCongr_mk]
  obtain rfl | h := eq_or_ne e e'
  · simp only [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, reindex_val,
      Matrix.submatrix_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h,
      Matrix.blockDiagonal'_apply_ne _ _ _ ((EquivLike.injective σ.symm).ne h)]

/-- The inverse change of the left composite fusion basis commutes with relabeling. -/
theorem left_reindex_inv_val (σ : N.Equiv N') (g : N.gaugeGroup R) (a b c d : ι') :
    ((left (reindex σ g) a b c d)⁻¹).val =
      ((left g (σ.symm a) (σ.symm b) (σ.symm c) (σ.symm d))⁻¹).val.submatrix
        (σ.symm.leftCongr a b c d) (σ.symm.leftCongr a b c d) := by
  ext ⟨e, i, j⟩ ⟨e', i', j'⟩
  rw [left_inv_val, left_inv_val, Matrix.submatrix_apply, Equiv.leftCongr_mk, Equiv.leftCongr_mk]
  obtain rfl | h := eq_or_ne e e'
  · simp only [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, reindex_inv,
      Matrix.submatrix_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h,
      Matrix.blockDiagonal'_apply_ne _ _ _ ((EquivLike.injective σ.symm).ne h)]

/-- The change of the right composite fusion basis commutes with relabeling. -/
theorem right_reindex_val (σ : N.Equiv N') (g : N.gaugeGroup R) (a b c d : ι') :
    (right (reindex σ g) a b c d).val =
      (right g (σ.symm a) (σ.symm b) (σ.symm c) (σ.symm d)).val.submatrix
        (σ.symm.rightCongr a b c d) (σ.symm.rightCongr a b c d) := by
  ext ⟨f, k, l⟩ ⟨f', k', l'⟩
  rw [right_val, right_val, Matrix.submatrix_apply, Equiv.rightCongr_mk, Equiv.rightCongr_mk]
  obtain rfl | h := eq_or_ne f f'
  · simp only [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, reindex_val,
      Matrix.submatrix_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h,
      Matrix.blockDiagonal'_apply_ne _ _ _ ((EquivLike.injective σ.symm).ne h)]

/-- The inverse change of the right composite fusion basis commutes with relabeling. -/
theorem right_reindex_inv_val (σ : N.Equiv N') (g : N.gaugeGroup R) (a b c d : ι') :
    ((right (reindex σ g) a b c d)⁻¹).val =
      ((right g (σ.symm a) (σ.symm b) (σ.symm c) (σ.symm d))⁻¹).val.submatrix
        (σ.symm.rightCongr a b c d) (σ.symm.rightCongr a b c d) := by
  ext ⟨f, k, l⟩ ⟨f', k', l'⟩
  rw [right_inv_val, right_inv_val, Matrix.submatrix_apply, Equiv.rightCongr_mk,
    Equiv.rightCongr_mk]
  obtain rfl | h := eq_or_ne f f'
  · simp only [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, reindex_inv,
      Matrix.submatrix_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h,
      Matrix.blockDiagonal'_apply_ne _ _ _ ((EquivLike.injective σ.symm).ne h)]

end gaugeGroup

end FusionRules

namespace FSymbols

open FusionRules

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {R : Type v} [CommSemiring R]

/-- **Relabeling is equivariant for the gauge actions**: changing the fusion bases by `g` and then
relabeling along `σ` is relabeling along `σ` and then changing the fusion bases by the transported
gauge. -/
theorem reindex_smul (σ : N.Equiv N') (g : N.gaugeGroup R) (P : FSymbols R N) :
    (g • P).reindex σ = gaugeGroup.reindex σ g • P.reindex σ := by
  -- Compare the inverse F-matrices: a gauge changes them by a plain matrix product.
  refine toPreFSymbols_injective (PreFSymbols.ext_Finv ?_)
  funext a b c d
  rw [reindex_Finv, gaugeGroup.smul_fSymbols_toPreFSymbols, gaugeGroup.smul_fSymbols_toPreFSymbols,
    gaugeGroup.smul_preFSymbols_Finv, gaugeGroup.smul_preFSymbols_Finv, reindex_Finv,
    gaugeGroup.right_reindex_val, gaugeGroup.left_reindex_inv_val, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]

/-- Automorphisms of the fusion rules act on F-symbols by relabeling. -/
instance instMulActionEquiv : MulAction (N.Equiv N) (FSymbols R N) where
  smul σ P := P.reindex σ
  one_smul P := P.reindex_refl
  mul_smul σ τ P := (P.reindex_reindex τ σ).symm

theorem smul_eq_reindex (σ : N.Equiv N) (P : FSymbols R N) : σ • P = P.reindex σ := (rfl)

end FSymbols

namespace FusionRules

/-- The **group of relabelings and gauges** of fusion rules `N` over `R`: the semidirect product of
the normalized gauges and the automorphisms of `N`, which act on the gauges by transport. -/
abbrev relabelingGaugeGroup (N : FusionRules ι) (R : Type v) [Semiring R] : Type (max u v) :=
  N.gaugeGroup R ⋊[MulDistribMulAction.toMulAut (N.Equiv N) (N.gaugeGroup R)] N.Equiv N

namespace relabelingGaugeGroup

variable [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]

/-- Relabelings and gauges act together on F-symbols: first relabel, then change the fusion
bases. -/
instance instMulActionFSymbols : MulAction (N.relabelingGaugeGroup R) (FSymbols R N) where
  smul x P := x.left • P.reindex x.right
  one_smul P := by
    change (1 : N.gaugeGroup R) • P.reindex (Equiv.refl N) = P
    rw [one_smul, FSymbols.reindex_refl]
  mul_smul x y P := by
    change (x.left * gaugeGroup.reindex x.right y.left) • P.reindex (y.right.trans x.right) =
      x.left • (y.left • P.reindex y.right).reindex x.right
    rw [mul_smul, FSymbols.reindex_smul, FSymbols.reindex_reindex]

theorem smul_eq (x : N.relabelingGaugeGroup R) (P : FSymbols R N) :
    x • P = x.left • P.reindex x.right := (rfl)

/-- A gauge, as an element of the combined group, acts by the gauge action. -/
@[simp]
theorem inl_smul (g : N.gaugeGroup R) (P : FSymbols R N) :
    (SemidirectProduct.inl g : N.relabelingGaugeGroup R) • P = g • P := by
  rw [smul_eq, SemidirectProduct.left_inl, SemidirectProduct.right_inl, Equiv.one_def,
    FSymbols.reindex_refl]

/-- An automorphism of the fusion rules, as an element of the combined group, acts by
relabeling. -/
@[simp]
theorem inr_smul (σ : N.Equiv N) (P : FSymbols R N) :
    (SemidirectProduct.inr σ : N.relabelingGaugeGroup R) • P = P.reindex σ := by
  rw [smul_eq, SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_smul]

end relabelingGaugeGroup

end FusionRules

end TauCeti
