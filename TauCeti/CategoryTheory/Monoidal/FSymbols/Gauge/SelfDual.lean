/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Transport

/-!
# The zigzag entry under gauges and relabelings

Let `a` and `b` be labels for which the unit occurs at most once in `b ⊗ a` and in `a ⊗ b`. The
zigzag entry is the entry `F^{bab}_b[(u, i, 0), (u, k, 0)]` at the unit channels. For dual labels it
is the scalar by which the zigzag composite of the two basis vectors differs from the identity.

A normalized gauge `g` multiplies this entry by the quotient of its scalars on `b ⊗ a → u` and on
`a ⊗ b → u`. For `b = a` the two scalars cancel, so the entry `F^{aaa}_a[(u, i, 0), (u, k, 0)]` of a
label with `N_{aa}^u ≤ 1` is an invariant of the gauge class, and a relabeling only moves it. It
can therefore separate F-symbols with the same fusion rules.

## Main results

* `TauCeti.FusionRules.gaugeGroup.smul_F_unit_unit`: the effect of a gauge on the zigzag entry.
* `TauCeti.FusionRules.gaugeGroup.smul_F_unit_unit_self`: gauge invariance for `b = a`.
* `TauCeti.FSymbols.smul_reindex_F_unit_unit_self`: invariance under a relabeling and a gauge.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.2, equation (186), for the zigzag scalar of a pair of dual labels.
-/

public section

namespace TauCeti

universe u u' v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {ι' : Type u'} [Fintype ι'] [DecidableEq ι']
  {R : Type v} [CommSemiring R] {N : FusionRules ι} {N' : FusionRules ι'}

namespace FusionRules.gaugeGroup

/-- A normalized gauge multiplies the zigzag entry of `b, a` by its scalar on `b ⊗ a → u` and the
inverse of its scalar on `a ⊗ b → u`. -/
theorem smul_F_unit_unit (g : N.gaugeGroup R) (P : PreFSymbols R N) {a b : ι}
    (hba : N.N b a N.unit ≤ 1) (hab : N.N a b N.unit ≤ 1)
    (i : Fin (N.N b a N.unit)) (k : Fin (N.N a b N.unit)) :
    (g • P).F b a b b ⟨N.unit, i, N.unitLeft b⟩ ⟨N.unit, k, N.unitRight b⟩ =
      (g.val b a N.unit).val i i *
        P.F b a b b ⟨N.unit, i, N.unitLeft b⟩ ⟨N.unit, k, N.unitRight b⟩ *
          (g.val a b N.unit).inv k k := by
  have := Fin.subsingleton_iff_le_one.2 hba
  have := Fin.subsingleton_iff_le_one.2 hab
  rw [smul_preFSymbols_F, change_apply, Fintype.sum_subsingleton _ k,
    Fintype.sum_subsingleton _ (N.unitRight b), Fintype.sum_subsingleton _ i,
    Fintype.sum_subsingleton _ (N.unitLeft b)]
  simp

/-- The zigzag entry of `a, a` is gauge invariant if the unit occurs at most once in `a ⊗ a`. -/
theorem smul_F_unit_unit_self (g : N.gaugeGroup R) (P : PreFSymbols R N) {a : ι}
    (ha : N.N a a N.unit ≤ 1) (i k : Fin (N.N a a N.unit)) :
    (g • P).F a a a a ⟨N.unit, i, N.unitLeft a⟩ ⟨N.unit, k, N.unitRight a⟩ =
      P.F a a a a ⟨N.unit, i, N.unitLeft a⟩ ⟨N.unit, k, N.unitRight a⟩ := by
  have := Fin.subsingleton_iff_le_one.2 ha
  obtain rfl : i = k := Subsingleton.elim i k
  -- The two scalars of the gauge are the same entry of a `1 × 1` matrix and of its inverse.
  have hg : (g.val a a N.unit).val i i * (g.val a a N.unit).inv i i = 1 := by
    have h := congrFun (congrFun (g.val a a N.unit).val_inv i) i
    rwa [Matrix.mul_apply, Fintype.sum_subsingleton _ i, Matrix.one_apply_eq] at h
  rw [smul_F_unit_unit g P ha ha, mul_right_comm, hg, one_mul]

end FusionRules.gaugeGroup

namespace FSymbols

/-- The zigzag entry of `a, a` is invariant under a relabeling `σ` followed by a gauge, if the unit
occurs at most once in `a ⊗ a`: the new entry at `σ a` is the old entry at `a`. -/
theorem smul_reindex_F_unit_unit_self (g : N'.gaugeGroup R) (σ : N.Equiv N') (P : FSymbols R N)
    {a : ι} (ha : N.N a a N.unit ≤ 1) (i k : Fin (N.N a a N.unit))
    (i' k' : Fin (N'.N (σ a) (σ a) N'.unit)) :
    (g • P.reindex σ).F (σ a) (σ a) (σ a) (σ a) ⟨N'.unit, i', N'.unitLeft (σ a)⟩
        ⟨N'.unit, k', N'.unitRight (σ a)⟩ =
      P.F a a a a ⟨N.unit, i, N.unitLeft a⟩ ⟨N.unit, k, N.unitRight a⟩ := by
  -- The original entry, with the label and the unit given only up to equality.
  have key (b e : ι) (hb : b = a) (he : e = N.unit) (i₀ k₀ : Fin (N.N b b e))
      (j₀ : Fin (N.N e b b)) (l₀ : Fin (N.N b e b)) :
      P.F b b b b ⟨e, i₀, j₀⟩ ⟨e, k₀, l₀⟩ =
        P.F a a a a ⟨N.unit, i, N.unitLeft a⟩ ⟨N.unit, k, N.unitRight a⟩ := by
    subst hb he
    have := Fin.subsingleton_iff_le_one.2 ha
    rw [Subsingleton.elim i₀ i, Subsingleton.elim k₀ k, Subsingleton.elim j₀ (N.unitLeft b),
      Subsingleton.elim l₀ (N.unitRight b)]
  have hσ : N'.N (σ a) (σ a) N'.unit ≤ 1 := by
    rwa [← σ.map_unit, σ.map_N]
  rw [FusionRules.gaugeGroup.smul_fSymbols_toPreFSymbols,
    FusionRules.gaugeGroup.smul_F_unit_unit_self g _ hσ, reindex_F, Matrix.submatrix_apply,
    FusionRules.Equiv.leftCongr_mk, FusionRules.Equiv.rightCongr_mk]
  exact key _ _ (σ.symm_apply_apply a) σ.symm.map_unit _ _ _ _

end FSymbols

end TauCeti
