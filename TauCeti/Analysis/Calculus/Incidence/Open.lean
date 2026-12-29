/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Transversality of two maps on a compact set is `C¹`-open

Two maps `a : A → V` and `b : B → V` between real normed spaces are transverse at a point of
incidence `a x = b y` when the ranges of `Da(x)` and `Db(y)` span `V`. If this holds at all points
of incidence `(x, y)` in a compact set `Q ⊆ A × B`, it still holds on `Q` for all maps which are
`C¹`-close to `a` and `b` on `Q`
(`IsCompact.exists_pos_forall_range_fderiv_sup_range_fderiv_eq_top`).

For the graph of a map and a linear subspace, which is not compact, see
`IsCompact.exists_pos_forall_range_id_prod_fderiv_sup_eq_top`.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 3, Theorem 2.1.
-/

public section

open Function Metric Set

variable {A B V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Transversality on a compact set is `C¹`-open.** Let `a : A → V` and `b : B → V` be maps which
are continuous together with their derivatives on the projections of a compact set `Q ⊆ A × B`, and
transverse at every point of incidence `a x = b y` with `(x, y) ∈ Q`. Then for some `δ > 0` the same
holds for all maps `a'` and `b'` within `δ` of `a` and `b`, in value and in first derivative, at the
points of `Q`. -/
theorem IsCompact.exists_pos_forall_range_fderiv_sup_range_fderiv_eq_top {Q : Set (A × B)}
    (hQ : IsCompact Q) {a : A → V} {b : B → V} (ha : ContinuousOn a (Prod.fst '' Q))
    (ha' : ContinuousOn (fderiv ℝ a) (Prod.fst '' Q)) (hb : ContinuousOn b (Prod.snd '' Q))
    (hb' : ContinuousOn (fderiv ℝ b) (Prod.snd '' Q))
    (htr : ∀ p ∈ Q, a p.1 = b p.2 → (fderiv ℝ a p.1).range ⊔ (fderiv ℝ b p.2).range = ⊤) :
    ∃ δ > 0, ∀ (a' : A → V) (b' : B → V),
      (∀ p ∈ Q, ‖a' p.1 - a p.1‖ < δ ∧ ‖fderiv ℝ a' p.1 - fderiv ℝ a p.1‖ < δ ∧
        ‖b' p.2 - b p.2‖ < δ ∧ ‖fderiv ℝ b' p.2 - fderiv ℝ b p.2‖ < δ) →
      ∀ p ∈ Q, a' p.1 = b' p.2 →
        (fderiv ℝ a' p.1).range ⊔ (fderiv ℝ b' p.2).range = ⊤ := by
  -- The quadruples `(v, S, w, T)` such that `v = w` implies `range S ⊔ range T = ⊤` form an open
  -- set: incidence is closed, and surjectivity of `S.coprod T` is open.
  let O : Set ((V × (A →L[ℝ] V)) × (V × (B →L[ℝ] V))) :=
    {q | q.1.1 = q.2.1 → q.1.2.range ⊔ q.2.2.range = ⊤}
  have hO : IsOpen O := by
    have hc : Continuous fun q : (V × (A →L[ℝ] V)) × (V × (B →L[ℝ] V)) ↦ q.1.2.coprod q.2.2 := by
      have h : (fun q : (V × (A →L[ℝ] V)) × (V × (B →L[ℝ] V)) ↦ q.1.2.coprod q.2.2) = fun q ↦
          q.1.2.comp (ContinuousLinearMap.fst ℝ A B) +
            q.2.2.comp (ContinuousLinearMap.snd ℝ A B) := by
        funext q; ext <;> simp
      rw [h]
      exact ((continuous_snd.comp continuous_fst).clm_comp continuous_const).add
        ((continuous_snd.comp continuous_snd).clm_comp continuous_const)
    have hopen := (isClosed_eq (continuous_fst.comp continuous_fst)
      (continuous_fst.comp continuous_snd)).isOpen_compl.union
      (TauCeti.isOpen_setOf_surjective.preimage hc)
    convert hopen using 1
    ext q
    simp [O, imp_iff_not_or, ContinuousLinearMap.surjective_coprod_iff]
  -- The quadruples of `a` and `b` on `Q` form a compact subset, with a thickening inside the set.
  let j : A × B → (V × (A →L[ℝ] V)) × (V × (B →L[ℝ] V)) :=
    fun p ↦ ((a p.1, fderiv ℝ a p.1), (b p.2, fderiv ℝ b p.2))
  have hj : ContinuousOn j Q :=
    ((ha.prodMk ha').comp continuousOn_fst (mapsTo_image _ _)).prodMk
      ((hb.prodMk hb').comp continuousOn_snd (mapsTo_image _ _))
  obtain ⟨δ, hδ, hδO⟩ := (hQ.image_of_continuousOn hj).exists_thickening_subset_open hO (by
    rintro _ ⟨p, hp, rfl⟩
    exact htr p hp)
  refine ⟨δ, hδ, fun a' b' h p hp ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h p hp
  refine hδO (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hp, ?_⟩ :
    ((a' p.1, fderiv ℝ a' p.1), (b' p.2, fderiv ℝ b' p.2)) ∈ thickening δ (j '' Q))
  simp only [j, dist_eq_norm]
  rw [Prod.norm_def]
  exact max_lt (max_lt h1 h2) (max_lt h3 h4)
