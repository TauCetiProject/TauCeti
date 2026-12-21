/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.Generation

/-!
# Generating the special linear group of a plane over a prime field

Two elements of order `p` fixing independent vectors generate the special linear group.
This detects large subgroups of `GL₂` from their elements of order `p`. In the basis of
fixed vectors the generators are opposite transvections. The prime field assumption lets
us obtain every parameter by taking powers, via `TauCeti.transvectionUnit_mem_of_ne_zero`.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), Proposition 15, p. 280.
-/

public section

open Subgroup TauCeti

variable {p : ℕ} [Fact p.Prime]

namespace LinearMap.GeneralLinearGroup

/-- An order-`p` automorphism of a plane over a field of characteristic `p` that fixes the
`i`th basis vector is a nonidentity transvection in the `(i,j)` position in that basis. -/
theorem exists_transvectionUnit_of_fixed_basis
    {K V : Type*} [Field K] [CharP K p] [AddCommGroup V] [Module K V]
    (g : GeneralLinearGroup K V) (B : Module.Basis (Fin 2) K V)
    {i j : Fin 2} (hij : i ≠ j) (hg : orderOf g = p) (hi : g.val (B i) = B i) :
    ∃ a : K, a ≠ 0 ∧ B.toGL g.toLinearEquiv = transvectionUnit hij a := by
  let e := (generalLinearEquiv K V).trans B.toGL
  let A := (e g).val
  have hcol (k : Fin 2) : A k i = if k = i then 1 else 0 := by
    simp only [A, e, MulEquiv.trans_apply, B.coe_toGL, LinearMap.toMatrix_apply,
      generalLinearEquiv_to_linearMap, hi, Module.Basis.repr_self, Finsupp.single_apply]
  have hdet : A.det = 1 := by
    have hpow : A ^ p = 1 := by
      unfold A
      rw [← Units.val_pow_eq_pow_val, ← map_pow, orderOf_dvd_iff_pow_eq_one.mp hg.dvd, map_one,
        Units.val_one]
    apply frobenius_inj K p
    rw [map_one, _root_.frobenius_def, ← Matrix.det_pow, hpow, Matrix.det_one]
  have heq : e g = transvectionUnit hij (A i j) := by
    apply Units.ext
    rw [coe_transvectionUnit_eq_one_add_single]
    rw [Matrix.det_fin_two] at hdet
    dsimp only [A] at hcol hdet ⊢
    fin_cases i <;> fin_cases j <;> simp at hij hcol
    all_goals simp [hcol] at hdet
    all_goals
      ext k l
      fin_cases k <;> fin_cases l <;> simp [hcol, hdet]
  refine ⟨A i j, ?_, heq⟩
  intro hz
  rw [hz, transvectionUnit_zero] at heq
  have hone := e.injective (heq.trans (map_one e).symm)
  exact (Fact.out : p.Prime).ne_one (hg.symm.trans (by rw [hone, orderOf_one]))

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- **Generation criterion used in Serre's Proposition 15.** Two elements of order `p` fixing
independent vectors in a plane over `𝔽ₚ` generate precisely the special linear group. -/
theorem closure_pair_eq_range_toGeneralLinearGroup_of_orderOf_eq
    (g h : GeneralLinearGroup (ZMod p) V) (hd : Module.finrank (ZMod p) V = 2)
    (hg : orderOf g = p) (hh : orderOf h = p) {v w : V}
    (hv : g.val v = v) (hw : h.val w = w) (hli : LinearIndependent (ZMod p) ![v, w]) :
    closure {g, h} = (_root_.SpecialLinearGroup.toGeneralLinearGroup
      (R := ZMod p) (V := V)).range := by
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hd])
  let e := (generalLinearEquiv (ZMod p) V).trans B.toGL
  obtain ⟨a, ha, hga⟩ := g.exists_transvectionUnit_of_fixed_basis B zero_ne_one hg
    (by simpa [B] using hv)
  obtain ⟨b, hb, hhb⟩ := h.exists_transvectionUnit_of_fixed_basis B one_ne_zero hh
    (by simpa [B] using hw)
  -- The basis map is the chosen coordinate equivalence on general linear group elements.
  change e g = _ at hga
  change e h = _ at hhb
  ext x
  rw [← Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective, MonoidHom.map_closure,
    Set.image_pair, MulEquiv.coe_toMonoidHom, hga, hhb]
  rw [closure_pair_transvectionUnit_eq_ker_det ha hb, MonoidHom.mem_ker, MonoidHom.mem_range',
    _root_.SpecialLinearGroup.mem_range_toGeneralLinearGroup_iff]
  -- The coordinate equivalence sends `x` to the matrix of its linear equivalence.
  change (B.toGL x.toLinearEquiv).det = 1 ↔ x.toLinearEquiv.det = 1
  rw [B.det_toGL]

end LinearMap.GeneralLinearGroup

/-- A subgroup of the general linear group of a plane over a prime field contains the
special linear group if it has two elements of order `p` stabilizing distinct lines. -/
theorem Subgroup.range_toGeneralLinearGroup_le_of_stable_lines
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (H : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V)) (hd : Module.finrank (ZMod p) V = 2)
    {g h : LinearMap.GeneralLinearGroup (ZMod p) V} (hg : g ∈ H) (hh : h ∈ H)
    (hgp : orderOf g = p) (hhp : orderOf h = p) {L M : Submodule (ZMod p) V}
    (hL : Module.finrank (ZMod p) L = 1) (hM : Module.finrank (ZMod p) M = 1)
    (hne : L ≠ M) (hgL : L.map g.val ≤ L) (hhM : M.map h.val ≤ M) :
    (SpecialLinearGroup.toGeneralLinearGroup (R := ZMod p) (V := V)).range ≤ H := by
  obtain ⟨v, hv, hv₀, hgv⟩ := g.exists_ne_zero_fixed_of_stable_line
    (orderOf_dvd_iff_pow_eq_one.mp hgp.dvd) L hL hgL
  obtain ⟨w, hw, hw₀, hhw⟩ := h.exists_ne_zero_fixed_of_stable_line
    (orderOf_dvd_iff_pow_eq_one.mp hhp.dvd) M hM hhM
  have hli : LinearIndependent (ZMod p) ![v, w] := by
    refine linearIndependent_fin2.mpr ⟨hw₀, fun a ha ↦ hne ?_⟩
    have hvm : v ∈ M := by
      have haw : a • w = v := by simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using ha
      exact haw ▸ M.smul_mem a hw
    exact (eq_span_singleton_of_mem_of_finrank_eq_one hL hv hv₀).trans
      (eq_span_singleton_of_mem_of_finrank_eq_one hM hvm hv₀).symm
  rw [← g.closure_pair_eq_range_toGeneralLinearGroup_of_orderOf_eq h hd hgp hhp hgv hhw hli,
    closure_le]
  exact Set.insert_subset hg (Set.singleton_subset_iff.mpr hh)
