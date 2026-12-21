/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TwoGeneration
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.RankOne
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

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

namespace TauCeti

open Matrix

/-- Opposite nonidentity transvections over a prime field generate the determinant kernel. -/
theorem closure_pair_transvectionUnit_eq_ker_det {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    closure {transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) a,
      transvectionUnit one_ne_zero b} = GeneralLinearGroup.det.ker := by
  apply le_antisymm
  · rw [closure_le]
    simp [Set.insert_subset_iff, MonoidHom.mem_ker]
  rw [← SpecialLinearGroup.range_toGL_eq_ker_det]
  apply SpecialLinearGroup.toGL.sl2_range_le_of_transvection_mem
  · intro t
    rw [toGL_transvection_eq_transvectionUnit]
    exact transvectionUnit_mem_of_ne_zero _ _ ha (subset_closure (by simp)) t
  · intro t
    rw [toGL_transvection_eq_transvectionUnit]
    exact transvectionUnit_mem_of_ne_zero _ _ hb (subset_closure (by simp)) t

end TauCeti

namespace Matrix.SpecialLinearGroup

/-- An upper and a lower nonidentity transvection generate `SL₂(𝔽ₚ)`. -/
theorem closure_pair_transvection_eq_top {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    closure {transvection (zero_ne_one : (0 : Fin 2) ≠ 1) a,
      transvection one_ne_zero b} = ⊤ := by
  apply Subgroup.map_injective toGL_injective
  simp only [MonoidHom.map_closure, Set.image_pair, toGL_transvection_eq_transvectionUnit,
    closure_pair_transvectionUnit_eq_ker_det ha hb, Subgroup.map_top, range_toGL_eq_ker_det]

/-- The two standard transvections generate over a commutative ring of characteristic `p`
exactly when the ring has `p` elements. In particular they do not generate over the field of
nine elements. -/
theorem closure_pair_transvection_one_eq_top_iff (R : Type*) [CommRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] :
    closure {transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : R),
      transvection one_ne_zero 1} = ⊤ ↔ Nat.card R = p := by
  let f := ZMod.castHom (dvd_refl p) R
  have hinj : Function.Injective f := ZMod.castHom_injective R
  have hr := congrArg (Subgroup.map (map (n := Fin 2) f))
    (closure_pair_transvection_eq_top (p := p) one_ne_zero one_ne_zero)
  simp only [MonoidHom.map_closure, Set.image_pair, map_transvection, map_one, Subgroup.map_top]
    at hr
  rw [hr, eq_top_iff]
  constructor
  · intro h
    have hsurj : Function.Surjective f := by
      intro x
      have hx := (mem_range_map_iff hinj _).mp
        (h (Subgroup.mem_top (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) x))) 0 1
      rw [transvection_apply_same] at hx
      exact hx
    rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_zmod]
  · intro h g _
    have := Nat.finite_of_card_ne_zero (h.symm ▸ (Fact.out : p.Prime).ne_zero : Nat.card R ≠ 0)
    have hf := hinj.bijective_of_nat_card_le (by rw [Nat.card_zmod, h])
    exact (mem_range_map_iff hinj g).mpr fun i j ↦ hf.surjective (g i j)

end Matrix.SpecialLinearGroup

namespace LinearMap.GeneralLinearGroup

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

private theorem exists_transvectionUnit_of_fixed_basis
    (B : Module.Basis (Fin 2) (ZMod p) V) {i j : Fin 2} (hij : i ≠ j)
    (g : GeneralLinearGroup (ZMod p) V) (hg : orderOf g = p) (hi : g.val (B i) = B i) :
    ∃ a : ZMod p, a ≠ 0 ∧
      Units.mapEquiv (LinearMap.toMatrixAlgEquiv B).toMulEquiv g = transvectionUnit hij a := by
  let e := Units.mapEquiv (LinearMap.toMatrixAlgEquiv B).toMulEquiv
  let A := (e g).val
  have hcol (k : Fin 2) : A k i = if k = i then 1 else 0 := by
    simp [A, e, LinearMap.toMatrixAlgEquiv_apply, hi, Finsupp.single_apply]
  have hdet : A.det = 1 := by
    have hpow : A ^ p = 1 := by
      unfold A
      rw [← Units.val_pow_eq_pow_val, ← map_pow, orderOf_dvd_iff_pow_eq_one.mp hg.dvd, map_one,
        Units.val_one]
    rw [← ZMod.pow_card A.det, ← Matrix.det_pow, hpow, Matrix.det_one]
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

/-- **Serre's Proposition 15.** Two elements of order `p` fixing independent vectors in
a plane over `𝔽ₚ` generate precisely the special linear group. -/
theorem closure_pair_eq_range_specialLinearGroup_of_orderOf_eq
    (g h : GeneralLinearGroup (ZMod p) V) (hd : Module.finrank (ZMod p) V = 2)
    (hg : orderOf g = p) (hh : orderOf h = p) {v w : V}
    (hv : g.val v = v) (hw : h.val w = w) (hli : LinearIndependent (ZMod p) ![v, w]) :
    closure {g, h} = (_root_.SpecialLinearGroup.toGeneralLinearGroup
      (R := ZMod p) (V := V)).range := by
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hd])
  let e := Units.mapEquiv (LinearMap.toMatrixAlgEquiv B).toMulEquiv
  obtain ⟨a, ha, hga⟩ := exists_transvectionUnit_of_fixed_basis B zero_ne_one g hg
    (by simpa [B] using hv)
  obtain ⟨b, hb, hhb⟩ := exists_transvectionUnit_of_fixed_basis B one_ne_zero h hh
    (by simpa [B] using hw)
  ext x
  rw [← Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective, MonoidHom.map_closure,
    Set.image_pair, MulEquiv.coe_toMonoidHom, hga, hhb]
  rw [closure_pair_transvectionUnit_eq_ker_det ha hb, MonoidHom.mem_ker, MonoidHom.mem_range',
    _root_.SpecialLinearGroup.mem_range_toGeneralLinearGroup_iff]
  simp only [← Units.val_inj, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one,
    LinearEquiv.coe_det, e, Units.coe_mapEquiv]
  exact Eq.congr_left (LinearMap.det_toMatrix B x.val)

end LinearMap.GeneralLinearGroup

/-- A subgroup of the general linear group of a plane over a prime field contains the
special linear group if it has two elements of order `p` stabilizing distinct lines. -/
theorem Subgroup.range_specialLinearGroup_le_of_stable_lines
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (H : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V)) (hd : Module.finrank (ZMod p) V = 2)
    {g h : LinearMap.GeneralLinearGroup (ZMod p) V} (hg : g ∈ H) (hh : h ∈ H)
    (hgp : orderOf g = p) (hhp : orderOf h = p) {L M : Submodule (ZMod p) V}
    (hL : Module.finrank (ZMod p) L = 1) (hM : Module.finrank (ZMod p) M = 1)
    (hne : L ≠ M) (hgL : L.map g.val ≤ L) (hhM : M.map h.val ≤ M) :
    (SpecialLinearGroup.toGeneralLinearGroup (R := ZMod p) (V := V)).range ≤ H := by
  have fixed (u : LinearMap.GeneralLinearGroup (ZMod p) V) (hu : orderOf u = p)
      (D : Submodule (ZMod p) V) (hD : Module.finrank (ZMod p) D = 1)
      (hs : D.map u.val ≤ D) : ∃ v ∈ D, v ≠ 0 ∧ u.val v = v := by
    obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp hD
    obtain ⟨c, hc⟩ := hspan ⟨u.val v, hs ⟨v, v.prop, rfl⟩⟩
    have hv' : (v : V) ≠ 0 := Subtype.coe_ne_coe.mpr hv
    have he : Module.End.HasEigenvector u.val c (v : V) :=
      ⟨Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hc.symm), hv'⟩
    have hp := he.pow_apply p
    rw [← Units.val_pow_eq_pow_val, orderOf_dvd_iff_pow_eq_one.mp hu.dvd, Units.val_one,
      one_apply_eq_self, ZMod.pow_card] at hp
    exact ⟨v, v.prop, hv', he.apply_eq_smul.trans hp.symm⟩
  obtain ⟨v, hv, hv₀, hgv⟩ := fixed g hgp L hL hgL
  obtain ⟨w, hw, hw₀, hhw⟩ := fixed h hhp M hM hhM
  have hli : LinearIndependent (ZMod p) ![v, w] := by
    refine linearIndependent_fin2.mpr ⟨hw₀, fun a ha ↦ hne ?_⟩
    have hvm : v ∈ M := by
      have ha' : a • w = v := ha
      rw [← ha']
      exact M.smul_mem a hw
    exact (eq_span_singleton_of_mem_of_finrank_eq_one hL hv hv₀).trans
      (eq_span_singleton_of_mem_of_finrank_eq_one hM hvm hv₀).symm
  rw [← g.closure_pair_eq_range_specialLinearGroup_of_orderOf_eq h hd hgp hhp hgv hhw hli,
    closure_le]
  exact Set.insert_subset hg (Set.singleton_subset_iff.mpr hh)
