/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Surgery.Obstruction.Arf
public import TauCeti.Geometry.Manifold.Surgery.Obstruction.Sum
import TauCeti.LinearAlgebra.QuadraticForm.Arf.Classification
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.Two
import Mathlib.Algebra.CharP.Two

/-!
# The simply connected Wall group in dimensions congruent to two modulo four

For odd `q`, an integral surgery form of positive rank and Arf invariant zero contains
an integral hyperbolic plane. Indeed, a nonzero isotropic residue class has a lift with
a unit coordinate. Unimodularity supplies a partner, whose quadratic value can be
cleared by a shear. Iterating the splitting proves that the Arf invariant detects the
zero class. The sum of two forms with equal Arf invariants therefore vanishes.

This computes the additive presentation for the trivial fundamental group in dimension
`4 * k + 2`. See C. T. C. Wall, *Surgery on Compact Manifolds*, Theorem 13A.1.
-/

public section

namespace TauCeti

variable {q : ℕ}

/-- In odd middle dimension, reduction loses no quadratic values. -/
theorem WallQuadraticValue.modTwo_injective (hq : Odd q) :
    Function.Injective (modTwo q) := by
  let e : WallQuadraticValue q ≃+* ZMod 2 :=
    ZMod.ringEquivCongr (by split <;> grind [Nat.not_even_iff_odd])
  rw [Subsingleton.elim (modTwo q) e.toRingHom]
  exact e.injective

namespace EvenWallForm

variable (F : EvenWallForm q)

private theorem exists_isotropic_class (hr : 0 < F.rank) (ha : F.modTwo.arf = 0) :
    ∃ c, c ≠ 0 ∧ F.modTwo c = 0 := by
  obtain ⟨U, hu, hd⟩ :=
    (QuadraticMap.arf_eq_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq
      F.nondegenerate_polarBilin_modTwo).mp ha
  rw [finrank_zmod_quotSMulTop_two] at hd
  simp only [WallLattice, Module.finrank_pi, Fintype.card_fin] at hd
  have hpos : 0 < Module.finrank (ZMod 2) U :=
    Nat.pos_of_mul_pos_left (hd.symm ▸ hr : 0 < 2 * Module.finrank (ZMod 2) U)
  have : Nontrivial U := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨u, hne⟩ := exists_ne (0 : U)
  exact ⟨u, fun h ↦ hne (Subtype.ext h), hu.apply_eq_zero u.property⟩

private theorem exists_isotropic_lift (hq : Odd q) (hr : 0 < F.rank)
    (ha : F.modTwo.arf = 0) :
    ∃ u : WallLattice F.rank, F.quadratic u = 0 ∧ ∃ i, u i = 1 := by
  obtain ⟨c, hc, h⟩ := F.exists_isotropic_class hr ha
  induction c using Submodule.Quotient.induction_on with
  | _ x =>
    let u : WallLattice F.rank := fun i ↦ x i % 2
    have he : (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) (WallLattice F.rank)) =
        Submodule.Quotient.mk u :=
      QuotSMulTop.mk_eq_iff.mpr ⟨fun i ↦ x i / 2, funext fun i ↦
        (Int.emod_add_mul_ediv (x i) 2).symm⟩
    rw [he, modTwo_mk] at h
    refine ⟨u, WallQuadraticValue.modTwo_injective hq (h.trans (map_zero _).symm), ?_⟩
    by_contra! hn
    have hu : u = 0 := funext fun i ↦
      (Int.emod_two_eq_zero_or_one (x i)).resolve_right (hn i)
    exact hc (by rw [he, hu, Submodule.Quotient.mk_zero])

/-- An Arf-zero surgery form of positive rank in odd middle dimension has an integral
hyperbolic pair on which both refinements vanish. -/
theorem exists_hyperbolicPair_of_arf_eq_zero (hq : Odd q) (hr : 0 < F.rank)
    (ha : F.modTwo.arf = 0) :
    ∃ u v, F.pairing u v = 1 ∧ F.quadratic u = 0 ∧ F.quadratic v = 0 := by
  obtain ⟨v, hv, i, hi⟩ := F.exists_isotropic_lift hq hr ha
  obtain ⟨w, hw⟩ := F.unimodular.2 (LinearMap.proj i)
  have hwv : F.pairing w v = 1 := by rw [hw, LinearMap.proj_apply, hi]
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (F.quadratic w)
  refine ⟨w - a • v, v, ?_, ?_, hv⟩
  · simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hwv,
      (F.isAlt_pairing hq).self_eq_zero, smul_zero, sub_zero]
  · rw [QuadraticMap.apply_sub_smul_of_apply_eq_zero hv, F.polar_eq, hwv]
    simp [zsmul_eq_mul, ha]

/-- An integral hyperbolic pair splits off a hyperbolic plane as a surgery form. -/
theorem exists_sumIsometry_of_hyperbolicPair (hq : Odd q) {u v : WallLattice F.rank}
    (huv : F.pairing u v = 1) (hu : F.quadratic u = 0) (hv : F.quadratic v = 0) :
    ∃ H K : EvenWallForm q, H.IsHyperbolicPlane ∧ Nonempty (H.SumIsometry K F) := by
  have alt := F.isAlt_pairing hq
  have hunit : IsUnit (F.pairing u v) := huv.symm ▸ isUnit_one
  have li := alt.linearIndependent_pair_of_mem_nonZeroDivisors hunit.mem_nonZeroDivisors
  let S := Submodule.span ℤ (Set.range ![u, v])
  have hc : IsCompl S (F.pairing.orthogonal S) := by
    unfold S
    rw [Matrix.range_cons_cons_empty]
    exact alt.isCompl_span_pair_orthogonal_of_isUnit hunit
  obtain ⟨H, K, e, he, he', hsum⟩ := F.exists_sumIsometry_of_isCompl S hc
  let b := (Module.Basis.span li).equivFun.symm
  have hb (x : WallLattice 2) : (b x : WallLattice F.rank) = x 0 • u + x 1 • v := by
    simp [b, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, Module.Basis.span_apply]
  refine ⟨H, K, H.isHyperbolicPlane_iff.mpr ⟨b.trans e.symm, ?_, ?_⟩, hsum⟩
  · intro x y
    have hvu : F.pairing v u = -1 := by rw [← alt.neg_eq, huv]
    simp only [LinearEquiv.trans_apply, he, LinearEquiv.apply_symm_apply, hb, map_add,
      map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, alt.self_eq_zero,
      huv, hvu, hq.neg_one_pow]
    ring
  · intro x
    simp only [LinearEquiv.trans_apply, he', LinearEquiv.apply_symm_apply, hb,
      QuadraticMap.apply_smul_add_smul, hu, hv, F.polar_eq, huv]
    simp [zsmul_eq_mul]

end EvenWallForm

namespace EvenWallGroup

/-- In odd middle dimension a surgery form has trivial class exactly when the
quadratic refinement of its reduction has Arf invariant zero. -/
theorem of_eq_zero_iff_arf_eq_zero (hq : Odd q) (F : EvenWallForm q) :
    of F = 0 ↔ F.modTwo.arf = 0 := by
  constructor
  · intro h
    rw [← arf_of, h, map_zero]
  intro ha
  by_cases hr : F.rank = 0
  · exact F.of_eq_zero_of_rank_eq_zero hr
  obtain ⟨u, v, huv, hu, hv⟩ := F.exists_hyperbolicPair_of_arf_eq_zero hq
    (Nat.pos_of_ne_zero hr) ha
  obtain ⟨H, K, hH, ⟨e⟩⟩ := F.exists_sumIsometry_of_hyperbolicPair hq huv hu hv
  have := e.rank_eq
  have he : of F = of K := by
    rw [of_eq_add_of_sumIsometry e, of_eq_zero_of_isHyperbolicPlane hH, zero_add]
  rw [he]
  apply (of_eq_zero_iff_arf_eq_zero hq K).mpr
  rw [← arf_of, ← he, arf_of, ha]
termination_by F.rank
decreasing_by
  obtain ⟨d, -⟩ := H.isHyperbolicPlane_iff.mp hH
  have h : 2 = H.rank := by simpa [WallLattice] using d.finrank_eq
  omega

private theorem of_add_of_eq_zero (hq : Odd q) {F G : EvenWallForm q}
    (h : F.modTwo.arf = G.modTwo.arf) : of F + of G = 0 := by
  obtain ⟨K, ⟨e⟩⟩ := F.exists_sumIsometry G
  rw [← of_eq_add_of_sumIsometry e, of_eq_zero_iff_arf_eq_zero hq, ← arf_of,
    of_eq_add_of_sumIsometry e, map_add, arf_of, arf_of, h, CharTwo.add_self_eq_zero]

/-- In odd middle dimension the Arf invariant distinguishes all classes, including
formal differences of generators. -/
theorem arf_injective (hq : Odd q) : Function.Injective (arf q) := by
  let A := EvenWallForm.binary hq 1 1
  have hA : A.modTwo.arf = 1 := by rw [EvenWallForm.arf_modTwo_binary]; simp
  have htwo : 2 • of A = 0 := by rw [two_nsmul]; exact of_add_of_eq_zero hq rfl
  let g := ZMod.liftOfNsmulEqZero (of A) htwo
  have hg : g.comp (arf q) = AddMonoidHom.id _ := by
    apply hom_ext
    intro F
    rw [AddMonoidHom.comp_apply, arf_of, AddMonoidHom.id_apply]
    rcases ZMod.eq_zero_or_eq_one F.modTwo.arf with h | h
    · rw [h, map_zero, (of_eq_zero_iff_arf_eq_zero hq F).mpr h]
    · rw [h, ZMod.liftOfNsmulEqZero_one]
      exact add_right_cancel ((of_add_of_eq_zero hq (F := A) (G := A) rfl).trans
        (of_add_of_eq_zero hq (h.trans hA.symm)).symm)
  exact Function.LeftInverse.injective (g := g) fun x ↦ DFunLike.congr_fun hg x

/-- Arf classification of the simply connected Wall group in odd middle dimension. -/
noncomputable def arfEquiv (hq : Odd q) : EvenWallGroup q ≃+ ZMod 2 :=
  AddEquiv.ofBijective (arf q) ⟨arf_injective hq, arf_surjective hq⟩

@[simp]
theorem arfEquiv_apply (hq : Odd q) (x : EvenWallGroup q) :
    arfEquiv hq x = arf q x := (rfl)

/-- The nonzero class corresponds to the plane with both coordinate refinements one. -/
@[simp]
theorem arfEquiv_symm_one (hq : Odd q) :
    (arfEquiv hq).symm 1 = of (EvenWallForm.binary hq 1 1) := by
  apply (arfEquiv hq).injective
  rw [AddEquiv.apply_symm_apply, arfEquiv_apply, arf_of, EvenWallForm.arf_modTwo_binary]
  simp

end EvenWallGroup

/-- The simply connected Wall group in dimension `4 * k + 2` is cyclic of order two. -/
theorem nonempty_evenWallGroup_two_mul_add_one_addEquiv_zmod_two (k : ℕ) :
    Nonempty (EvenWallGroup (2 * k + 1) ≃+ ZMod 2) :=
  ⟨EvenWallGroup.arfEquiv ⟨k, rfl⟩⟩

end TauCeti
