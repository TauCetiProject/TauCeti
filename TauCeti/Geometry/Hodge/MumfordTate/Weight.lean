/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent.Roots
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Kernel
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ScalarTorus
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
public import TauCeti.Geometry.Hodge.MumfordTate.Basic

/-!
# The weight cocharacter in the Mumford–Tate group

For a rational pure Hodge structure of weight `n`, the inverse diagonal of the Deligne torus
acts by `t ^ n`. This file proves that the rational cocharacter with this scalar action factors
through the Mumford–Tate group. When `n ≠ 0`, its scheme-theoretic image is the full scalar
subgroup, so the Mumford–Tate group contains the scalars. No polarization is required.

In particular this applies to weight-two Hodge structures, such as the second cohomology of a
complex K3 surface. The weight-zero case is retained in the factorization theorem: its weight
cocharacter is trivial, so it supplies no scalar subgroup.

The comparison identifies the coordinate homomorphism of the Hodge structure with the scalar
weight action. Evaluation at complex units detects rational Laurent polynomials and promotes
the weight action to a statement on coordinate rings.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, pp. 26–27 and the aside after
  Definition 2.16, p. 31.
-/

public section

open CategoryTheory WithConv
open TauCeti.DeligneTorus TauCeti.GeneralLinear
open scoped TensorProduct LaurentPolynomial

namespace TauCeti.Hodge.HodgeStructureOn

variable {Vℤ Vℚ Vℂ : Type*} [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
  [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
  (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {d : ℕ}
  (b : Module.Basis (Fin d) ℚ Vℚ) (hs : HodgeStructureOn Vℂ (latticeConjugation hℂ) n)

/-- On every rational coordinate function, evaluating the constant-weight cocharacter at a
complex unit agrees with evaluating the Hodge homomorphism on the inverse diagonal. -/
theorem laurentEval_weightCocharacter (r : ℂˣ) (x : coordinateHopfAlgebra ℚ d) :
    laurentEval r (weightCocharacter (R := ℚ) (fun _ : Fin d ↦ n) x) =
      (weight ℂ r).ofConv ((hs.deligneHom hℚ b).hom (1 ⊗ₜ x)) := by
  let f : coordinateHopfAlgebra ℚ d →ₐ[ℚ] ℂ :=
    (AlgHom.liftEquiv ℚ ℝ _ ℂ).symm
      ((weight ℂ r).ofConv.comp (hs.deligneHom hℚ b).hom.toAlgHom)
  have hf : (laurentEval r).comp (weightCocharacter (R := ℚ) (fun _ : Fin d ↦ n)).toAlgHom =
      f := by
    apply coordinateHopfAlgebra_algHom_ext ℚ d
    intro i j
    dsimp only [f]
    simp only [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom]
    rw [hs.deligneHom_one_tmul_X]
    rw [← genericMatrix_apply ℝ d i j, hs.realCoordinateBialgHom_genericMatrix,
      LinearMap.toMatrix_apply, hs.complexDeligneAction_weight]
    simp only [weightCocharacter_apply_X, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val]
    split_ifs <;> simp_all
  exact AlgHom.congr_fun hf x

/-- The rational weight cocharacter kills the Mumford–Tate ideal. Thus its image lies in the
Mumford–Tate group, including in weight zero, when the cocharacter is trivial. -/
theorem mumfordTateHopfIdeal_le_ker_weightCocharacter :
    hs.mumfordTateHopfIdeal hℚ b ≤
      HopfIdeal.ker (weightCocharacter (R := ℚ) (fun _ : Fin d ↦ n)) := by
  intro x hx
  rw [HopfIdeal.mem_ker]
  rw [hs.mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom hℚ b] at hx
  have hx0 := DeligneTorus.mumfordTateHopfIdeal_toIdeal_le_rationalCoordinateKernel
    (hs.deligneHom hℚ b) (HopfIdeal.mem_toIdeal.mpr hx)
  rw [mem_rationalCoordinateKernel] at hx0
  apply LaurentPolynomial.eq_zero_of_infinite_smeval_eq_zero (S := ℂ)
  have heval (r : ℂˣ) :
      (weightCocharacter (R := ℚ) (fun _ : Fin d ↦ n) x).smeval r = 0 := by
    rw [← LaurentPolynomial.eval₂_eq_smeval, ← laurentEval_eq_eval₂,
      hs.laurentEval_weightCocharacter hℚ b, hx0, map_zero]
  refine Set.Infinite.of_image Units.val
    (((Set.infinite_univ : (Set.univ : Set ℂ).Infinite).sdiff (Set.finite_singleton 0)).mono ?_)
  rintro z ⟨_, hz⟩
  exact ⟨Units.mk0 z hz, heval _, rfl⟩

/-- The rational weight cocharacter `t ↦ t ^ n` with target the Mumford–Tate group.
Its composite with the inclusion into `GL(V)` is the constant-weight cocharacter. -/
noncomputable def mumfordTateWeight :
    _root_.CommHopfAlgCat.quotient (coordinateHopfAlgebra ℚ d)
        (hs.mumfordTateHopfIdeal hℚ b) ⟶
      _root_.CommHopfAlgCat.of ℚ ℚ[T;T⁻¹] :=
  CommHopfAlgCat.liftQuotient _ (_root_.CommHopfAlgCat.ofHom
    (weightCocharacter (R := ℚ) (fun _ : Fin d ↦ n)))
      (by
        intro x hx
        rw [_root_.CommHopfAlgCat.hom_ofHom, BialgHom.mem_ker_toAlgHom_toRingHom]
        exact (HopfIdeal.mem_ker _).mp
          (hs.mumfordTateHopfIdeal_le_ker_weightCocharacter hℚ b (HopfIdeal.mem_toIdeal.mp hx)))

/-- The weight cocharacter in the Mumford–Tate group recovers the scalar action `t ↦ t ^ n`
after inclusion into `GL(V)`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_mumfordTateWeight :
    _root_.CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra ℚ d)
        (hs.mumfordTateHopfIdeal hℚ b) ≫ hs.mumfordTateWeight hℚ b =
      _root_.CommHopfAlgCat.ofHom (weightCocharacter (R := ℚ) (fun _ : Fin d ↦ n)) :=
  _root_.CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- The Mumford–Tate group of a rational pure Hodge structure of nonzero weight contains the
full scalar subgroup of `GL(V)`. -/
theorem mumfordTateHopfIdeal_le_centerDefiningIdeal (hn : n ≠ 0) :
    hs.mumfordTateHopfIdeal hℚ b ≤
      CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra ℚ d) := by
  rw [← ker_weightCocharacter_const d ℚ hn]
  exact hs.mumfordTateHopfIdeal_le_ker_weightCocharacter hℚ b

end TauCeti.Hodge.HodgeStructureOn
