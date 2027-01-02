/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
public import TauCeti.Algebra.AlgebraicGroup.Torus.StronglyRegular
public import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.LinearAlgebra.Charpoly.FixedSubmodule
import TauCeti.LinearAlgebra.Charpoly.Semiconj
import TauCeti.LinearAlgebra.FixedSubmodule.BaseChange

/-!
# The Weyl discriminant of a group element

The Weyl discriminant of a point of an affine group is the determinant of `1 - Ad(g)`
on the Lie algebra modulo its fixed subspace. At a rational point the fixed subspace is
the Lie algebra of the scheme-theoretic centralizer. In particular, at a strongly regular
semisimple element this is the quotient by the Lie algebra of its centralizer torus.

The discriminant commutes with field extension. It is invariant under conjugation, hence
also under stable conjugation. This lets the same discriminant weight be used at every
rational class in a strongly regular stable class.

See R. E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*, §7,
and D. Hansen, *Excursion operators and the stable Bernstein center*, Lemma 2.6.
-/

public section

open Module Polynomial TensorProduct
open TauCeti

universe u

namespace WithConv

variable {k H K : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  [Module.Finite k (TauCeti.Bialgebra.CotangentSpace k H)]

omit [Module.Finite k (TauCeti.Bialgebra.CotangentSpace k H)] in
/-- The Weyl discriminant is the determinant of `1 - Ad(g)` on the quotient by the Lie algebra
of the centralizer of `g`, equivalently the fixed subspace of `Ad(g)`. The definition uses
Mathlib's total determinant. -/
noncomputable def weylDiscriminant (g : WithConv (H →ₐ[k] K)) : K :=
  let f := Derivation.adjointRepresentation k H K g
  (1 - f.fixedSubmodule.mapQ f.fixedSubmodule f f.fixedSubmodule_le_comap_fixedSubmodule).det

omit [Module.Finite k (TauCeti.Bialgebra.CotangentSpace k H)] in
/-- The determinant formula on the quotient by the fixed subspace of the adjoint action. -/
theorem weylDiscriminant_def (g : WithConv (H →ₐ[k] K)) :
    g.weylDiscriminant =
      let f := Derivation.adjointRepresentation k H K g
      (1 - f.fixedSubmodule.mapQ f.fixedSubmodule f f.fixedSubmodule_le_comap_fixedSubmodule).det :=
  (rfl)

/-- The discriminant is the value at one of the adjoint characteristic polynomial with
the factor from the fixed subspace removed. -/
theorem weylDiscriminant_eq_eval_charpoly (g : WithConv (H →ₐ[k] K)) :
    g.weylDiscriminant =
      let f := Derivation.adjointRepresentation k H K g
      (f.charpoly /ₘ (X - 1) ^ finrank K f.fixedSubmodule).eval 1 := by
  simp only [weylDiscriminant_def, ← LinearMap.charpoly_mapQ_fixedSubmodule,
    LinearMap.eval_charpoly, map_one]

omit [Module.Finite k (TauCeti.Bialgebra.CotangentSpace k H)] in
/-- At a rational point the fixed subspace in the discriminant formula is the Lie algebra of its
scheme-theoretic centralizer. -/
theorem adjointRepresentation_fixedSubmodule_eq_lieSubalgebra (g : WithConv (H →ₐ[k] k)) :
    (Derivation.adjointRepresentation k H k g).fixedSubmodule =
      (HopfIdeal.pointCentralizer {g}).lieSubalgebra.toSubmodule := by
  ext x
  rw [LinearMap.mem_fixedSubmodule_iff, LieSubalgebra.mem_toSubmodule,
    HopfIdeal.mem_lieSubalgebra_pointCentralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]

/-- The discriminant is a conjugacy invariant on points over any field. -/
theorem _root_.IsConj.weylDiscriminant_eq {g h : WithConv (H →ₐ[k] K)} (hgh : IsConj g h) :
    g.weylDiscriminant = h.weylDiscriminant := by
  let ρ := Derivation.adjointRepresentation k H K
  obtain ⟨y, hy⟩ := isConj_iff.mp hgh
  let e := LinearEquiv.ofBijective (ρ y) (ρ.apply_bijective y)
  have he : e.toLinearMap ∘ₗ ρ g = ρ h ∘ₗ e.toLinearMap := by
    have hm : ρ y * ρ g = ρ h * ρ y := by
      rw [← map_mul, ← map_mul, ← hy, inv_mul_cancel_right]
    refine LinearMap.ext fun x ↦ ?_
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e,
      LinearEquiv.ofBijective_apply, mul_apply_eq_comp] using LinearMap.congr_fun hm x
  have hchar := e.charpoly_eq_of_semiconj (LinearMap.congr_fun he)
  rw [weylDiscriminant_eq_eval_charpoly, weylDiscriminant_eq_eval_charpoly]
  dsimp only
  -- Name the two adjoint operators by the local representation.
  change ((ρ g).charpoly /ₘ _).eval 1 = ((ρ h).charpoly /ₘ _).eval 1
  rw [hchar, (e.fixedSubmoduleCongr he).finrank_eq]

/-- Extending a rational point and its Lie algebra to a larger field extends the discriminant
by the same field map. -/
@[simp]
theorem weylDiscriminant_toConv_comp (g : WithConv (H →ₐ[k] k)) :
    (WithConv.toConv ((Algebra.ofId k K).comp g.ofConv)).weylDiscriminant =
      algebraMap k K g.weylDiscriminant := by
  rw [← AlgHom.mapValue_apply]
  let f := Derivation.adjointRepresentation k H k g
  let fK := Derivation.adjointRepresentation k H K (AlgHom.mapValue (Algebra.ofId k K) g)
  let d := Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)
  let e := (d.symm.baseChange k K _ _).trans
    (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := K))
  have he : e.toLinearMap ∘ₗ f.baseChange K = fK ∘ₗ e.toLinearMap := by
    refine LinearMap.restrictScalars_injective k (TensorProduct.ext' fun a x ↦ ?_)
    simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.baseChange_tmul, e, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      Derivation.tangentScalarExtensionEquiv_tmul, d, LinearEquiv.apply_symm_apply, map_smul, f, fK]
    rw [Derivation.mapValue_adjointRepresentation]
  have hchar : (f.charpoly.map (algebraMap k K)) = fK.charpoly :=
    (LinearMap.charpoly_baseChange f K).symm.trans
      (e.charpoly_eq_of_semiconj (LinearMap.congr_fun he))
  have hdim : finrank K fK.fixedSubmodule = finrank k f.fixedSubmodule := by
    rw [← (e.fixedSubmoduleCongr he).finrank_eq, LinearMap.fixedSubmodule_baseChange_eq_ker,
      LinearMap.finrank_ker_baseChange, LinearMap.fixedSubmodule_eq_ker, Module.End.one_eq_id]
  rw [weylDiscriminant_eq_eval_charpoly, weylDiscriminant_eq_eval_charpoly]
  dsimp only
  -- Name the operators by the local abbreviations before applying the comparison.
  change (fK.charpoly /ₘ (X - 1) ^ finrank K fK.fixedSubmodule).eval 1 =
    algebraMap k K ((f.charpoly /ₘ (X - 1) ^ finrank k f.fixedSubmodule).eval 1)
  rw [← Polynomial.eval₂_at_one, Polynomial.eval₂_eq_eval_map, Polynomial.map_divByMonic _
    (by simpa using (monic_X_sub_C (1 : k)).pow (finrank k f.fixedSubmodule))]
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    hchar, hdim]

/-- Rational points with conjugate images in a field extension have the same discriminant.
In particular this applies to stable conjugacy of strongly regular semisimple elements. -/
theorem _root_.IsConj.weylDiscriminant_eq_of_mapValue {g h : WithConv (H →ₐ[k] k)}
    (hgh : IsConj (AlgHom.mapValue (Algebra.ofId k K) g)
      (AlgHom.mapValue (Algebra.ofId k K) h)) :
    g.weylDiscriminant = h.weylDiscriminant :=
  (algebraMap k K).injective
    (by simpa only [AlgHom.mapValue_apply, weylDiscriminant_toConv_comp]
      using hgh.weylDiscriminant_eq)

/-- A point of a commutative group has discriminant one, the determinant on the zero quotient. -/
@[simp]
theorem weylDiscriminant_eq_one_of_isCocomm [Coalgebra.IsCocomm k H]
    (g : WithConv (H →ₐ[k] K)) : g.weylDiscriminant = 1 := by
  have h : Derivation.adjointRepresentation k H K g = 1 := by
    refine LinearMap.ext fun x ↦ ?_
    rw [Derivation.adjointRepresentation_eq_trivial_of_isCocomm, Representation.trivial_apply,
      one_apply_eq_self]
  have htop : (Derivation.adjointRepresentation k H K g).fixedSubmodule = ⊤ :=
    LinearMap.fixedSubmodule_eq_top_iff.mpr h
  rw [weylDiscriminant_eq_eval_charpoly]
  dsimp only
  rw [htop, h, LinearMap.charpoly_one, finrank_top]
  simpa using congrArg (Polynomial.eval (1 : K))
    (mul_divByMonic_cancel_left 1 (q := (X - 1) ^ finrank K
      (Derivation k H (TauCeti.Bialgebra.CounitAlgebra k H K)))
      (by simpa using (monic_X_sub_C (1 : K)).pow _))

attribute [local instance] Derivation.adjointComodule

/-- A semisimple point has nonzero discriminant because the multiplicity of the eigenvalue one
is exactly the dimension removed from the adjoint representation. -/
theorem _root_.TauCeti.HopfAlgebra.IsSemisimplePoint.weylDiscriminant_ne_zero
    {g : WithConv (H →ₐ[k] K)} (hg : HopfAlgebra.IsSemisimplePoint g) :
    g.weylDiscriminant ≠ 0 := by
  let V := Module.Dual k (TauCeti.Bialgebra.CotangentSpace k H)
  let e := Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := K)
  let f := Derivation.adjointRepresentation k H K g
  let F := Comodule.endOfPoint V g.ofConv
  have he : e.toLinearMap ∘ₗ F = f ∘ₗ e.toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, f, F, e,
      Derivation.adjointRepresentation_apply] using
      Derivation.tangentScalarExtensionEquiv_adjointComodule_endOfPoint (CommAlgCat.of k K) g x
  have hs := hg.isSemisimple_endOfPoint_of_finite V
  rw [weylDiscriminant_eq_eval_charpoly]
  dsimp only
  -- Name the adjoint operator by the local abbreviation to apply the comparison.
  change (f.charpoly /ₘ (X - 1) ^ finrank K f.fixedSubmodule).eval 1 ≠ 0
  rw [← e.charpoly_eq_of_semiconj (LinearMap.congr_fun he),
    ← (e.fixedSubmoduleCongr he).finrank_eq,
    ← hs.isFinitelySemisimple.rootMultiplicity_one_charpoly]
  simpa only [map_one] using eval_divByMonic_pow_rootMultiplicity_ne_zero 1 F.charpoly_monic.ne_zero

/-- Strongly regular rational points have nonzero Weyl discriminant. -/
theorem IsStronglyRegular.weylDiscriminant_ne_zero {k H : Type u}
    [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    {g : WithConv (H →ₐ[k] k)} (hg : g.IsStronglyRegular) : g.weylDiscriminant ≠ 0 := by
  intro h
  exact hg.isSemisimplePoint_mapValue.weylDiscriminant_ne_zero
    (by rw [AlgHom.mapValue_apply, weylDiscriminant_toConv_comp, h, map_zero])

end WithConv
