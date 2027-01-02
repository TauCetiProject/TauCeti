/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.RelativeDimension
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.HasRootDatum
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative
import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.LinearAlgebra.RootSystem.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The dimension of a group with root groups

Let `T` be a split maximal torus of rank `r` in an affine group `G` of finite type over a
commutative ring `R`, with a system of root groups for a root datum `P`, and suppose that the
cotangent space of `G` at the identity is projective. Then `Lie G` is the direct sum of `Lie T` and
the lines spanned by the root vectors `X_i`. So `Lie G` and the cotangent space at the identity are
free, of rank `r` plus the number of roots, and if `G` is smooth, then this number is its relative
dimension. In particular, all fibres of a smooth `G` have the same dimension, in every
characteristic.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.lieEquiv`: the decomposition `Lie G = Lie T ⊕ ⨁ i, R X_i`,
  as a linear equivalence that gives the coordinates of a vector of `Lie G`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.free_cotangentSpace` and
  `TauCeti.SplitMaximalTorus.RootGroups.finrank_cotangentSpace`: the cotangent space at the identity
  is free, and its rank is the rank of `T` plus the number of roots.
* `TauCeti.SplitMaximalTorus.RootGroups.smoothOfRelativeDimension`: a smooth group with root groups
  has the rank of `T` plus the number of roots as relative dimension.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Définition 1.13 (the
  decomposition of the Lie algebra of a split reductive group).
* B. Conrad, *Reductive group schemes*, Definition 5.1.1.
-/

public section

open CategoryTheory AlgebraicGeometry Module Opposite

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)

/-- The sum of a tangent vector of `T` and a linear combination of the root vectors. -/
private noncomputable def lieMap : (((ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] R) × (ι →₀ R)) →ₗ[R]
    Dual R (Bialgebra.CotangentSpace R H) :=
  (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom).coprod
    (Finsupp.linearCombination R fun i ↦ Derivation.cotangentLinearEquiv.symm (D.rootVector i))

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

private theorem lieMap_injective : Function.Injective D.lieMap := by
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    ((Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSupIndep.comp
      P.option_elim_ofAdd_root_injective)
  rw [injective_iff_map_eq_zero]
  rintro ⟨c, a⟩ h
  rw [lieMap, LinearMap.coprod_apply, Finsupp.linearCombination_apply, Finsupp.sum] at h
  -- The summands lie in the weight spaces of `1` and of the roots, so each of them vanishes.
  have key := hind (Finset.insertNone a.support)
    (fun o ↦ o.elim (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom c)
      fun i ↦ a i • Derivation.cotangentLinearEquiv.symm (D.rootVector i))
    (fun o _ ↦ ?_) ((Finset.sum_insertNone _ _).trans h)
  · refine Prod.ext (BialgHom.tangentVector_injective (X := ULift.{u} (Fin r) →₀ ℤ) _ T.surjective
      ((key none (by simp)).trans (map_zero _).symm)) (Finsupp.ext fun i ↦ ?_)
    by_contra hi
    have h0 : D.rootSpaceEquiv i (a i) = 0 := Subtype.ext <|
      (D.coe_rootSpaceEquiv_apply i _).trans (key (some i) (by simpa using hi))
    exact hi ((D.rootSpaceEquiv i).map_eq_zero_iff.mp h0)
  · rcases o with _ | i
    · exact BialgHom.range_dualCotangentMap_self_le_adjointWeightSpace_one _
        ((BialgHom.range_tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) _).le ⟨c, rfl⟩)
    · exact Submodule.smul_mem _ _ (D.cotangentLinearEquiv_symm_rootVector_mem i)

private theorem lieMap_surjective : Function.Surjective D.lieMap := by
  rw [← LinearMap.range_eq_top, lieMap, LinearMap.range_coprod, Finsupp.range_linearCombination,
    eq_top_iff, ← D.range_sup_iSup_range_eq_top]
  refine sup_le_sup (BialgHom.range_tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) _).ge
    (iSup_le fun i ↦ ?_)
  rw [← D.adjointWeightSpace_root, D.adjointWeightSpace_root_eq_span, coe_rootSpaceEquiv_apply,
    one_smul]
  exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)

/-- **The decomposition of `Lie G`** for a split maximal torus `T` with root groups:
`Lie G = Lie T ⊕ ⨁ i, R X_i`. A pair `(c, a)` of an additive map `c` on the characters of `T` and
a finitely supported family `a` of scalars is sent to the sum of the tangent vector of `T` that
differentiates each character `x` to `c x` and of the multiples `a i • X_i` of the root vectors. -/
noncomputable def lieEquiv : (((ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] R) × (ι →₀ R)) ≃ₗ[R]
    Dual R (Bialgebra.CotangentSpace R H) :=
  .ofBijective D.lieMap ⟨D.lieMap_injective, D.lieMap_surjective⟩

theorem lieEquiv_apply (x : ((ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] R) × (ι →₀ R)) :
    D.lieEquiv x =
      BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom x.1 +
        Finsupp.linearCombination R
          (fun i ↦ Derivation.cotangentLinearEquiv.symm (D.rootVector i)) x.2 :=
  (rfl)

/-- The tangent vectors of `T` have no component along the root vectors. -/
@[simp]
theorem lieEquiv_symm_tangentVector (c : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] R) :
    D.lieEquiv.symm
      (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom c) = (c, 0) := by
  simp [LinearEquiv.symm_apply_eq, lieEquiv_apply]

/-- The only nonzero coordinate of the root vector `X_i` is the one of index `i`. -/
@[simp]
theorem lieEquiv_symm_rootVector (i : ι) :
    D.lieEquiv.symm (Derivation.cotangentLinearEquiv.symm (D.rootVector i)) =
      (0, Finsupp.single i 1) := by
  simp [LinearEquiv.symm_apply_eq, lieEquiv_apply]

include D

/-- **The cotangent space at the identity is free** for a group with root groups, if it is
projective. -/
theorem free_cotangentSpace : Module.Free R (Bialgebra.CotangentSpace R H) := by
  cases subsingleton_or_nontrivial R
  · exact .of_subsingleton' ..
  have := D.hasRootDatum.finite_index
  have : Module.Free R (Dual R (Bialgebra.CotangentSpace R H)) := .of_equiv D.lieEquiv
  exact .of_equiv (evalEquiv R (Bialgebra.CotangentSpace R H)).symm

/-- **The rank of the cotangent space at the identity**, and so of `Lie G`, is the rank of the torus
plus the number of roots. -/
theorem finrank_cotangentSpace [Nontrivial R] :
    finrank R (Bialgebra.CotangentSpace R H) = r + Nat.card ι := by
  have := D.hasRootDatum.finite_index
  have := Fintype.ofFinite ι
  have := D.free_cotangentSpace
  rw [← Module.finrank_linearMap_self R R (Bialgebra.CotangentSpace R H),
    ← D.lieEquiv.finrank_eq, finrank_prod,
    ← (Finsupp.llift R ℤ R (ULift.{u} (Fin r))).finrank_eq]
  simp

omit [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- **The relative dimension of a smooth group with root groups** is the rank of its split maximal
torus plus the number of roots. -/
theorem smoothOfRelativeDimension [Algebra.Smooth R H] :
    SmoothOfRelativeDimension (r + Nat.card ι)
      ((hopfSpec (CommRingCat.of R)).obj (op H)).X.hom := by
  refine smoothOfRelativeDimension_hopfSpec_iff.mpr ⟨inferInstance, fun p ↦ ?_⟩
  have := p.nontrivial
  have := D.free_cotangentSpace
  rw [rankAtStalk_eq_finrank_of_free, D.finrank_cotangentSpace, Pi.natCast_apply, Nat.cast_id]

end TauCeti.SplitMaximalTorus.RootGroups
