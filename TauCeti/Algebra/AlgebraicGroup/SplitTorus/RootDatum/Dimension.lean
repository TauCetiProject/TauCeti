/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.HasRootDatum
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.RelativeDimension
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative

/-!
# The dimension of a group with a root datum

Let `T` be a split maximal torus of rank `r` in an affine group `G` of finite type over a
commutative ring `R`, such that the cotangent space of `G` at the identity is projective, and
suppose that `T` has the root datum `P`. Then `Lie G` is the direct sum of `Lie T` and the root
spaces, which are free of rank one. So `Lie G` and the cotangent space at the identity are free. If
`R` is nontrivial, then their rank is `r` plus the number of roots. If `G` is smooth, then this
number is its relative dimension. In particular, all fibres of a smooth `G` have the same dimension,
in every characteristic.

## Main definitions

* `TauCeti.SplitMaximalTorus.HasRootDatum.lieLinearEquiv`: the decomposition of `Lie G` into
  `Lie T` and the root spaces, as a linear equivalence that depends on a trivialization of every
  root space.

## Main results

* `TauCeti.SplitMaximalTorus.HasRootDatum.free_cotangentSpace` and
  `TauCeti.SplitMaximalTorus.HasRootDatum.finrank_cotangentSpace`: the cotangent space at the
  identity is free, and over a nontrivial ring its rank is the rank of `T` plus the number of roots.
* `TauCeti.SplitMaximalTorus.HasRootDatum.smoothOfRelativeDimension`: a smooth group whose split
  maximal torus has a root datum has the rank of the torus plus the number of roots as relative
  dimension.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Définition 1.13 (the
  decomposition of the Lie algebra of a split reductive group).
* B. Conrad, *Reductive group schemes*, Definition 5.1.1.
-/

public section

open CategoryTheory AlgebraicGeometry Module Opposite

universe u v w

namespace TauCeti.SplitMaximalTorus.HasRootDatum

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

section Projective

variable [Module.Projective R (Bialgebra.CotangentSpace R H)] (h : T.HasRootDatum P)
  (e : ∀ i, R ≃ₗ[R] Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i)))

/-- The sum of a tangent vector of `T` and a linear combination of generators of the root spaces. -/
private noncomputable def lieMap : (((ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] R) × (ι →₀ R)) →ₗ[R]
    Dual R (Bialgebra.CotangentSpace R H) :=
  (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom).coprod
    (Finsupp.lsum R fun i ↦ Submodule.subtype _ ∘ₗ (e i).toLinearMap)

private theorem lieMap_injective : Function.Injective (lieMap e) := by
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    ((Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSupIndep.comp
      P.option_elim_ofAdd_root_injective)
  rw [injective_iff_map_eq_zero]
  rintro ⟨c, a⟩ h
  rw [lieMap, LinearMap.coprod_apply, Finsupp.lsum_apply, Finsupp.sum] at h
  -- The summands lie in the weight spaces of `1` and of the roots, so each of them vanishes.
  have key := hind (Finset.insertNone a.support)
    (fun o ↦ o.elim (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom c)
      fun i ↦ (e i (a i) : Dual R (Bialgebra.CotangentSpace R H)))
    (fun o _ ↦ ?_) ((Finset.sum_insertNone _ _).trans h)
  · refine Prod.ext (BialgHom.tangentVector_injective (X := ULift.{u} (Fin r) →₀ ℤ) _ T.surjective
      ((key none (by simp)).trans (map_zero _).symm)) (Finsupp.ext fun i ↦ ?_)
    by_contra hi
    exact hi ((e i).map_eq_zero_iff.mp (Subtype.ext (key (some i) (by simpa using hi))))
  · rcases o with _ | i
    · exact BialgHom.range_dualCotangentMap_self_le_adjointWeightSpace_one _
        ((BialgHom.range_tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) _).le ⟨c, rfl⟩)
    · exact (e i (a i)).property

include h in
private theorem lieMap_surjective : Function.Surjective (lieMap e) := by
  -- As in `lieMap_injective`.
  let := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  have hsup := Derivation.iSup_adjointWeightSpace_eq_sup_iSup T.coordinateMap.hom
    h.nontrivialAdjointWeights_subset_range_root fun _ ↦ True
  simp only [iSup_true] at hsup
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← (Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSup_eq_top, hsup,
    h.adjointWeightSpace_one, ← BialgHom.range_tangentVector (X := ULift.{u} (Fin r) →₀ ℤ)]
  refine sup_le ?_ (iSup_le fun i x hx ↦ ?_)
  · rintro _ ⟨c, rfl⟩
    exact ⟨(c, 0), by simp [lieMap]⟩
  · exact ⟨(0, Finsupp.single i ((e i).symm ⟨x, hx⟩)), by simp [lieMap]⟩

/-- **The decomposition of `Lie G`** for a split maximal torus `T` with a root datum: `Lie G` is the
direct sum of `Lie T` and the root spaces. Let `e i` be a trivialization of the root space of `α_i`
for every `i`. A pair `(c, a)` of an additive map `c` on the characters of `T` and a finitely
supported family `a` of scalars is sent to the sum of the tangent vector of `T` that differentiates
each character `x` to `c x` and of the vectors `e i (a i)`. -/
noncomputable def lieLinearEquiv : (((ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] R) × (ι →₀ R)) ≃ₗ[R]
    Dual R (Bialgebra.CotangentSpace R H) :=
  .ofBijective (lieMap e) ⟨lieMap_injective e, h.lieMap_surjective e⟩

theorem lieLinearEquiv_apply (x : ((ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] R) × (ι →₀ R)) :
    h.lieLinearEquiv e x =
      BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom x.1 +
        x.2.sum fun i a ↦ (e i a : Dual R (Bialgebra.CotangentSpace R H)) :=
  (rfl)

/-- On the first factor, the decomposition is the inclusion of `Lie T`. -/
@[simp]
theorem lieLinearEquiv_apply_mk_zero (c : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] R) :
    h.lieLinearEquiv e (c, 0) =
      BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom c := by
  simp [lieLinearEquiv_apply]

/-- On the coordinate of index `i`, the decomposition is the trivialization of the root space of
`α_i`. -/
@[simp]
theorem lieLinearEquiv_apply_zero_single (i : ι) (a : R) :
    h.lieLinearEquiv e (0, Finsupp.single i a) = e i a := by
  simp [lieLinearEquiv_apply]

/-- The tangent vectors of `T` have no component in the root spaces. -/
@[simp]
theorem lieLinearEquiv_symm_tangentVector (c : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] R) :
    (h.lieLinearEquiv e).symm
      (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom c) = (c, 0) := by
  simp [LinearEquiv.symm_apply_eq]

/-- A vector of the root space of `α_i` has its coordinate under `e i` at `i`, and zero
elsewhere. -/
@[simp]
theorem lieLinearEquiv_symm_coe (i : ι)
    (x : Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) :
    (h.lieLinearEquiv e).symm (x : Dual R (Bialgebra.CotangentSpace R H)) =
      (0, Finsupp.single i ((e i).symm x)) := by
  simp [LinearEquiv.symm_apply_eq]

include h

/-- **The cotangent space at the identity is free** for a group whose split maximal torus has a root
datum, if it is projective. -/
theorem free_cotangentSpace : Module.Free R (Bialgebra.CotangentSpace R H) := by
  cases subsingleton_or_nontrivial R
  · exact .of_subsingleton' ..
  have := h.finite_index
  have : Module.Free R (Dual R (Bialgebra.CotangentSpace R H)) :=
    .of_equiv (h.lieLinearEquiv fun i ↦ (h.nonempty_linearEquiv_adjointWeightSpace_root i).some)
  exact .of_equiv (evalEquiv R (Bialgebra.CotangentSpace R H)).symm

/-- **The rank of the cotangent space at the identity**, and so of `Lie G`, is the rank of the torus
plus the number of roots. -/
theorem finrank_cotangentSpace [Nontrivial R] :
    finrank R (Bialgebra.CotangentSpace R H) = r + Nat.card ι := by
  have := h.finite_index
  have := Fintype.ofFinite ι
  have := h.free_cotangentSpace
  rw [← Module.finrank_linearMap_self R R (Bialgebra.CotangentSpace R H),
    ← (h.lieLinearEquiv fun i ↦ (h.nonempty_linearEquiv_adjointWeightSpace_root i).some).finrank_eq,
    finrank_prod, ← (Finsupp.llift R ℤ R (ULift.{u} (Fin r))).finrank_eq]
  simp

end Projective

/-- **The relative dimension of a smooth group with a root datum** is the rank of its split maximal
torus plus the number of roots. -/
theorem smoothOfRelativeDimension [Algebra.Smooth R H] (h : T.HasRootDatum P) :
    SmoothOfRelativeDimension (r + Nat.card ι)
      ((hopfSpec (CommRingCat.of R)).obj (op H)).X.hom := by
  refine smoothOfRelativeDimension_hopfSpec_iff.mpr ⟨inferInstance, fun p ↦ ?_⟩
  have := p.nontrivial
  have := h.free_cotangentSpace
  rw [rankAtStalk_eq_finrank_of_free, h.finrank_cotangentSpace, Pi.natCast_apply, Nat.cast_id]

end TauCeti.SplitMaximalTorus.HasRootDatum
