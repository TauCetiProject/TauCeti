/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scale
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.RootDatum
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.RootGroups.OppositeMatrix
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.RootGroups.Tangent
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DualNumber

/-!
# The root groups of closed subgroups of `ker(det) ⊆ O(q_l)`

Let `q_l` be the standard split form on `Rˡ` over a commutative ring `R`, with no assumption on `2`.
The split special orthogonal groups are closed subgroups `G` of `ker(det) ⊆ O(q_l)`: for odd `l` the
whole group, and for even `l` the kernel of the Dickson invariant. This file constructs a system of
root groups (`TauCeti.SplitMaximalTorus.RootGroups`) for every such `G` which contains the diagonal
torus and the root subgroups `x_α` of `ker(det)`, given a root datum on the character lattice
`ℤ^{l / 2}` whose roots are the vectors of squared length `2` and, for odd `l`, also `1`.

The three conditions are checked on matrices:

* the diagonal torus acts on `x_α` through the root of `α`;
* a matrix `1 + ε M` over the dual numbers which preserves `q_l` and has determinant one is a
  combination of the derivatives of the torus and of the root matrices, so the Lie algebras of the
  torus and of the root groups span that of `G`;
* opposite root matrices satisfy the relation of the opposite root groups in rank one. For the short
  roots this holds after the parameter of `x_{-ε_k}` is multiplied by `-1`.

## Main definitions

* `TauCeti.AntidiagonalSpecialOrthogonal.rootGroupsOfSurjective`: the system of root groups.

## Main results

* `TauCeti.AntidiagonalSpecialOrthogonal.hasConjugationWeight_splitFormRootSubgroupCoordinateMap`:
  the diagonal torus of `ker(det)` normalizes each root subgroup through its root.
* `TauCeti.AntidiagonalSpecialOrthogonal.detKernelPointsMulEquiv_rootGroupsOfSurjective_rootPoints`:
  the matrices of the points of the root groups.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1 and
  Notations 1.3.
-/

public section

open CategoryTheory Matrix WithConv TauCeti.AdditiveGroup
open TauCeti.QuadraticForm (splitForm)

universe u v w

/-- A torus acting on `x : 𝔾ₐ → G` through a character, after a closed immersion `G → G'`, does so
in `G`. -/
theorem BialgHom.HasConjugationWeight.of_comp {R H H' X : Type*} [CommSemiring R] [CommSemiring H]
    [Bialgebra R H] [CommSemiring H'] [Bialgebra R H'] [CommMonoid X]
    {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X}
    {f : H' →ₐc[R] H} (hf : Function.Surjective f)
    (h : (x.comp f).HasConjugationWeight (π.comp f) α) : x.HasConjugationWeight π α := by
  rw [hasConjugationWeight_iff] at h ⊢
  apply mapDomain_injective_of_surjective f hf
  simpa only [mapDomain_comp, MonoidHom.comp_apply, ← map_mul] using h

namespace TauCeti.AntidiagonalSpecialOrthogonal

variable {R : Type u} [CommRing R] {l : ℕ}

/-! ### Points and weights of the root subgroups -/

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

/-- Pre-composition with the coordinate morphism of a root subgroup of `ker(det) ⊆ O(q_l)` is the
homomorphism `splitFormRootSubgroupPoints`. -/
theorem mapDomain_splitFormRootSubgroupCoordinateMap (α : SplitFormRootIndex l)
    (p : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    (splitFormRootSubgroupCoordinateMap α R).hom.mapDomain p = splitFormRootSubgroupPoints α R p :=
  -- The components of `mapPointsFunctor` are the maps `BialgHom.mapDomain` by definition.
  mapPointsFunctor_splitFormRootSubgroupCoordinateMap_app α R (CommAlgCat.of R A) p

/-- Pre-composition with the coordinate morphism of the diagonal torus, on points. -/
private theorem mapDomain_diagonalTorus
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (l / 2)) →₀ ℤ)) →ₐ[R] A)) :
    (splitFormDiagonalTorusCoordinateMap R l).hom.mapDomain t =
      splitFormDiagonalTorusPoints R l A t :=
  (splitFormDiagonalTorusPoints_apply R l A t).symm

end Points

/-- **The diagonal torus of `ker(det) ⊆ O(q_l)` normalizes each root subgroup through its root.** -/
theorem hasConjugationWeight_splitFormRootSubgroupCoordinateMap (α : SplitFormRootIndex l) :
    (splitFormRootSubgroupCoordinateMap α R).hom.HasConjugationWeight
      (splitFormDiagonalTorusCoordinateMap R l).hom (SplitTorus.weightCharacter α.root.{u}) := by
  refine BialgHom.hasConjugationWeight_iff_forall.mpr fun A _ _ t a ↦ ?_
  let : CommRing A := { Algebra.semiringToRing R with mul_comm := mul_comm }
  rw [mapDomain_diagonalTorus, mapDomain_splitFormRootSubgroupCoordinateMap,
    mapDomain_splitFormRootSubgroupCoordinateMap, ← mul_inv_eq_iff_eq_mul,
    splitFormDiagonalTorusPoints_mul_splitFormRootSubgroupPoints_mul_inv,
    DiagonalizableGroup.charOfPoint_apply_coe, MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-! ### The tangent matrix of a dual-number point -/

section Tangent

variable (d : Derivation R (GeneralLinear.coordinateHopfAlgebra R l)
  (Bialgebra.CounitAlgebra R (GeneralLinear.coordinateHopfAlgebra R l) R))

/-- The matrix of the point `1 + ε d` of `GL_l` is `1` modulo `ε`. -/
private theorem map_fst_pointsMulEquiv_dualNumberPoint :
    (GeneralLinear.pointsMulEquiv l d.dualNumberPoint : Matrix (Fin l) (Fin l) (DualNumber R)).map
      TrivSqZeroExt.fst = 1 := by
  ext i j
  rw [Matrix.map_apply, GeneralLinear.pointsMulEquiv_apply,
    GeneralLinear.pointToGeneralLinear_apply,
    Derivation.dualNumberPoint_apply, GeneralLinear.coordinateHopfAlgebra_counit_X,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
    Algebra.algebraMap_self, RingHom.id_apply, Matrix.one_apply]

/-- The infinitesimal part of the matrix of the point `1 + ε d` of `GL_l` is the matrix of the
tangent vector `d`. -/
private theorem map_snd_pointsMulEquiv_dualNumberPoint :
    (GeneralLinear.pointsMulEquiv l d.dualNumberPoint : Matrix (Fin l) (Fin l) (DualNumber R)).map
      TrivSqZeroExt.snd = GeneralLinear.tangentMatrix l d := by
  ext i j
  rw [Matrix.map_apply, GeneralLinear.pointsMulEquiv_apply,
    GeneralLinear.pointToGeneralLinear_apply,
    Derivation.dualNumberPoint_apply, GeneralLinear.tangentMatrix_apply, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

end Tangent

/-! ### Root groups of a closed subgroup containing the torus and the root subgroups -/

section ClosedSubgroup

variable {H : CommHopfAlgCat.{u} R}
  (ρ : QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l) ⟶ H)

/-- The matrix of a point of the closed subgroup. -/
private noncomputable def matrixOf {A : Type w} [CommRing A] [Algebra R A]
    (p : WithConv (H →ₐ[R] A)) : Matrix (Fin l) (Fin l) A :=
  ((QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) A (ρ.hom.mapDomain p) :
    GL (Fin l) A) : Matrix (Fin l) (Fin l) A)

variable {ρ} in
private theorem matrixOf_injective (hρ : Function.Surjective ρ.hom) {A : Type w} [CommRing A]
    [Algebra R A] : Function.Injective (matrixOf ρ (A := A)) := fun _ _ h ↦
  BialgHom.mapDomain_injective_of_surjective _ hρ
    ((QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) A).injective
      (Subtype.ext (Units.ext h)))

private theorem matrixOf_mul {A : Type w} [CommRing A] [Algebra R A]
    (p q : WithConv (H →ₐ[R] A)) : matrixOf ρ (p * q) = matrixOf ρ p * matrixOf ρ q := by
  simp only [matrixOf, map_mul, Subgroup.coe_mul, Units.val_mul]

/-- The restriction of functions from `GL_l` to the closed subgroup. -/
private noncomputable def restriction : GeneralLinear.coordinateHopfAlgebra R l →ₐc[R] H :=
  ρ.hom.comp (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
    (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))).hom

private theorem pointsMulEquiv_restriction {A : Type w} [CommRing A] [Algebra R A]
    (p : WithConv (H →ₐ[R] A)) :
    (GeneralLinear.pointsMulEquiv l ((restriction ρ).mapDomain p) : Matrix (Fin l) (Fin l) A) =
      matrixOf ρ p := by
  rw [matrixOf, ← QuadraticOrthogonal.detKernelPointsMulEquiv_coe, restriction,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  rfl

variable {x : SplitFormRootIndex l → (H ⟶ AdditiveGroup.coordinateHopfAlgebra R)}
  (hx : ∀ α, ρ ≫ x α = splitFormRootSubgroupCoordinateMap α R)

/-- The root group of an index, with the parameter multiplied by the sign of the index. -/
private noncomputable def signedRootHom (x : SplitFormRootIndex l →
    (H ⟶ AdditiveGroup.coordinateHopfAlgebra R)) (α : SplitFormRootIndex l) :
    H ⟶ AdditiveGroup.coordinateHopfAlgebra R :=
  x α ≫ CommHopfAlgCat.ofHom (scaleBialgHom ((α.sign : ℤ) : R))

include hx in
private theorem matrixOf_signedRootHom (α : SplitFormRootIndex l) {A : Type w} [CommRing A]
    [Algebra R A] (a : A) :
    matrixOf ρ ((signedRootHom x α).hom.mapDomain (gaPointsMulEquiv.symm (.ofAdd a))) =
      splitFormRootMatrix α (((α.sign : ℤ) : A) * a) := by
  have h : (signedRootHom x α).hom = (scaleBialgHom ((α.sign : ℤ) : R)).comp (x α).hom := rfl
  have h' : (splitFormRootSubgroupCoordinateMap α R).hom = (x α).hom.comp ρ.hom := by
    rw [← hx, _root_.CommHopfAlgCat.hom_comp]
  rw [h, BialgHom.mapDomain_scaleBialgHom_comp, matrixOf, ← MonoidHom.comp_apply,
    ← BialgHom.mapDomain_comp, ← h', mapDomain_splitFormRootSubgroupCoordinateMap,
    detKernelPointsMulEquiv_splitFormRootSubgroupPoints, coe_splitFormRootPoints,
    coe_splitFormRootHom, MulEquiv.apply_symm_apply, toAdd_ofAdd, map_intCast]

/-! ### The Lie algebra -/

/-- The matrix of a tangent vector of the closed subgroup, as a linear map. -/
private noncomputable def tangentMap :
    Module.Dual R (Bialgebra.CotangentSpace R H) →ₗ[R] Matrix (Fin l) (Fin l) R :=
  GeneralLinear.cotangentDualMatrixEquiv.toLinearMap ∘ₗ
    Derivation.dualCotangentMap (restriction ρ)

private theorem tangentMap_apply (z : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    tangentMap ρ z = GeneralLinear.tangentMatrix l (derivationComp (B := R) (restriction ρ)
      (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R) z)) := by
  rw [tangentMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    GeneralLinear.cotangentDualMatrixEquiv_apply, Derivation.cotangentLinearEquiv_dualCotangentMap]

variable {ρ} in
private theorem tangentMap_injective (hρ : Function.Surjective ρ.hom) :
    Function.Injective (tangentMap ρ) := by
  rw [tangentMap, LinearMap.coe_comp]
  refine GeneralLinear.cotangentDualMatrixEquiv.injective.comp
    (BialgHom.dualCotangentMap_injective_of_surjective _ ?_)
  rw [restriction, BialgHom.coe_comp]
  exact hρ.comp (CommHopfAlgCat.mkQuotient_surjective _ _)

/-- The matrix `1 + ε M` of the dual-number point of a tangent vector. -/
private theorem exists_dualNumber_matrix (z : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    ∃ N ∈ QuadraticOrthogonal.detKernelPointsSubgroup R l (splitForm R l) (DualNumber R),
      (N : Matrix (Fin l) (Fin l) (DualNumber R)).map TrivSqZeroExt.fst = 1 ∧
      (N : Matrix (Fin l) (Fin l) (DualNumber R)).map TrivSqZeroExt.snd = tangentMap ρ z := by
  let D := Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R) z
  refine ⟨_, (QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) (DualNumber R)
    (ρ.hom.mapDomain D.dualNumberPoint)).property, ?_⟩
  have h := pointsMulEquiv_restriction ρ D.dualNumberPoint
  rw [Derivation.mapDomain_dualNumberPoint, matrixOf] at h
  rw [← h, map_fst_pointsMulEquiv_dualNumberPoint, map_snd_pointsMulEquiv_dualNumberPoint,
    tangentMap_apply]
  exact ⟨rfl, rfl⟩

include hx in
/-- The derivative of a signed root matrix is the matrix of a tangent vector of its root group. -/
private theorem splitFormRootTangent_mem (α : SplitFormRootIndex l) :
    splitFormRootTangent α ∈ (LinearMap.range
      (Derivation.dualCotangentMap (signedRootHom x α).hom)).map (tangentMap ρ) := by
  let d := (gaTangentLinearEquiv (R := R) (B := R)).symm 1
  let y := (Derivation.cotangentLinearEquiv (R := R)
    (A := AdditiveGroup.coordinateHopfAlgebra R) (B := R)).symm d
  have h : tangentMap ρ (Derivation.dualCotangentMap (signedRootHom x α).hom y) =
      ((α.sign : ℤ) : R) • splitFormRootTangent α := by
    rw [tangentMap_apply, Derivation.cotangentLinearEquiv_dualCotangentMap,
      LinearEquiv.apply_symm_apply, ← map_snd_pointsMulEquiv_dualNumberPoint,
      ← Derivation.mapDomain_dualNumberPoint, ← Derivation.mapDomain_dualNumberPoint,
      dualNumberPoint_gaTangentLinearEquiv_symm, pointsMulEquiv_restriction,
      matrixOf_signedRootHom ρ hx]
    ext i j
    have hs : (((α.sign : ℤ) : DualNumber R)) * TrivSqZeroExt.inr 1 =
        TrivSqZeroExt.inr ((α.sign : ℤ) : R) := by
      rw [← TrivSqZeroExt.inl_intCast, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
    rw [Matrix.map_apply, hs, snd_splitFormRootMatrix_inr, Matrix.smul_apply, smul_eq_mul]
  refine ⟨((α.sign : ℤ) : R) • Derivation.dualCotangentMap (signedRootHom x α).hom y,
    Submodule.smul_mem _ _ ⟨y, rfl⟩, ?_⟩
  rw [map_smul, h, smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, one_smul]

variable [Algebra.FiniteType R H] {T : SplitMaximalTorus R H (l / 2)}
  (hT : ρ ≫ T.coordinateMap = splitFormDiagonalTorusCoordinateMap R l)

include hT in
/-- The diagonal matrices `E_ii - E_{i' i'}` are the matrices of tangent vectors of the torus. -/
private theorem single_sub_single_rev_mem {i : Fin l} (hi : i ≠ i.rev) :
    single i i (1 : R) - single i.rev i.rev 1 ∈
      (LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom)).map (tangentMap ρ) := by
  let ψ := SplitTorus.cocharEquiv.symm (diagonalTorusWeight.{u} l i)
  let d := (MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1
  let y := (Derivation.cotangentLinearEquiv (R := R) (B := R)).symm
    (derivationComp (B := R) ((BialgHom.id R _).cocharacter ψ) d)
  refine ⟨Derivation.dualCotangentMap T.coordinateMap.hom y, ⟨y, rfl⟩, ?_⟩
  have hπ : T.coordinateMap.hom.comp (restriction ρ) =
      GeneralLinear.weightTorusCoordinateBialgHom (S := R) (diagonalTorusWeight.{u} l) := by
    rw [← GeneralLinear.hom_weightTorusCoordinateMap,
      ← mkQuotient_comp_splitFormDiagonalTorusCoordinateMap, ← hT]
    rfl
  rw [tangentMap_apply, Derivation.cotangentLinearEquiv_dualCotangentMap,
    LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply (derivationComp T.coordinateMap.hom),
    ← derivationComp_comp,
    BialgHom.cocharacter_id_comp,
    GeneralLinear.tangentMatrix_derivationComp_cocharacter_of_weightTorus (restriction ρ)
      T.coordinateMap.hom _ hπ ψ, LinearEquiv.apply_symm_apply]
  have hw (a : Fin l) : (ψ (Multiplicative.ofAdd
      (Finsupp.equivFunOnFinite.symm (diagonalTorusWeight.{u} l a)))).toAdd =
        (if a = i then 1 else 0) - (if a = i.rev then 1 else 0) := by
    rw [← diagonalTorusWeight_dotProduct, ← DiagonalizableGroup.pairing_def,
      SplitTorus.pairing_ofAdd_cocharEquiv_symm]
    rfl
  ext p q
  simp only [hw, Matrix.sub_apply, single_apply, diagonal_apply]
  by_cases h : p = q
  · subst h
    by_cases h1 : p = i
    · subst h1
      simp [hi, hi.symm]
    · by_cases h2 : p = i.rev
      · subst h2
        simp [hi, h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  · have h1 : ¬ (i = p ∧ i = q) := fun e ↦ h (e.1.symm.trans e.2)
    have h2 : ¬ (i.rev = p ∧ i.rev = q) := fun e ↦ h (e.1.symm.trans e.2)
    simp [h, h1, h2]

variable {ρ} in
include hT hx in
/-- The Lie algebra is spanned by those of the torus and of the root groups of standard indices. -/
private theorem eq_top_of_standard (hρ : Function.Surjective ρ.hom)
    {W : Submodule R (Module.Dual R (Bialgebra.CotangentSpace R H))}
    (hdiag : LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom) ≤ W)
    (hroot : ∀ α : SplitFormRootIndex l, α.IsStandard →
      LinearMap.range (Derivation.dualCotangentMap (signedRootHom x α).hom) ≤ W) : W = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨N, hN, hfst, hsnd⟩ := exists_dualNumber_matrix ρ z
  obtain ⟨hform, hdet⟩ := (QuadraticOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff N).mp hN
  have hz : tangentMap ρ z ∈ W.map (tangentMap ρ) := by
    refine mem_of_forall_polar_splitForm_eq_zero_of_trace_eq_zero (fun v ↦ ?_) ?_
      (fun i hi ↦ Submodule.map_mono hdiag (single_sub_single_rev_mem ρ hT hi))
      (fun α hα ↦ Submodule.map_mono (hroot α hα) (splitFormRootTangent_mem ρ hx α))
    · rw [← hsnd]
      exact polar_splitForm_mulVec_eq_zero_of_dualNumber hfst hform v
    · rw [← hsnd, ← snd_det_eq_trace_of_fst_eq_one _ hfst, hdet, TrivSqZeroExt.snd_one]
  obtain ⟨w, hw, hwz⟩ := hz
  rwa [← tangentMap_injective hρ hwz]

/-! ### The system of root groups -/

include hT in
/-- The matrix of a cocharacter of the torus is diagonal, with entries the powers of the parameter
given by the pairings with the weights. -/
private theorem matrixOf_pointsHom_cocharacter
    (ψ : Multiplicative (ULift.{u} (Fin (l / 2)) →₀ ℤ) →* Multiplicative ℤ)
    {A : Type w} [CommRing A] [Algebra R A] (c : Aˣ) :
    matrixOf ρ (Cocharacter.pointsHom A (T.coordinateMap.hom.cocharacter ψ) c) =
      diagonal fun k ↦ ((c ^ DiagonalizableGroup.pairing
        (SplitTorus.weightCharacter (diagonalTorusWeight.{u} l k)) ψ : Aˣ) : A) := by
  have h : (splitFormDiagonalTorusCoordinateMap R l).hom = T.coordinateMap.hom.comp ρ.hom := by
    rw [← hT, _root_.CommHopfAlgCat.hom_comp]
  rw [BialgHom.pointsHom_cocharacter, matrixOf, ← MonoidHom.comp_apply,
    ← BialgHom.mapDomain_comp, ← h, mapDomain_diagonalTorus,
    detKernelPointsMulEquiv_splitFormDiagonalTorusPoints, GeneralLinearGroup.coe_diagonal_apply]
  congr 1
  funext k
  rw [← SplitTorus.charOfPoint_weightCharacter, ← DiagonalizableGroup.pointsMulEquiv_apply,
    DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom]

variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
  {P : RootDatum ι (ULift.{u} (Fin (l / 2)) →₀ ℤ) Y}
  (hroot : ∀ v : ULift.{u} (Fin (l / 2)) → ℤ,
    (∃ i, ⇑(P.root i) = v) ↔ v ⬝ᵥ v = 2 ∨ Odd l ∧ v ⬝ᵥ v = 1)
  (hcoroot : ∀ i v, (⇑(P.root i) ⬝ᵥ ⇑(P.root i)) * P.toLinearMap v (P.coroot i) =
    2 * (⇑v ⬝ᵥ ⇑(P.root i)))

/-- **The root groups of a closed subgroup of `ker(det) ⊆ O(q_l)`** which contains the diagonal
torus and the root subgroups. The subgroup is given by the restriction `ρ` of functions. The roots
of the root datum `P` are the vectors of squared length `2` and, for odd `l`, `1`, and its coroots
are given by `(α · α) ⟨v, α^∨⟩ = 2 (v · α)`. The root group of a root is the root subgroup
`y_α(a) = x_α(sign α · a)` of its standard index. -/
noncomputable def rootGroupsOfSurjective (hρ : Function.Surjective ρ.hom) : T.RootGroups P where
  rootHom i := signedRootHom x (.ofRoot (P.root i) ((hroot _).mp ⟨i, rfl⟩))
  rootHom_surjective i := by
    refine (scaleBialgHom_surjective ((Units.isUnit _).map (Int.castRingHom R))).comp ?_
    refine Function.Surjective.of_comp (g := ρ.hom) ?_
    have h := splitFormRootSubgroupCoordinateMap_surjective
      (.ofRoot (P.root i) ((hroot _).mp ⟨i, rfl⟩)) R
    rwa [← hx, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp] at h
  hasConjugationWeight i := by
    have h := hasConjugationWeight_splitFormRootSubgroupCoordinateMap (R := R)
      (.ofRoot (P.root i) ((hroot _).mp ⟨i, rfl⟩))
    rw [← hx, ← hT, _root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp,
      SplitFormRootIndex.root_ofRoot, SplitTorus.weightCharacter_coe] at h
    exact BialgHom.HasConjugationWeight.scale (.of_comp hρ h) _
  range_sup_iSup_range_eq_top := by
    refine eq_top_of_standard hx hT hρ le_sup_left fun α hα ↦ le_sup_of_le_right ?_
    obtain ⟨i, hi⟩ := (hroot α.root).mpr (exists_splitFormRootIndex_root_eq_iff.mp ⟨α, rfl⟩)
    refine le_iSup_of_le i (le_of_eq ?_)
    rw [hα.ofRoot_eq hi.symm]
  mapDomain_mul_opposite i A _ _ a b c hc := by
    have hopp : SplitFormRootIndex.ofRoot (P.root (P.reflectionPerm i i))
        ((hroot _).mp ⟨_, rfl⟩) =
          (SplitFormRootIndex.ofRoot (P.root i) ((hroot _).mp ⟨i, rfl⟩)).opposite := by
      refine (SplitFormRootIndex.isStandard_ofRoot _).opposite.ofRoot_eq ?_ _
      rw [SplitFormRootIndex.root_opposite, SplitFormRootIndex.root_ofRoot,
        P.root_reflectionPerm, P.reflection_apply_self]
      rfl
    apply matrixOf_injective hρ
    rw [hopp]
    simp only [matrixOf_mul, matrixOf_signedRootHom ρ hx]
    rw [SplitMaximalTorus.corootPoints_def, SplitMaximalTorus.cocharacter_def,
      matrixOf_pointsHom_cocharacter ρ hT]
    refine splitFormRootMatrix_mul_splitFormRootMatrix_opposite.{u} _ hc fun k ↦ ?_
    rw [LinearMap.pairing_coweightCocharacter, SplitFormRootIndex.root_ofRoot]
    rw [hcoroot]
    congr 2
    exact funext fun j ↦ SplitTorus.toAdd_weightCharacter _ j

/-- On points, the root group of a root `P.root i` is `a ↦ x_α(sign α · a)`, where `α` is the
standard index of the root. -/
theorem detKernelPointsMulEquiv_rootGroupsOfSurjective_rootPoints (hρ : Function.Surjective ρ.hom)
    {i : ι} {α : SplitFormRootIndex l} (hα : α.IsStandard) (h : α.root = ⇑(P.root i))
    {A : Type*} [CommRing A] [Algebra R A] (a : A) :
    ((QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) A (ρ.hom.mapDomain
        ((rootGroupsOfSurjective ρ hx hT hroot hcoroot hρ).rootPoints i (.ofAdd a))) :
      GL (Fin l) A) : Matrix (Fin l) (Fin l) A) =
        splitFormRootMatrix α (((α.sign : ℤ) : A) * a) := by
  rw [SplitMaximalTorus.RootGroups.rootPoints_ofAdd, ← matrixOf_signedRootHom ρ hx,
    ← hα.ofRoot_eq h ((hroot _).mp ⟨i, rfl⟩)]
  rfl

end ClosedSubgroup

end TauCeti.AntidiagonalSpecialOrthogonal
