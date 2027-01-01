/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.GeneratorBasis
public import TauCeti.Algebra.Homology.DG.Twisted.Kunneth
public import TauCeti.Algebra.Homology.DG.Twisted.RestrictedCoefficients

/-!
# From a twisted complex to the augmented complex of its cocycle

Let `m` be a twisting cocycle on a finite set `P` of generators over a differential graded algebra
`A` with an augmentation `ε : A → R`. Its augmented complex
(`TauCeti.TwistingCocycle.augmentedCochainComplex`) is the complex of free modules on `P` with
differential the matrix `ε(m x y)`. It is the twisted complex of `m` with coefficients in the
ground ring `R`, on which `A` acts through `ε`
(`TauCeti.TwistingCocycle.mapTwistedCochainComplexIsoAugmentedCochainComplex`).

So a morphism `ψ : ℳ → R` of differential graded right modules over `A`, an augmentation of the
coefficients, induces a map from the twisted complex `ℳ ⊗ ⟨P⟩` to the augmented complex, sending
`∑ₓ α x ⊗ x` to `∑ₓ ψ(α x) • x` (`TauCeti.TwistingCocycle.toAugmentedCochainComplex`), and it is a
quasi-isomorphism when `ψ` is (`TauCeti.TwistingCocycle.quasiIso_toAugmentedCochainComplex`). For
instance the chains on a contractible space with an action of a topological monoid `G`, as
coefficients over the chains of `G`, compute the homology of the augmented complex.

## Main definitions

* `TauCeti.TwistingCocycle.mapTwistedCochainComplexIsoAugmentedCochainComplex`: the twisted complex
  of `ε ∘ m` with coefficients in the ground ring is the augmented complex.
* `TauCeti.TwistingCocycle.toAugmentedCochainComplex`: the map to the augmented complex induced by
  an augmentation of the coefficients.

## Main results

* `TauCeti.TwistingCocycle.toAugmentedCochainComplex_f_apply`: its value on a vector of
  coefficients.
* `TauCeti.TwistingCocycle.quasiIso_toAugmentedCochainComplex`: it is a quasi-isomorphism when the
  augmentation of the coefficients is.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 2 and 3.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.TwistingCocycle

universe u uA

variable {R : Type u} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {P : Type u} {ind : P → ℤ} [Fintype P]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  (m : TwistingCocycle 𝒜 d P ind) (e : DGAlgAugmentation h)

/-- **The augmented complex is a twisted complex over the ground ring**: the twisted complex of the
image `ε ∘ m` of `m` under an augmentation `ε`, with coefficients in the ground ring, is the
augmented complex of `m`, with the same generators. -/
def mapTwistedCochainComplexIsoAugmentedCochainComplex :
    (m.map e).twistedCochainComplex (0 : R →ₗ[R] R)
        (isDGAlgebra_trivialGrading R).isDGRightModule ≅ m.augmentedCochainComplex e :=
  (m.map e).twistedCochainComplexIsoGradedMatrixComplex (fun _ ↦ rfl) ≪≫
    gradedMatrixComplexIsoOfEquiv (.refl P) (fun _ ↦ rfl) (Matrix.ext fun x y ↦ by
      rw [Matrix.submatrix_apply, Equiv.refl_apply, Equiv.refl_apply, augmentedMatrix_apply,
        Matrix.of_apply, map_m])

/-- The identification of the twisted complex of `ε ∘ m` with the augmented complex sends the
generator `x` of the twisted complex to the generator `x` of the augmented complex. -/
@[simp]
theorem mapTwistedCochainComplexIsoAugmentedCochainComplex_hom_f_generatorBasis (n : ℤ)
    (x : {x // -ind x = n}) :
    ((m.mapTwistedCochainComplexIsoAugmentedCochainComplex e).hom.f n).hom
        ((m.map e).generatorBasis (fun _ ↦ rfl) n x) =
      gradedMatrixComplexBasis _ (m.augmentedMatrix e) (fun _ _ ↦ m.augmentedMatrix_degree e)
        (m.augmentedMatrix_mul_self e) n x := by
  rw [mapTwistedCochainComplexIsoAugmentedCochainComplex, Iso.trans_hom, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    twistedCochainComplexIsoGradedMatrixComplex_hom_f_generatorBasis]
  -- The hypotheses on the matrix `Matrix.of (m.map e).m` are stated for the entries of
  -- `(m.map e).m`. The two agree only up to unfolding `Matrix.of`, which blocks `rw`, so the lemma
  -- is applied as a term.
  exact gradedMatrixComplexIsoOfEquiv_hom_f_basis _ _ _ n x

/-- The inverse identification of the augmented complex with the twisted complex of `ε ∘ m` sends
the generator `x` of the augmented complex to the generator `x` of the twisted complex. -/
@[simp]
theorem mapTwistedCochainComplexIsoAugmentedCochainComplex_inv_f_gradedMatrixComplexBasis (n : ℤ)
    (x : {x // -ind x = n}) :
    ((m.mapTwistedCochainComplexIsoAugmentedCochainComplex e).inv.f n).hom
        (gradedMatrixComplexBasis _ (m.augmentedMatrix e) (fun _ _ ↦ m.augmentedMatrix_degree e)
          (m.augmentedMatrix_mul_self e) n x) =
      (m.map e).generatorBasis (fun _ ↦ rfl) n x := by
  rw [mapTwistedCochainComplexIsoAugmentedCochainComplex, Iso.trans_inv, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  -- As for `hom`, the evaluation lemmas are applied as terms.
  refine (congrArg _ (gradedMatrixComplexIsoOfEquiv_inv_f_basis _ _ _ n x)).trans ?_
  exact twistedCochainComplexIsoGradedMatrixComplex_inv_f_gradedMatrixComplexBasis _ _ n x

/-- The identification of the twisted complex of `ε ∘ m` with the augmented complex sends a vector
of coefficients `a` to `∑ₓ a x • x`. -/
theorem mapTwistedCochainComplexIsoAugmentedCochainComplex_hom_f_apply (n : ℤ)
    (a : ((m.map e).twistedCochainComplex (0 : R →ₗ[R] R)
      (isDGAlgebra_trivialGrading R).isDGRightModule).X n) :
    ((m.mapTwistedCochainComplexIsoAugmentedCochainComplex e).hom.f n).hom a =
      ∑ x : {x // -ind x = n}, (twistedCochainComplexXEquiv (m.map e).mem_graded (m.map e).twisting
        (isDGAlgebra_trivialGrading R).isDGRightModule n a : P → R) x •
          gradedMatrixComplexBasis _ (m.augmentedMatrix e) (fun _ _ ↦ m.augmentedMatrix_degree e)
            (m.augmentedMatrix_mul_self e) n x := by
  conv_lhs => rw [← ((m.map e).generatorBasis (e := fun x ↦ -ind x) (fun _ ↦ rfl) n).sum_repr a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, generatorBasis_repr_apply,
    mapTwistedCochainComplexIsoAugmentedCochainComplex_hom_f_generatorBasis]

variable {M : DGRightModuleCat.{u, uA, u} h}
  (ψ : M ⟶ (DGRightModuleCat.restrictScalars e).obj
    (.of (isDGAlgebra_trivialGrading R).isDGRightModule))

/-- **The map from a twisted complex to the augmented complex** induced by an augmentation
`ψ : ℳ → R` of the coefficients, a morphism of differential graded right modules to the ground ring
on which `A` acts through `ε`: it sends `∑ₓ α x ⊗ x` to `∑ₓ ψ(α x) • x`. -/
def toAugmentedCochainComplex :
    m.twistedCochainComplex M.differential M.isDGRightModule ⟶ m.augmentedCochainComplex e :=
  m.twistedCochainComplexMap _ _ ψ ≫
    (m.twistedCochainComplexRestrictScalarsObjIso e
      (.of (isDGAlgebra_trivialGrading R).isDGRightModule)).hom ≫
    (m.mapTwistedCochainComplexIsoAugmentedCochainComplex e).hom

/-- The map to the augmented complex applies the augmentation `ψ` to every coefficient. -/
theorem toAugmentedCochainComplex_f_apply (n : ℤ)
    (a : (m.twistedCochainComplex M.differential M.isDGRightModule).X n) :
    ((m.toAugmentedCochainComplex e ψ).f n).hom a =
      ∑ x : {x // -ind x = n}, DGRightModuleCat.restrictScalarsEquiv e
          (.of (isDGAlgebra_trivialGrading R).isDGRightModule)
          (ψ ((twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule n a).val x)) •
        gradedMatrixComplexBasis _ (m.augmentedMatrix e) (fun _ _ ↦ m.augmentedMatrix_degree e)
          (m.augmentedMatrix_mul_self e) n x := by
  rw [toAugmentedCochainComplex, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    mapTwistedCochainComplexIsoAugmentedCochainComplex_hom_f_apply]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (· • _) ?_
  -- The goal reads the coefficients of `ε ∘ m` in the ring `R` itself, as in
  -- `mapTwistedCochainComplexIsoAugmentedCochainComplex_hom_f_apply`, while the evaluation lemma
  -- for `twistedCochainComplexRestrictScalarsObjIso` reads them in the carrier of the bundled
  -- module `DGRightModuleCat.of _`. The two agree only up to unfolding, which blocks `rw`, so the
  -- evaluation lemmas are applied as terms.
  refine (congrFun (m.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_hom_f
    e (.of (isDGAlgebra_trivialGrading R).isDGRightModule) n _) x).trans (congrArg _ ?_)
  exact congrFun (m.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply _ _ ψ n a) x

/-- **An acyclic augmentation of the coefficients computes the augmented complex**: when
`ψ : ℳ → R` is a quasi-isomorphism, so is the map from the twisted complex with coefficients in `ℳ`
to the augmented complex. -/
theorem quasiIso_toAugmentedCochainComplex (hψ : DGRightModuleCat.IsQuasiIso ψ) :
    QuasiIso (m.toAugmentedCochainComplex e ψ) := by
  have := m.quasiIso_twistedCochainComplexMap _ _ hψ
  rw [toAugmentedCochainComplex]
  infer_instance

end TauCeti.TwistingCocycle
