/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Basic
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Symplectic.Basic
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.BaseChange
import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Smooth
import TauCeti.AlgebraicGeometry.Grassmannian.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints

/-!
# The symplectic incidence scheme of a single self-dual lattice

Let `Q` be the antidiagonal alternating form on `R^(2m)` (`TauCeti.JAntidiag`) and let `a` be the
sequence of indices of a standard lattice chain, as in
`TauCeti.AlgebraicGeometry.standardSymplecticChainScheme`. A lattice `Λ_{a i}` of the chain is
fixed by the duality `j ↦ -j` exactly when `a i = 0` or `a i = m`: `Λ₀` is self-dual, and the dual
of `Λ_m` is `π⁻¹ Λ_m`. For such an index the summand `F_i` of every point is Lagrangian for `Q`
(`TauCeti.AlgebraicGeometry.standardSymplecticChain_toSubmodule_eq_orthogonal_self`), so the
projection to the `i`th Grassmannian factors through the Lagrangian Grassmannian of `Q`, the
isotropic Grassmannian `Module.Grassmannian.schemeIsotropicLocus` of `Q` of quotient rank `m`
(`TauCeti.AlgebraicGeometry.standardSymplecticChainLagrangianProjection`). Unlike the projection
`TauCeti.AlgebraicGeometry.standardSymplecticChainProjection` to the first lattice, this one uses
`Q` itself rather than its pullback to `Λ_{a i}`, which for `a i = m` is `π Q`.

For the chain of the single lattice `Λ₀`, or of the single lattice `Λ_m`, the projection is an
isomorphism over the base, for every commutative ring `R` and every `π`
(`TauCeti.AlgebraicGeometry.isIso_standardSymplecticChainLagrangianProjection_finOne`). The
Lagrangian Grassmannian is smooth over the base of relative dimension `m (m + 1) / 2`
(`Module.Grassmannian.smoothOfRelativeDimension_schemeIsotropicLocus_of_toMatrix_eq_J`), because
a reindexing of the standard basis is a symplectic basis for `Q`
(`TauCeti.toMatrix_toBilin'_JAntidiag_reindex`). So the symplectic incidence scheme of a single
self-dual lattice is smooth, and in particular flat, over the base. Over the ring of integers of a
`p`-adic field this is the local model of `GSp_{2m}` at hyperspecial level, in every residue
characteristic. For `m = 2` its relative dimension is `3`, whereas the Grassmannian of planes in
a space of rank `4` has dimension `4`. For a single lattice not fixed by the duality there is no
annihilator condition, and the scheme is the Grassmannian, which is smooth as well.

## Main definitions

* `TauCeti.AlgebraicGeometry.standardSymplecticChainLagrangianProjection`: the projection of the
  symplectic incidence scheme to the Lagrangian Grassmannian of `Q`, at a lattice fixed by the
  duality.

## Main results

* `TauCeti.AlgebraicGeometry.isIso_standardSymplecticChainLagrangianProjection_finOne`: for a single
  lattice fixed by the duality, the projection is an isomorphism.
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_standardSymplecticChainScheme_finOne_hom`:
  the symplectic incidence scheme of a single lattice fixed by the duality is smooth over the
  base, of relative dimension `m (m + 1) / 2`.
* `TauCeti.AlgebraicGeometry.smooth_standardSymplecticChainScheme_finOne_hom` and
  `TauCeti.AlgebraicGeometry.flat_standardSymplecticChainScheme_finOne_hom`: the symplectic
  incidence scheme of any single lattice is smooth, hence flat, over the base.

## References

* U. Görtz, *On the flatness of local models for the symplectic group*, Adv. Math. 176 (2003), §2,
  for the standard self-dual lattice chains and the symplectic local models.
* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry Matrix Module.Grassmannian TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {π : R} {m r : ℕ} {a : Fin r → Fin (m + m)}

/-- The factorization of the projection to a lattice fixed by the duality through the Lagrangian
Grassmannian, determined by its values on affine points. -/
private noncomputable def selfDualSummandLift {i : Fin r} (hi : a i = -a i) :
    (standardSymplecticChainScheme R π m a).left ⟶
      (schemeIsotropicLocus m (toBilin' (JAntidiag m R))).subscheme :=
  Scheme.homOfAffinePointsOver (standardSymplecticChainScheme R π m a).hom
    (fun _ _ _ g hg ↦ (schemeIsotropicLocusHomEquiv m (toBilin' (JAntidiag m R)) _
      ⟨_, (standardSymplecticChain_toSubmodule_eq_orthogonal_self (Over.homMk g hg) hi).le⟩).val)
    fun _ _ _ _ _ _ _ _ _ _ ↦ by
      rw [← cancel_mono (schemeIsotropicLocus m (toBilin' (JAntidiag m R))).subschemeι,
        Category.assoc, schemeIsotropicLocusHomEquiv_apply_comp_subschemeι,
        schemeIsotropicLocusHomEquiv_apply_comp_subschemeι,
        toSchemeHom_pairingSchemeHomEquiv_apply, toSchemeHom_pairingSchemeHomEquiv_apply]
      simp only [Over.homMk_left, Category.assoc]

private theorem selfDualSummandLift_subschemeι {i : Fin r} (hi : a i = -a i) :
    selfDualSummandLift (R := R) (π := π) hi ≫
        (schemeIsotropicLocus m (toBilin' (JAntidiag m R))).subschemeι =
      pairingSchemeπ R _ _ _ _ _ _ _ _ i :=
  Scheme.hom_ext_of_forall_spec_over (standardSymplecticChainScheme R π m a).hom
    fun _ _ _ g hg ↦ by
      rw [selfDualSummandLift, Scheme.comp_homOfAffinePointsOver_assoc _ _ _ g hg,
        schemeIsotropicLocusHomEquiv_apply_comp_subschemeι,
        toSchemeHom_pairingSchemeHomEquiv_apply]
      simp only [Over.homMk_left]

variable (π) in
/-- **The projection to a self-dual lattice.** For an index `i` with `a i = -a i`, that is, for the
lattice `Λ₀` or `Λ_m` of the chain, the projection of the symplectic incidence scheme to the `i`th
Grassmannian factors through the Lagrangian Grassmannian of the antidiagonal form `Q`. This is a
morphism over the base ring, defined without inverting `π`. -/
noncomputable def standardSymplecticChainLagrangianProjection {i : Fin r} (hi : a i = -a i) :
    standardSymplecticChainScheme R π m a ⟶
      Over.mk ((schemeIsotropicLocus m (toBilin' (JAntidiag m R))).subschemeι ≫
        toSpec R (Fin (m + m) → R) m) :=
  Over.homMk (selfDualSummandLift hi) <| (Category.assoc _ _ _).symm.trans <| by
    rw [selfDualSummandLift_subschemeι, pairingSchemeπ_toSpec]

/-- The projection to the Lagrangian Grassmannian, followed by the inclusion into the Grassmannian,
is the projection of the pairing scheme to its `i`th Grassmannian. -/
@[reassoc (attr := simp)]
theorem standardSymplecticChainLagrangianProjection_left_comp_subschemeι {i : Fin r}
    (hi : a i = -a i) :
    (standardSymplecticChainLagrangianProjection π hi).left ≫
        (schemeIsotropicLocus m (toBilin' (JAntidiag m R))).subschemeι =
      pairingSchemeπ R _ _ _ _ _ _ _ _ i :=
  selfDualSummandLift_subschemeι hi

/-- On an affine point, the projection to the Lagrangian Grassmannian classifies the `i`th summand
of the family of the point. -/
theorem comp_standardSymplecticChainLagrangianProjection_left_comp_subschemeι {A : Type u}
    [CommRing A] [Algebra R A] {i : Fin r} (hi : a i = -a i)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardSymplecticChainScheme R π m a) :
    (g ≫ standardSymplecticChainLagrangianProjection π hi).left ≫
        (schemeIsotropicLocus m (toBilin' (JAntidiag m R))).subschemeι =
      toSchemeHom ((pairingSchemeHomEquiv g).val i) := by
  rw [Over.comp_left, Category.assoc,
    standardSymplecticChainLagrangianProjection_left_comp_subschemeι,
    toSchemeHom_pairingSchemeHomEquiv_apply]

/-- **The incidence scheme of a single self-dual lattice is the Lagrangian Grassmannian.** For the
chain of one lattice with `a 0 = -a 0`, that is `Λ₀` or `Λ_m`, the projection of the symplectic
incidence scheme to the Lagrangian Grassmannian of the antidiagonal form is an isomorphism over the
base, for every commutative ring `R` and every `π`. -/
theorem isIso_standardSymplecticChainLagrangianProjection_finOne {a : Fin 1 → Fin (m + m)}
    (ha : a 0 = -a 0) :
    IsIso (standardSymplecticChainLagrangianProjection (R := R) π ha) := by
  refine Over.Hom.isIso_of_bijective _ fun A _ _ ↦ ⟨fun x y hxy ↦ ?_, fun g ↦ ?_⟩
  · -- both points have the same unique summand
    have h := congrArg (fun z ↦ z.left ≫
      (schemeIsotropicLocus m (toBilin' (JAntidiag m R))).subschemeι) hxy
    simp only [comp_standardSymplecticChainLagrangianProjection_left_comp_subschemeι] at h
    refine (standardSymplecticChainSchemeHomEquivFinOne (π := π) ha).injective (Subtype.ext ?_)
    simpa only [coe_standardSymplecticChainSchemeHomEquivFinOne_apply] using
      toSchemeHom_injective h
  · -- the point whose unique summand is the Lagrangian point classified by `g`
    let N := (schemeIsotropicLocusHomEquiv m (toBilin' (JAntidiag m R)) A).symm ⟨g.left, Over.w g⟩
    refine ⟨(standardSymplecticChainSchemeHomEquivFinOne (π := π) ha).symm N,
      Over.OverMorphism.ext ?_⟩
    rw [← cancel_mono (schemeIsotropicLocus m (toBilin' (JAntidiag m R))).subschemeι,
      comp_standardSymplecticChainLagrangianProjection_left_comp_subschemeι,
      pairingSchemeHomEquiv_standardSymplecticChainSchemeHomEquivFinOne_symm_apply,
      toSchemeHom_schemeIsotropicLocusHomEquiv_symm_apply]

variable (R π) in
/-- **The symplectic local model at a self-dual lattice is smooth.** For the chain of one lattice
with `a 0 = -a 0`, that is `Λ₀` or `Λ_m`, the symplectic incidence scheme is smooth over the base
ring of relative dimension `m (m + 1) / 2`, for every commutative ring `R` and every `π`. Over the
ring of integers of a `p`-adic field this is the local model of `GSp_{2m}` at hyperspecial
level. -/
theorem smoothOfRelativeDimension_standardSymplecticChainScheme_finOne_hom {a : Fin 1 → Fin (m + m)}
    (ha : a 0 = -a 0) :
    SmoothOfRelativeDimension (m * (m + 1) / 2) (standardSymplecticChainScheme R π m a).hom := by
  have := isIso_standardSymplecticChainLagrangianProjection_finOne (R := R) (π := π) ha
  rw [← Over.w (standardSymplecticChainLagrangianProjection π ha),
    MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension _)]
  exact smoothOfRelativeDimension_schemeIsotropicLocus_of_toMatrix_eq_J
    (toMatrix_toBilin'_JAntidiag_reindex R)

variable (R π) in
/-- **The incidence scheme of a single lattice is smooth.** For the chain of one lattice, the
symplectic incidence scheme is smooth over the base ring, for every commutative ring `R` and every
`π`. If the lattice is fixed by the duality, it is the Lagrangian Grassmannian; otherwise there is
no annihilator condition and it is the Grassmannian of `R^(2m)` of quotient rank `m`. -/
theorem smooth_standardSymplecticChainScheme_finOne_hom (a : Fin 1 → Fin (m + m)) :
    Smooth (standardSymplecticChainScheme R π m a).hom := by
  by_cases ha : a 0 = -a 0
  · exact (smoothOfRelativeDimension_standardSymplecticChainScheme_finOne_hom R π ha).smooth
      (m * (m + 1) / 2) _
  · -- no pair of indices of the chain is exchanged by the duality
    have := isIso_pairingSchemeι_of_forall
      (u := fun p : {p : Fin 1 × Fin 1 // a p.2 = -a p.1} ↦ p.val.1) (v := fun p ↦ p.val.2)
      (ω := fun _ ↦ toBilin' (JAntidiag m R)) (α := standardChainTransition R π a)
      (q := fun _ ↦ m) (s := finRotate 1) (t := id)
      fun _ _ _ _ _ p ↦ (ha <| by simpa only [Fin.fin_one_eq_zero] using p.property).elim
    rw [← Over.w (pairingSchemeι R (Fin (m + m) → R) (fun _ ↦ m) (finRotate 1) id
        (standardChainTransition R π a)
        (fun p : {p : Fin 1 × Fin 1 // a p.2 = -a p.1} ↦ p.val.1) (fun p ↦ p.val.2)
        fun _ ↦ toBilin' (JAntidiag m R)),
      ← transitionSchemeπ_toSpec _ _ _ _ _ _ 0]
    -- the projection of the incidence scheme of a single lattice is an isomorphism
    infer_instance

variable (R π) in
/-- **The symplectic local model at a single lattice is flat.** For the chain of one lattice, the
symplectic incidence scheme is flat over the base ring, for every commutative ring `R` and every
`π`, in particular in every residue characteristic. -/
theorem flat_standardSymplecticChainScheme_finOne_hom (a : Fin 1 → Fin (m + m)) :
    Flat (standardSymplecticChainScheme R π m a).hom :=
  have := smooth_standardSymplecticChainScheme_finOne_hom R π a
  inferInstance

end TauCeti.AlgebraicGeometry
