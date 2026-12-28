/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.VanishingFormsStabilizer
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.ZeroLocus
public import TauCeti.LinearAlgebra.SymmetricAlgebra.RelationIdeal
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# The stabilizer in `GLₙ` of the projective closure of a linear system

Let `V` be a `k`-subspace of a domain `F` with a basis `b` indexed by `Fin n`, for
instance a linear system on a variety with function field `F`. The basis vectors are homogeneous
coordinates of a rational map to projective space, and the closure of its image is the zero locus
`Z` of the homogeneous relations of the tuple `b` (`TauCeti.MvPolynomial.homogeneousRelations`),
which, when `V ≠ ⊥`, is the closure of the projective point of `b`
(`TauCeti.MvPolynomial.projectivePoint`).

An invertible matrix `g` maps `Z` onto itself exactly when the linear endomorphism of `V` with
matrix `g` in the basis `b` preserves the ideal of relations `V.relationIdeal` of `Sym V`
(`Module.Basis.image_polynomialProjHomeomorph_zeroLocus_eq_iff_comap_relationIdeal_eq`). Since the
setwise stabilizer of a closed subset of projective space is cut out in `GLₙ` by its equations of
any sufficiently large degree, it follows that in all large degrees `d` the rational points of the
closed subgroup of `GLₙ` stabilizing the degree-`d` equations of `Z`
(`Module.Basis.relationStabilizerHopfIdeal`, an instance of `Set.vanishingFormsStabilizerHopfIdeal`)
are exactly the matrices of the linear automorphisms of `V` preserving its relations
(`Module.Basis.exists_forall_mem_quotientPointsSubgroup_relationStabilizerHopfIdeal_iff`).

For a linear system of large degree on a curve, the linear automorphisms preserving the relations
are identified with the automorphisms of the function field in
`TauCeti.FieldTheory.FunctionField.Automorphism.ProjectiveStabilizer`.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, second lemma.
-/

public section

open AlgebraicGeometry MvPolynomial Matrix.GeneralLinearGroup TauCeti.GeneralLinear

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Module.Basis

section CommRing

variable {k F : Type*} [CommRing k] [CommSemiring F] [Algebra k F] {V : Submodule k F}

/-- **The setwise stabilizer of the projective closure of a linear system.** For a basis `b` of a
submodule `V` of a domain, an invertible matrix `g` maps the zero locus of the homogeneous
relations of `b` onto itself exactly when the endomorphism of `V` with matrix `g` in the basis `b`
preserves the ideal of relations of `V`. -/
theorem image_polynomialProjHomeomorph_zeroLocus_eq_iff_comap_relationIdeal_eq
    [NoZeroDivisors F] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k V)
    (g : GL ι k) :
    polynomialProjHomeomorph g '' ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ι k)
        (TauCeti.MvPolynomial.homogeneousRelations k (fun i ↦ (b i : F))) =
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ι k)
        (TauCeti.MvPolynomial.homogeneousRelations k (fun i ↦ (b i : F))) ↔
      V.relationIdeal.comap (SymmetricAlgebra.map k (Matrix.toLin b b (g : Matrix ι ι k))) =
        V.relationIdeal := by
  by_cases hV : V = ⊥
  · have : Subsingleton V := Submodule.subsingleton_iff_eq_bot.mpr hV
    have hg : g = 1 := Units.ext <| (Matrix.toLin b b).injective (Subsingleton.elim _ _)
    subst g
    rw [Units.val_one, Matrix.toLin_one, SymmetricAlgebra.map_id]
    simp
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  have : Nontrivial F := Function.Injective.nontrivial V.subtype_injective
  have : Nontrivial k := Module.nontrivial k V
  obtain ⟨i⟩ := b.index_nonempty
  have hv : (fun i ↦ (b i : F)) ≠ 0 := fun h ↦
    b.ne_zero i (Subtype.ext (by simpa using congrFun h i))
  -- the zero locus of the relations is the closure of the projective point of `b`
  have hZ : ProjectiveSpectrum.zeroLocus (homogeneousSubmodule ι k)
      (TauCeti.MvPolynomial.homogeneousRelations k (fun i ↦ (b i : F))) =
        closure {TauCeti.MvPolynomial.projectivePoint k _ hv} := by
    rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      ProjectiveSpectrum.vanishingIdeal_singleton,
      TauCeti.MvPolynomial.projectivePoint_asHomogeneousIdeal]
  -- `Proj` is a scheme, so its points are determined by their closures
  have : T0Space (ProjectiveSpectrum (homogeneousSubmodule ι k)) :=
    inferInstanceAs (T0Space (Proj (homogeneousSubmodule ι k)))
  rw [hZ, (polynomialProjHomeomorph g).image_closure, Set.image_singleton,
    ← inseparable_iff_closure_eq, inseparable_iff_eq, polynomialProjHomeomorph_eq_self_iff,
    TauCeti.MvPolynomial.projectivePoint_asHomogeneousIdeal,
    ← V.comap_equivMvPolynomial_homogeneousRelations b]
  -- in the coordinates of `b`, `Sym` of the endomorphism is the substitution by `g`
  simp only [Ideal.ext_iff, Ideal.mem_comap, RingHom.coe_coe,
    SymmetricAlgebra.equivMvPolynomial_map_eq_polynomialAction_toMatrix b b,
    LinearMap.toMatrix_toLin]
  exact (SymmetricAlgebra.equivMvPolynomial b).surjective.forall

end CommRing

section Field

variable {k F : Type*} [Field k] [CommSemiring F] [Algebra k F] {V : Submodule k F}

/-- The Hopf ideal of the **stabilizer of the projective closure of a linear system** in degree
`d`: for a basis `b` of a subspace `V`, it cuts out the closed subgroup of `GLₙ` stabilizing the
forms of degree `d` that vanish on the zero locus of the homogeneous relations of `b`. When `V`
is a subspace of a domain, in large degree its rational points are the matrices of the
linear automorphisms of `V` preserving the ideal of relations of `V`
(`Module.Basis.exists_forall_mem_quotientPointsSubgroup_relationStabilizerHopfIdeal_iff`). -/
noncomputable def relationStabilizerHopfIdeal {n : ℕ} (b : Basis (Fin n) k V) (d : ℕ) :
    TauCeti.HopfIdeal k (coordinateHopfAlgebra k n) :=
  Set.vanishingFormsStabilizerHopfIdeal
    (ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) k)
      (TauCeti.MvPolynomial.homogeneousRelations k (fun i ↦ (b i : F)))) d

/-- The stabilizer Hopf ideal of a linear system is the stabilizer Hopf ideal of the degree-`d`
equations of the zero locus of the homogeneous relations of its basis. -/
theorem relationStabilizerHopfIdeal_def {n : ℕ} (b : Basis (Fin n) k V) (d : ℕ) :
    b.relationStabilizerHopfIdeal d =
      Set.vanishingFormsStabilizerHopfIdeal
        (ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) k)
          (TauCeti.MvPolynomial.homogeneousRelations k (fun i ↦ (b i : F)))) d := (rfl)

/-- **The stabilizer of the projective closure of a linear system is algebraic.** For a basis `b`
of a subspace `V` of a domain, in every sufficiently large degree `d` the rational points
of the closed subgroup of `GLₙ` cut out by `b.relationStabilizerHopfIdeal d` are exactly the
points whose matrix in the basis `b` is an endomorphism of `V` preserving the ideal of relations
of `V`. -/
theorem exists_forall_mem_quotientPointsSubgroup_relationStabilizerHopfIdeal_iff
    [NoZeroDivisors F] {n : ℕ} (b : Basis (Fin n) k V) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ g : WithConv (coordinateHopfAlgebra k n →ₐ[k] k),
      g ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k n)
          (b.relationStabilizerHopfIdeal d) (CommAlgCat.of k k) ↔
        V.relationIdeal.comap (SymmetricAlgebra.map k
            (Matrix.toLin b b (pointToGeneralLinear n g : Matrix (Fin n) (Fin n) k))) =
          V.relationIdeal := by
  obtain ⟨N, hN⟩ :=
    IsClosed.exists_forall_mem_quotientPointsSubgroup_vanishingFormsStabilizerHopfIdeal_iff
      (ProjectiveSpectrum.isClosed_zeroLocus (homogeneousSubmodule (Fin n) k)
        (TauCeti.MvPolynomial.homogeneousRelations k (fun i ↦ (b i : F))))
  exact ⟨N, fun d hd g ↦ (hN d hd g).trans
    (b.image_polynomialProjHomeomorph_zeroLocus_eq_iff_comap_relationIdeal_eq _)⟩

end Field

end Module.Basis
