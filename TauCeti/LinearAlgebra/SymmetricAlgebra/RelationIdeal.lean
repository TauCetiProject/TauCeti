/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Grading
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Relations
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear

/-!
# The ideal of relations of a linear system

Let `F` be a `k`-algebra and `V` a `k`-submodule of `F`. The ideal of relations
`V.relationIdeal` of the symmetric algebra `Sym V` is the largest homogeneous ideal contained in
the kernel of the evaluation `Sym V → F` induced by the inclusion of `V`, built with
`Ideal.homogeneousCore` as `TauCeti.MvPolynomial.homogeneousRelations` is for polynomial rings.
A form of degree `n` lies in it exactly when its value in `F` vanishes
(`Submodule.mem_relationIdeal_iff_of_mem_homogeneousSubmodule`), so the ideal of relations
consists of the elements of `Sym V` whose homogeneous components all vanish in `F`
(`Submodule.mem_relationIdeal_iff`); it is spanned by the forms in the elements of `V` that vanish
in `F`.

Geometrically, let `F` be the function field of a variety over a field `k` and `V` a nonzero
finite-dimensional linear system. Then `V` defines a rational map from the variety to
`Proj (Sym V)`, the projective space of lines in the dual `V*`, sending a point `x` to the line
of the functional `s ↦ s(x)`. For a basis `s₀, …, sₙ` of `V`, the forms of `V.relationIdeal`
are the `P` with `P(s₀, …, sₙ) = 0`, and they make up the homogeneous ideal of the closure of the
image of this rational map; the ideal does not distinguish the image from its closure.

A linear automorphism `g` of `V` induces the graded automorphism `Sym g` of `Sym V`, and hence a
projective transformation of `Proj (Sym V)`. This is the dual action of `g` on lines of `V*`; it
has the same kernel, the nonzero scalars, as the action of `g` on lines of `V`. That the
transformation preserves the closure of the image is expressed by `Sym g` carrying
`V.relationIdeal` onto itself. When `F` is a field, this
holds for the twisted field automorphisms `s ↦ c σ(s)`, `c ≠ 0`
(`Submodule.comap_symmetricAlgebraMap_relationIdeal_eq_of_forall_eq_mul`). The converse, for
generating `V`, is in `TauCeti.FieldTheory.IntermediateField.Adjoin.RelationIdeal`.

## Main declarations

* `Submodule.relationIdeal`: the ideal of relations of `V` in `Sym V`.
* `Submodule.isHomogeneous_relationIdeal`: the ideal of relations is homogeneous.
* `Submodule.mem_relationIdeal_iff_of_mem_homogeneousSubmodule`: a form of degree `n` is a
  relation exactly when its value vanishes.
* `Submodule.mem_relationIdeal_iff`: an element is a relation exactly when the values of all its
  homogeneous components vanish.
* `Submodule.comap_equivMvPolynomial_homogeneousRelations`: in the polynomial coordinates of a
  basis, the ideal of relations is the ideal of homogeneous relations of the basis vectors.
* `Submodule.comap_symmetricAlgebraMap_relationIdeal_eq_of_forall_eq_mul`: twisted field
  automorphisms preserve the relations.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section I.2, for the homogeneous
  ideal of a projective variety.
-/

public section

namespace Submodule

open TauCeti.SymmetricAlgebra

attribute [local instance] MvPolynomial.gradedAlgebra

section CommSemiring

variable {k F : Type*} [CommSemiring k] [CommSemiring F] [Algebra k F] (V : Submodule k F)

/-- The **ideal of relations** of a submodule `V` of `F`: the largest homogeneous ideal of
`Sym V` contained in the kernel of the evaluation `Sym V → F` induced by the inclusion of `V`.
It consists of the elements whose homogeneous components all vanish in `F`
(`mem_relationIdeal_iff`), so it is spanned by the forms whose values in `F` vanish
(`mem_relationIdeal_iff_of_mem_homogeneousSubmodule`). When `F` is the function field of a variety
and `V` is a nonzero finite-dimensional linear system, it is the homogeneous ideal of the closure
of the image of the rational map to `Proj (Sym V)`. -/
noncomputable def relationIdeal : Ideal (SymmetricAlgebra k V) :=
  (Ideal.homogeneousCore (homogeneousSubmodule k V)
    (RingHom.ker (SymmetricAlgebra.lift V.subtype : SymmetricAlgebra k V →+* F))).toIdeal

/-- The ideal of relations is the homogeneous core of the kernel of the evaluation
`Sym V → F`. -/
theorem relationIdeal_def :
    V.relationIdeal = (Ideal.homogeneousCore (homogeneousSubmodule k V)
      (RingHom.ker (SymmetricAlgebra.lift V.subtype : SymmetricAlgebra k V →+* F))).toIdeal :=
  (rfl)

/-- The ideal of relations is homogeneous: the homogeneous components of a relation are
relations. -/
theorem isHomogeneous_relationIdeal :
    Ideal.IsHomogeneous (homogeneousSubmodule k V) V.relationIdeal :=
  HomogeneousIdeal.isHomogeneous _

/-- A form of degree `n` is a relation of `V` exactly when its value in `F` vanishes. -/
theorem mem_relationIdeal_iff_of_mem_homogeneousSubmodule {n : ℕ} {a : SymmetricAlgebra k V}
    (ha : a ∈ homogeneousSubmodule k V n) :
    a ∈ V.relationIdeal ↔ SymmetricAlgebra.lift V.subtype a = 0 :=
  ⟨fun h ↦ Ideal.toIdeal_homogeneousCore_le _ _ h,
    fun h ↦ Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n, ha⟩ h⟩

/-- An element of `Sym V` is a relation of `V` exactly when the values in `F` of all its
homogeneous components vanish. -/
theorem mem_relationIdeal_iff (a : SymmetricAlgebra k V) :
    a ∈ V.relationIdeal ↔
      ∀ n : ℕ, SymmetricAlgebra.lift V.subtype (DirectSum.decompose (homogeneousSubmodule k V) a n
        : SymmetricAlgebra k V) = 0 := by
  rw [(isHomogeneous_relationIdeal V).mem_iff]
  exact forall_congr' fun n ↦
    mem_relationIdeal_iff_of_mem_homogeneousSubmodule V (SetLike.coe_mem _)

/-- **The ideal of relations in coordinates.** In the polynomial coordinates of a basis `b` of `V`,
the ideal of relations of `V` is the ideal of homogeneous relations of the tuple `b` in `F`: a form
in the variables is a relation exactly when it vanishes at the basis vectors. -/
theorem comap_equivMvPolynomial_homogeneousRelations {ι : Type*} (b : Module.Basis ι k V) :
    (TauCeti.MvPolynomial.homogeneousRelations k (fun i ↦ (b i : F))).toIdeal.comap
        (SymmetricAlgebra.equivMvPolynomial b) = V.relationIdeal := by
  -- evaluation at the basis vectors is the evaluation `Sym V → F` in these coordinates
  have heval (a : SymmetricAlgebra k V) :
      MvPolynomial.aeval (fun i ↦ (b i : F)) (SymmetricAlgebra.equivMvPolynomial b a) =
        SymmetricAlgebra.lift V.subtype a := by
    have : (MvPolynomial.aeval fun i ↦ (b i : F)).comp
        (SymmetricAlgebra.equivMvPolynomial b).toAlgHom = SymmetricAlgebra.lift V.subtype :=
      SymmetricAlgebra.algHom_ext <| b.ext fun i ↦ by simp
    exact AlgHom.congr_fun this a
  apply le_antisymm
  · -- the polynomial relations are spanned by forms, which pull back to forms vanishing in `F`
    intro a ha
    have hle : (TauCeti.MvPolynomial.homogeneousRelations k (fun i ↦ (b i : F))).toIdeal ≤
        V.relationIdeal.comap ((SymmetricAlgebra.equivMvPolynomial b).symm :
          MvPolynomial ι k →+* SymmetricAlgebra k V) := by
      rw [TauCeti.MvPolynomial.homogeneousRelations_eq_span, Ideal.span_le]
      rintro p ⟨⟨n, hp⟩, hp0⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.coe_coe,
        mem_relationIdeal_iff_of_mem_homogeneousSubmodule V
          (SymmetricAlgebra.equivMvPolynomial_symm_mem_homogeneousSubmodule b hp), ← heval,
        AlgEquiv.apply_symm_apply, hp0]
    simpa using hle ha
  · -- the relations of `V` are spanned by forms, which map to forms vanishing at `b`
    rw [← (isHomogeneous_relationIdeal V).toIdeal_homogeneousCore_eq_self]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n, hn⟩ := a.property
    rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.coe_coe,
      ((SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff k V b n a).mpr
        hn).mem_homogeneousRelations_iff, heval]
    exact (mem_relationIdeal_iff_of_mem_homogeneousSubmodule V hn).mp ha

end CommSemiring

section Field

variable {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] (V : Submodule k F)

/-- **Twisted field automorphisms preserve the relations.** If a linear map `g` of `V` is
`s ↦ c σ(s)` for a field embedding `σ` and a nonzero `c`, then `Sym g` maps a form into the
ideal of relations exactly when the form is a relation. -/
theorem comap_symmetricAlgebraMap_relationIdeal_eq_of_forall_eq_mul (g : V →ₗ[k] V)
    (σ : F →ₐ[k] F) {c : F} (hc : c ≠ 0) (h : ∀ s : V, (g s : F) = c * σ s) :
    V.relationIdeal.comap (SymmetricAlgebra.map k g) = V.relationIdeal := by
  -- on a form of degree `n`, `Sym g` applies `σ` to the value and multiplies it by `cⁿ`
  have hform {n : ℕ} {b : SymmetricAlgebra k V} (hb : b ∈ homogeneousSubmodule k V n) :
      SymmetricAlgebra.lift V.subtype (SymmetricAlgebra.map k g b) =
        c ^ n * σ (SymmetricAlgebra.lift V.subtype b) :=
    AlgHom.apply_eq_pow_mul_of_forall_ι_eq (σ.comp (SymmetricAlgebra.lift V.subtype))
      ((SymmetricAlgebra.lift V.subtype).comp (SymmetricAlgebra.map k g)) c
      (fun s ↦ by simp [h]) hb
  ext a
  rw [Ideal.mem_comap, AlgHom.coe_toRingHom, mem_relationIdeal_iff, mem_relationIdeal_iff]
  refine forall_congr' fun n ↦ ?_
  -- `Sym g` commutes with taking the degree `n` component
  rw [← SymmetricAlgebra.map_decompose, hform (SetLike.coe_mem _)]
  simp [hc, map_eq_zero_iff σ (RingHom.injective (σ : F →+* F))]

end Field

end Submodule
