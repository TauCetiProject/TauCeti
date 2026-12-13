/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange

/-!
# Coefficient extension of the matrix Lie algebra of a closed subgroup of `GLₙ`

Let `H` be a closed subgroup of `GLₙ` over a commutative ring `R`, cut out by a Hopf ideal `I` of
the coordinate Hopf algebra. For a commutative `R`-algebra `A`, the `A`-valued tangent vectors of
`H` at the identity form a Lie subalgebra `Lie(H)(A)` of `𝔤𝔩ₙ(A)`, the image of
`I.lieSubalgebra (B := A)` under `TauCeti.GeneralLinear.tangentLieEquivMatrix`. This file
describes how `Lie(H)(A)` varies with `A`.

It is functorial in `A`: a homomorphism of `R`-algebras, applied entrywise, carries `Lie(H)(A)`
into `Lie(H)(B)`. It is the Lie algebra of the scalar extension of `H` to `A`, the closed subgroup
of `GLₙ/A` cut out by the scalar extension of `I` read in `O(GLₙ/A)`. When the cotangent space of
`H` is finite projective, in particular over a field, it is the `A`-span of the Lie algebra of
`H`.

## Main declarations

* `TauCeti.GeneralLinear.mapMatrix_mem_map_lieSubalgebra`: entrywise maps of value algebras
  preserve coefficient-valued tangent vectors of a closed subgroup.
* `TauCeti.GeneralLinear.tangentCoefficientLieEquiv_mem_lieSubalgebra_map_baseChangeHopfIdeal_iff`
  and `TauCeti.GeneralLinear.map_tangentLieEquivMatrix_lieSubalgebra_map_baseChangeHopfIdeal`: the
  Lie algebra of the scalar extension is the Lie algebra of coefficient-valued tangent vectors,
  as tangent vectors and as matrices.
* `TauCeti.GeneralLinear.toSubmodule_map_tangentLieEquivMatrix_lieSubalgebra_eq_span`: when the
  cotangent space of `H` is finite projective, `Lie(H)(A)` is the `A`-span of the Lie algebra of
  `H`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.a.
-/

public section

namespace TauCeti.GeneralLinear

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

section CoefficientMap

variable {R : Type u} [CommRing R] (n : ℕ) (I : HopfIdeal R (coordinateHopfAlgebra R n))
  {A : Type v} [CommRing A] [Algebra R A] {B : Type w} [CommRing B] [Algebra R B]

/-- **Coefficient-valued tangent vectors of a closed subgroup of `GLₙ` are functorial in the
value algebra.** A homomorphism of `R`-algebras `A → B`, applied entrywise, carries the matrices
of the `A`-valued tangent vectors of the subgroup cut out by `I` to matrices of `B`-valued
tangent vectors. -/
theorem mapMatrix_mem_map_lieSubalgebra (φ : A →ₐ[R] B) {X : Matrix (Fin n) (Fin n) A}
    (hX : X ∈ (I.lieSubalgebra (B := A)).map
      (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom) :
    (φ : A →+* B).mapMatrix X ∈ (I.lieSubalgebra (B := B)).map
      (tangentLieEquivMatrix (R := R) (B := B) n).toLieHom := by
  obtain ⟨d, hd, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hX
  refine (LieSubalgebra.mem_map _ _ _).mpr
    ⟨Derivation.mapValue φ d, I.mapValue_mem_lieSubalgebra φ hd, ?_⟩
  simp only [LieEquiv.coe_toLieHom, tangentLieEquivMatrix_apply, tangentMatrix_mapValue,
    RingHom.mapMatrix_apply, RingHom.coe_coe]

end CoefficientMap

section ScalarExtension

variable {k : Type u} [CommRing k] {A : Type max u v} [CommRing A] [Algebra k A]
variable (n : ℕ) (I : HopfIdeal k (coordinateHopfAlgebra k n))

/-- **The Lie algebra of the scalar extension of a closed subgroup of `GLₙ`.** Under the
matrix-preserving comparison `tangentCoefficientLieEquiv`, the Lie algebra of the scalar extension
of `I` to `A`, read in `O(GLₙ/A)`, corresponds to the `A`-valued tangent vectors of `GLₙ/k`
vanishing on `I`. -/
theorem tangentCoefficientLieEquiv_mem_lieSubalgebra_map_baseChangeHopfIdeal_iff
    (d : Derivation k (coordinateHopfAlgebra k n)
      (Bialgebra.CounitAlgebra k (coordinateHopfAlgebra k n) A)) :
    tangentCoefficientLieEquiv k A n d ∈
        ((CommHopfAlgCat.baseChangeHopfIdeal (K := A) I).map
          (coordinateHopfAlgebraBaseChangeIso k A n).hom.hom).lieSubalgebra (B := A) ↔
      d ∈ I.lieSubalgebra (B := A) := by
  rw [HopfIdeal.lieSubalgebra_map, LieSubalgebra.mem_comap, derivationCompLieHom_apply,
    derivationComp_tangentCoefficientLieEquiv,
    CommHopfAlgCat.tangentBaseChangeLieEquiv_mem_lieSubalgebra_baseChangeHopfIdeal_iff]

/-- **The scalar extension of a closed subgroup of `GLₙ` has the same matrix Lie algebra.** The
Lie algebra of the scalar extension of `I` to `A` and the `A`-valued tangent vectors of the
subgroup cut out by `I` are the same Lie subalgebra of `𝔤𝔩ₙ(A)`. -/
theorem map_tangentLieEquivMatrix_lieSubalgebra_map_baseChangeHopfIdeal :
    (((CommHopfAlgCat.baseChangeHopfIdeal (K := A) I).map
        (coordinateHopfAlgebraBaseChangeIso k A n).hom.hom).lieSubalgebra (B := A)).map
        (tangentLieEquivMatrix (R := A) (B := A) n).toLieHom =
      (I.lieSubalgebra (B := A)).map (tangentLieEquivMatrix (R := k) (B := A) n).toLieHom := by
  ext X
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, tangentLieEquivMatrix_apply]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨(tangentCoefficientLieEquiv k A n).symm d, ?_,
      tangentMatrix_tangentCoefficientLieEquiv_symm k A n d⟩
    rwa [← tangentCoefficientLieEquiv_mem_lieSubalgebra_map_baseChangeHopfIdeal_iff,
      LieEquiv.apply_symm_apply]
  · rintro ⟨d, hd, rfl⟩
    exact ⟨tangentCoefficientLieEquiv k A n d,
      (tangentCoefficientLieEquiv_mem_lieSubalgebra_map_baseChangeHopfIdeal_iff n I d).mpr hd,
      tangentMatrix_tangentCoefficientLieEquiv k A n d⟩

end ScalarExtension

section Span

variable {R : Type u} [CommRing R] (n : ℕ) (I : HopfIdeal R (coordinateHopfAlgebra R n))

/-- **The `A`-valued tangent vectors of a closed subgroup of `GLₙ` are the scalar extension of
its Lie algebra.** If the cotangent space of the subgroup cut out by `I` is finite projective, as
it is over a field, then the matrices of its `A`-valued tangent vectors are the `A`-span of the
matrices in its Lie algebra, with entries mapped along `R → A`. -/
theorem toSubmodule_map_tangentLieEquivMatrix_lieSubalgebra_eq_span
    (A : Type w) [CommRing A] [Algebra R A]
    [Module.Finite R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n ⧸ I.toIdeal))]
    [Module.Projective R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n ⧸ I.toIdeal))] :
    ((I.lieSubalgebra (B := A)).map
        (tangentLieEquivMatrix (R := R) (B := A) n).toLieHom).toSubmodule =
      Submodule.span A ((algebraMap R A).mapMatrix ''
        ((I.lieSubalgebra (B := R)).map (tangentLieEquivMatrix (R := R) (B := R) n).toLieHom :
          Set (Matrix (Fin n) (Fin n) R))) := by
  -- The matrix of a coefficient extension is the entrywise image of the matrix.
  have hmap (d : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) R)) :
      tangentMatrix n (Derivation.mapValue (Algebra.ofId R A) d) =
        (algebraMap R A).mapMatrix (tangentMatrix n d) := by
    rw [tangentMatrix_mapValue, RingHom.mapMatrix_apply]
    exact congrArg (tangentMatrix n d).map (funext (Algebra.ofId_apply A))
  -- So the generators are the matrices of the coefficient extensions of the Lie algebra.
  have hgen : (algebraMap R A).mapMatrix ''
        ((I.lieSubalgebra (B := R)).map (tangentLieEquivMatrix (R := R) (B := R) n).toLieHom :
          Set (Matrix (Fin n) (Fin n) R)) =
      tangentMatrix (R := R) (B := A) n '' (Derivation.mapValue (Algebra.ofId R A) ''
        (I.lieSubalgebra (B := R) : Set (Derivation R (coordinateHopfAlgebra R n)
          (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) R)))) := by
    ext X
    simp only [Set.mem_image, SetLike.mem_coe, LieSubalgebra.mem_map, LieEquiv.coe_toLieHom,
      tangentLieEquivMatrix_apply, exists_exists_and_eq_and, hmap]
  rw [hgen, ← Submodule.map_span, ← I.toSubmodule_lieSubalgebra_eq_span_mapValue]
  ext X
  simp only [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map, Submodule.mem_map,
    LieEquiv.coe_toLieHom, tangentLieEquivMatrix_apply]

end Span

end TauCeti.GeneralLinear
