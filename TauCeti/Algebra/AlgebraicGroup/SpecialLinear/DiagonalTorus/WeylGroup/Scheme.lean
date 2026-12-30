/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.FormalCharacter
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.WeylGroup.Basic

/-!
# The scheme-theoretic Weyl group of the diagonal torus of `SL_{r+1}`

Let `T ⊆ SL_{r+1}` be the diagonal torus over a commutative ring `R`, with character group
`X = ℤ^r` in fundamental-weight coordinates (written `Multiplicative (ULift (Fin r) →₀ ℤ)`). Its
Weyl group `BialgHom.weylGroup` consists of the automorphisms of `X` induced by inverse
conjugation by rational points normalizing the closed subgroup scheme `T`.

Conjugation by a determinant-one monomial matrix
`Matrix.GeneralLinearGroup.diagonal d * permutationGL σ` permutes the
diagonal entries of the generic point of `T`, which are the characters of the standard weights
`ε₀, …, ε_r`. So it normalizes `T` scheme-theoretically and acts on `X` as the Weyl element of the
diagonal root datum attached to `σ` (`TauCeti.SpecialLinear.diagonalPermCharacterAut`), which
sends `ε_k` to `ε_{σ k}`. If `R` has connected spectrum, for example if `R` is a domain, these are
the only elements of the Weyl group. Indeed, a character automorphism is determined by its values
on the standard weights, which can be compared after reducing coefficients modulo a maximal ideal
`m`. If the inverse conjugate of the generic diagonal matrix over `(R / m)[X]` is again diagonal,
then, since its entries are distinct, the conjugating matrix is monomial, and its permutation part
determines the character automorphism, because the standard weights span `X`.

Hence, over every ring `R` with connected spectrum, the scheme-theoretic Weyl group of `T` is the
Weyl group of the diagonal root datum of `SL_{r+1}`, compatibly with the two actions on the
character lattice. Since `T` is its own scheme-theoretic centralizer, this group is the quotient
`N(R) / T(R)` of the rational points of the scheme normalizer by the rational points of the torus,
which is thereby the Weyl group of the root datum; it has `(r + 1)!` elements. No separation
hypothesis on the rational points of the torus is needed: for `SL₂` over the fields with two and
three elements the rational diagonal matrices are central, so that the normalizer of the group
`T(R)` is the whole group, while `N(R) / T(R)` has two elements.

Consequently the formal character of every finite-dimensional rational representation of
`SL_{r+1}` over a field, restricted to the diagonal torus, is invariant under the Weyl group.

## Main results

* `TauCeti.SpecialLinear.diagonalTorusCoordinateMap_comp_pointConjugationAlgHom_of_toGL_eq`:
  inverse conjugation by a determinant-one monomial matrix restricts to the diagonal torus as
  the coordinate map of the Weyl element of its permutation.
* `TauCeti.SpecialLinear.mem_normalizerPoints_diagonalTorusCoordinateMap_of_toGL_eq` and
  `TauCeti.SpecialLinear.normalizerCharacterHom_diagonalTorusCoordinateMap_of_toGL_eq`:
  determinant-one monomial matrices are rational points of the scheme normalizer of the diagonal
  torus, and act on its characters through their permutation.
* `TauCeti.SpecialLinear.mem_weylGroup_diagonalTorusCoordinateMap_iff`: over a ring with
  connected spectrum, the Weyl group of the diagonal torus consists exactly of the automorphisms
  attached to permutations.
* `TauCeti.SpecialLinear.permMulEquivDiagonalTorusWeylGroup`: over a ring with connected spectrum,
  the Weyl group of the diagonal torus is isomorphic to the symmetric group on the coordinate lines.
* `TauCeti.SpecialLinear.diagonalTorusWeylGroupMulEquivWeylGroup`: over a ring with connected
  spectrum, the equivalence from the scheme-theoretic Weyl group of the diagonal torus to the Weyl
  group of `TauCeti.SpecialLinear.diagonalRootDatum`, with
  `TauCeti.SpecialLinear.diagonalTorusWeylGroupMulEquivWeylGroup_smul`, the compatibility of the two
  actions on the character lattice.
* `TauCeti.SpecialLinear.diagonalNormalizerPointsQuotientMulEquivWeylGroup`: over a ring with
  connected spectrum, the equivalence from the quotient `N(R) / T(R)` of rational points to the Weyl
  group of `TauCeti.SpecialLinear.diagonalRootDatum`.
* `TauCeti.SpecialLinear.diagonalNormalizerPointsQuotientMulEquivWeylGroup_mk_smul`: the class of
  a normalizing point acts on characters through inverse conjugation.
* `TauCeti.SpecialLinear.diagonalNormalizerPointsQuotientMulEquivWeylGroup_mk_of_toGL_eq` and
  `TauCeti.SpecialLinear.diagonalNormalizerPointsQuotientMulEquivWeylGroup_mk_of_toGL_eq_swap`:
  the class of a monomial matrix is the Weyl element of its permutation, and root reflections
  are the classes of the monomial matrices over transpositions.
* `TauCeti.SpecialLinear.natCard_diagonalNormalizerPointsQuotient`: the quotient `N(R) / T(R)`
  has `(r + 1)!` elements.
* `TauCeti.SpecialLinear.mapDomain_diagonalPermCharacterAut_formalCharacter`: the formal character
  of a finite-dimensional rational representation of `SL_{r+1}` is Weyl invariant.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 21.2 and §21.1.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §§16.1 and 26.3.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §1.4.
* The file follows the general-linear case in
  `TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.WeylGroup` and
  `TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.WeylGroup`.
-/

public section

open WithConv

namespace TauCeti.SpecialLinear

open SplitTorus

universe u v w

variable {r : ℕ} {R : Type u} [CommRing R]

/-! ### The generic point of the diagonal torus -/

/-- The diagonal entries of the matrix of a point `f` of the diagonal torus: the values of `f` on
the characters of the standard weights. -/
private noncomputable def weightValue {A : Type w} [CommRing A] [Algebra R A]
    (f : MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A) (k : Fin (r + 1)) :
    Aˣ :=
  DiagonalizableGroup.charOfPoint f (weightCharacter (diagonalTorusWeight.{u} r k))

private theorem coe_weightValue {A : Type w} [CommRing A] [Algebra R A]
    (f : MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A) (k : Fin (r + 1)) :
    (weightValue f k : A) =
      f (MonoidAlgebra.single (weightCharacter (diagonalTorusWeight.{u} r k)) 1) :=
  (rfl)

/-- Over a nontrivial ring the characters of the standard weights are distinct units of the
coordinate ring of the diagonal torus. -/
private theorem weightValue_id_injective [Nontrivial R] :
    Function.Injective (weightValue (r := r)
      (AlgHom.id R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))) := by
  intro i j hij
  have hc := congrArg Units.val hij
  rw [coe_weightValue, coe_weightValue, AlgHom.id_apply, AlgHom.id_apply] at hc
  exact diagonalTorusWeight_injective r
    (weightCharacter_injective (MonoidAlgebra.single_left_injective (R := R) one_ne_zero hc))

/-- The matrix of a point of the diagonal torus is the diagonal matrix of its values on the
characters of the standard weights. This restates
`toGL_pointsMulEquiv_mapPointsFunctor_diagonalTorusCoordinateMap` for a bare algebra map. -/
private theorem toGL_pointsMulEquiv_toConv_comp_diagonalTorusCoordinateMap
    {A : Type w} [CommRing A] [Algebra R A]
    (f : MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A) :
    Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := A) (r + 1)
        (toConv (f.comp (diagonalTorusCoordinateMap r R).hom.toAlgHom))) =
      Matrix.GeneralLinearGroup.diagonal (weightValue f) := by
  have h := toGL_pointsMulEquiv_mapPointsFunctor_diagonalTorusCoordinateMap r R A (toConv f)
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ofConv_toConv] at h
  rw [h]
  exact congrArg Matrix.GeneralLinearGroup.diagonal
    (funext fun k ↦ (charOfPoint_weightCharacter (toConv f) _).symm)

/-- Inverse conjugation by a rational point `g`, evaluated at the generic point of the diagonal
torus, is the generic diagonal matrix conjugated by the inverse of the matrix of `g`. -/
private theorem toGL_pointsMulEquiv_toConv_diagonalTorusCoordinateMap_comp_pointConjugationAlgHom
    (g : WithConv (coordinateHopfAlgebra R (r + 1) →ₐ[R] R)) :
    Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R)
        (A := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) (r + 1)
        (toConv ((diagonalTorusCoordinateMap r R).hom.toAlgHom.comp
          (HopfAlgebra.pointConjugationAlgHom g⁻¹)))) =
      (Matrix.GeneralLinearGroup.map
          (algebraMap R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))
          (Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := R) (r + 1) g)))⁻¹ *
        Matrix.GeneralLinearGroup.diagonal (weightValue (AlgHom.id R _)) *
        Matrix.GeneralLinearGroup.map
          (algebraMap R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))
          (Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := R) (r + 1) g)) := by
  have hg : g⁻¹ = (pointsMulEquiv (R := R) (A := R) (r + 1)).symm
      (pointsMulEquiv (R := R) (A := R) (r + 1) g)⁻¹ := by
    rw [← map_inv, MulEquiv.symm_apply_apply]
  rw [hg, pointsMulEquiv_comp_pointConjugationAlgHom_symm,
    ← toGL_pointsMulEquiv_toConv_comp_diagonalTorusCoordinateMap, AlgHom.id_comp,
    toGL_pointsMulEquiv R (r + 1) (toConv (diagonalTorusCoordinateMap r R).hom.toAlgHom),
    ofConv_toConv]

/-! ### Monomial matrices normalize the diagonal torus -/

/-- **Inverse conjugation by a determinant-one monomial matrix restricts to the diagonal torus
through its permutation.** If the matrix of a rational point `g` of `SL_{r+1}` is the product of
a diagonal matrix and the permutation matrix of `σ`, then `g` satisfies the normalization
equation, over every commutative ring, for the character automorphism attached to `σ`. -/
theorem diagonalTorusCoordinateMap_comp_pointConjugationAlgHom_of_toGL_eq
    (g : WithConv (coordinateHopfAlgebra R (r + 1) →ₐ[R] R)) (d : Fin (r + 1) → Rˣ)
    (σ : Equiv.Perm (Fin (r + 1)))
    (hg : Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := R) (r + 1) g) =
      Matrix.GeneralLinearGroup.diagonal d * permutationGL σ) :
    (diagonalTorusCoordinateMap r R).hom.toAlgHom.comp
        (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R (diagonalPermCharacterAut.{u} r σ)).toAlgHom.comp
        (diagonalTorusCoordinateMap r R).hom.toAlgHom := by
  apply toConv_injective
  apply (pointsMulEquiv (R := R)
    (A := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) (r + 1)).injective
  apply Matrix.SpecialLinearGroup.toGL_injective
  -- Evaluate both coordinate maps at the generic point of the diagonal torus.
  rw [toGL_pointsMulEquiv_toConv_diagonalTorusCoordinateMap_comp_pointConjugationAlgHom,
    toGL_pointsMulEquiv_toConv_comp_diagonalTorusCoordinateMap, hg, map_mul, map_diagGL,
    map_permutationGL]
  -- The remaining matrix identity is conjugation of a diagonal matrix by a monomial matrix.
  rw [← eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    diagGL_mul_permutationGL_mul_diagGL_mul_inv]
  refine congrArg Matrix.GeneralLinearGroup.diagonal (funext fun i ↦ Units.ext ?_)
  rw [coe_weightValue, coe_weightValue, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
    MonoidAlgebra.domCongr_single, diagonalPermCharacterAut_weightCharacter,
    Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- **Determinant-one monomial matrices normalize the diagonal torus of `SL_{r+1}`
scheme-theoretically**: over every commutative ring, a rational point whose matrix is the
product of a diagonal matrix and a permutation matrix lies in the rational normalizer of the
closed subgroup scheme of diagonal matrices. -/
theorem mem_normalizerPoints_diagonalTorusCoordinateMap_of_toGL_eq
    (g : WithConv (coordinateHopfAlgebra R (r + 1) →ₐ[R] R)) (d : Fin (r + 1) → Rˣ)
    (σ : Equiv.Perm (Fin (r + 1)))
    (hg : Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := R) (r + 1) g) =
      Matrix.GeneralLinearGroup.diagonal d * permutationGL σ) :
    g ∈ BialgHom.normalizerPoints (diagonalTorusCoordinateMap r R).hom
      (diagonalTorusCoordinateMap_surjective r R) :=
  BialgHom.mem_normalizerPoints_of_comp_eq _ _ _ _
    (diagonalTorusCoordinateMap_comp_pointConjugationAlgHom_of_toGL_eq g d σ hg)

section WeylGroup

variable [ConnectedSpace (PrimeSpectrum R)]

/-- A normalizing rational point whose matrix is the product of a diagonal matrix and the
permutation matrix of `σ` acts on the characters of the diagonal torus of `SL_{r+1}` by the
character automorphism attached to `σ`. -/
theorem normalizerCharacterHom_diagonalTorusCoordinateMap_of_toGL_eq
    (g : BialgHom.normalizerPoints (diagonalTorusCoordinateMap r R).hom
      (diagonalTorusCoordinateMap_surjective r R)) (d : Fin (r + 1) → Rˣ)
    (σ : Equiv.Perm (Fin (r + 1)))
    (hg : Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := R) (r + 1)
        (g : WithConv (coordinateHopfAlgebra R (r + 1) →ₐ[R] R))) =
      Matrix.GeneralLinearGroup.diagonal d * permutationGL σ) :
    BialgHom.normalizerCharacterHom (diagonalTorusCoordinateMap r R).hom
        (diagonalTorusCoordinateMap_surjective r R) g =
      diagonalPermCharacterAut.{u} r σ :=
  (BialgHom.normalizerCharacterHom_unique _ _ g _
    (diagonalTorusCoordinateMap_comp_pointConjugationAlgHom_of_toGL_eq _ d σ hg)).symm

/-- **Coordinate permutations lie in the Weyl group of the diagonal torus of `SL_{r+1}`**: a
determinant-one monomial matrix with permutation part `σ` normalizes the diagonal torus
scheme-theoretically and acts on its characters by the automorphism attached to `σ`. -/
theorem diagonalPermCharacterAut_mem_weylGroup (σ : Equiv.Perm (Fin (r + 1))) :
    diagonalPermCharacterAut.{u} r σ ∈
      BialgHom.weylGroup (diagonalTorusCoordinateMap r R).hom
        (diagonalTorusCoordinateMap_surjective r R) := by
  obtain ⟨s, d, hs⟩ :=
    Matrix.SpecialLinearGroup.exists_toGL_eq_diagGL_mul_permutationGL (k := R) σ
  exact (BialgHom.mem_weylGroup_iff _ _).mpr
    ⟨(pointsMulEquiv (R := R) (A := R) (r + 1)).symm s,
      diagonalTorusCoordinateMap_comp_pointConjugationAlgHom_of_toGL_eq _ d σ
        (by rw [MulEquiv.apply_symm_apply, hs])⟩

/-- The character automorphisms attached to coordinate permutations, as a homomorphism from the
symmetric group on the coordinate lines into the Weyl group of the diagonal torus of
`SL_{r+1}`. -/
noncomputable def permToDiagonalTorusWeylGroup :
    Equiv.Perm (Fin (r + 1)) →* BialgHom.weylGroup (diagonalTorusCoordinateMap r R).hom
      (diagonalTorusCoordinateMap_surjective r R) :=
  (diagonalPermCharacterAut.{u} r).codRestrict _ diagonalPermCharacterAut_mem_weylGroup

/-- The Weyl element attached to `σ` is the character automorphism attached to `σ`. -/
@[simp]
theorem coe_permToDiagonalTorusWeylGroup_apply (σ : Equiv.Perm (Fin (r + 1))) :
    (permToDiagonalTorusWeylGroup (R := R) σ :
        MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) =
      diagonalPermCharacterAut.{u} r σ :=
  (rfl)

/-- The homomorphism from coordinate permutations to the Weyl group is injective. -/
theorem permToDiagonalTorusWeylGroup_injective :
    Function.Injective (permToDiagonalTorusWeylGroup (R := R) (r := r)) :=
  fun _ _ h ↦ diagonalPermCharacterAut_injective (congrArg Subtype.val h)

end WeylGroup

/-! ### The Weyl group over a base with connected spectrum -/

/-- Over a domain, an invertible matrix which conjugates the generic diagonal matrix, with the
characters of the standard weights as entries, to a diagonal matrix of characters permutes the
entries. -/
private theorem exists_perm_of_conj_diagonal_weightValue {S : Type u} [CommRing S] [IsDomain S]
    {h : GL (Fin (r + 1)) (MonoidAlgebra S (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))}
    {χ : Fin (r + 1) → Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hh : h * Matrix.GeneralLinearGroup.diagonal (weightValue (AlgHom.id S _)) * h⁻¹ =
      Matrix.GeneralLinearGroup.diagonal
        fun i ↦ DiagonalizableGroup.charOfPoint (AlgHom.id S _) (χ i)) :
    ∃ ρ : Equiv.Perm (Fin (r + 1)), ∀ i, χ i = weightCharacter (diagonalTorusWeight r (ρ i)) := by
  -- Conjugation by `h` keeps the generic diagonal matrix, whose entries are distinct, diagonal,
  -- so `h` is monomial.
  obtain ⟨d, ρ, hdρ⟩ := exists_eq_diagGL_mul_permutationGL_of_forall_ne (g := h)
    fun i j hij ↦ ⟨weightValue (AlgHom.id S _), by
      rw [hh]
      exact mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩,
      weightValue_id_injective.ne hij⟩
  -- Its diagonal factor commutes with the generic diagonal matrix; its permutation factor
  -- relabels the entries.
  have hconj : h * Matrix.GeneralLinearGroup.diagonal (weightValue (AlgHom.id S _)) * h⁻¹ =
      Matrix.GeneralLinearGroup.diagonal fun i ↦ weightValue (AlgHom.id S _) (ρ⁻¹ i) := by
    rw [hdρ, diagGL_mul_permutationGL_mul_diagGL_mul_inv]
  refine ⟨ρ⁻¹, fun i ↦ ?_⟩
  have hi := congrArg Units.val
    (congrFun (Matrix.GeneralLinearGroup.diagonal_injective (hconj.symm.trans hh)) i)
  rw [coe_weightValue, DiagonalizableGroup.charOfPoint_apply_coe, AlgHom.id_apply,
    AlgHom.id_apply] at hi
  exact (MonoidAlgebra.single_left_injective (R := S) one_ne_zero hi).symm

section ConnectedBase

variable [ConnectedSpace (PrimeSpectrum R)]

/-- Over a ring with connected spectrum, **every element of the Weyl group of the diagonal torus of
`SL_{r+1}` is attached to a coordinate permutation.** -/
theorem exists_diagonalPermCharacterAut_eq_of_mem_weylGroup
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : w ∈ BialgHom.weylGroup (diagonalTorusCoordinateMap r R).hom
      (diagonalTorusCoordinateMap_surjective r R)) :
    ∃ σ : Equiv.Perm (Fin (r + 1)), diagonalPermCharacterAut.{u} r σ = w := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff _ _).mp hw
  set h : GL (Fin (r + 1)) (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :=
    Matrix.GeneralLinearGroup.map (algebraMap R _)
      (Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := R) (r + 1) g))
  -- The normalization equation, evaluated at the generic point of the diagonal torus.
  have hpt : h⁻¹ * Matrix.GeneralLinearGroup.diagonal (weightValue (AlgHom.id R _)) * h⁻¹⁻¹ =
      Matrix.GeneralLinearGroup.diagonal (weightValue (MonoidAlgebra.domCongr R R w).toAlgHom) := by
    rw [inv_inv,
      ← toGL_pointsMulEquiv_toConv_diagonalTorusCoordinateMap_comp_pointConjugationAlgHom, hg,
      toGL_pointsMulEquiv_toConv_comp_diagonalTorusCoordinateMap]
  -- Reduce the coefficients modulo a maximal ideal, so that they lie in a domain.
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let φ : MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R]
      MonoidAlgebra (R ⧸ m) (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
    MonoidAlgebra.mapAlgHom _ (Algebra.ofId R (R ⧸ m))
  have hφ (c : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
      φ (MonoidAlgebra.single c 1) = MonoidAlgebra.single c 1 := by simp [φ]
  replace hpt := congrArg (Matrix.GeneralLinearGroup.map φ.toRingHom) hpt
  rw [map_mul, map_mul, map_inv _ h⁻¹, map_diagGL, map_diagGL] at hpt
  have h₁ (i : Fin (r + 1)) : Units.map φ.toRingHom (weightValue (AlgHom.id R _) i) =
      weightValue (AlgHom.id (R ⧸ m) _) i := Units.ext (hφ _)
  have h₂ (i : Fin (r + 1)) :
      Units.map φ.toRingHom (weightValue (MonoidAlgebra.domCongr R R w).toAlgHom i) =
        DiagonalizableGroup.charOfPoint (AlgHom.id (R ⧸ m) _)
          (w (weightCharacter (diagonalTorusWeight.{u} r i))) := by
    refine Units.ext ((congrArg φ ?_).trans (hφ _))
    rw [coe_weightValue, AlgEquiv.coe_toAlgHom, MonoidAlgebra.domCongr_single]
  obtain ⟨ρ, hρ⟩ := exists_perm_of_conj_diagonal_weightValue <|
    (congrArg (_ * Matrix.GeneralLinearGroup.diagonal · * _) (funext h₁)).symm.trans <|
      hpt.trans (congrArg Matrix.GeneralLinearGroup.diagonal (funext h₂))
  -- The characters of the standard weights generate the character lattice.
  refine ⟨ρ, MulEquiv.toMonoidHom_injective <| MonoidHom.eq_of_eqOn_dense
    ((closure_range_weightCharacter_eq_top_iff _).mpr (span_range_diagonalTorusWeight_eq_top r))
    ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (diagonalPermCharacterAut_weightCharacter ρ k).trans (hρ k).symm

/-- Over a ring with connected spectrum, **the Weyl group of the diagonal torus of `SL_{r+1}`
consists exactly of the character automorphisms attached to coordinate permutations.** -/
theorem mem_weylGroup_diagonalTorusCoordinateMap_iff
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))} :
    w ∈ BialgHom.weylGroup (diagonalTorusCoordinateMap r R).hom
        (diagonalTorusCoordinateMap_surjective r R) ↔
      ∃ σ : Equiv.Perm (Fin (r + 1)), diagonalPermCharacterAut.{u} r σ = w := by
  refine ⟨exists_diagonalPermCharacterAut_eq_of_mem_weylGroup, ?_⟩
  rintro ⟨σ, rfl⟩
  exact diagonalPermCharacterAut_mem_weylGroup σ

/-- Over a ring with connected spectrum, **the Weyl group of the diagonal torus of `SL_{r+1}` is the
symmetric group** on the coordinate lines: a permutation `σ` corresponds to the character
automorphism induced by the determinant-one monomial matrices with permutation part `σ`. -/
noncomputable def permMulEquivDiagonalTorusWeylGroup :
    Equiv.Perm (Fin (r + 1)) ≃* BialgHom.weylGroup (diagonalTorusCoordinateMap r R).hom
      (diagonalTorusCoordinateMap_surjective r R) :=
  MulEquiv.ofBijective permToDiagonalTorusWeylGroup
    ⟨permToDiagonalTorusWeylGroup_injective, fun w ↦ by
      obtain ⟨σ, hσ⟩ := exists_diagonalPermCharacterAut_eq_of_mem_weylGroup w.property
      exact ⟨σ, Subtype.ext hσ⟩⟩

/-- The isomorphism with the symmetric group sends `σ` to the Weyl element attached to `σ`. -/
@[simp]
theorem permMulEquivDiagonalTorusWeylGroup_apply (σ : Equiv.Perm (Fin (r + 1))) :
    permMulEquivDiagonalTorusWeylGroup (R := R) σ = permToDiagonalTorusWeylGroup σ :=
  MulEquiv.ofBijective_apply _ _ σ

/-- Over a ring with connected spectrum, **the Weyl-invariant functions on the diagonal torus of
`SL_{r+1}`** are those fixed by the character automorphism attached to every coordinate
permutation. -/
theorem mem_weylInvariants_diagonalTorusCoordinateMap_iff
    {p : MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))} :
    p ∈ BialgHom.weylInvariants (diagonalTorusCoordinateMap r R).hom
        (diagonalTorusCoordinateMap_surjective r R) ↔
      ∀ σ : Equiv.Perm (Fin (r + 1)),
        MonoidAlgebra.domCongr R R (diagonalPermCharacterAut.{u} r σ) p = p := by
  rw [BialgHom.mem_weylInvariants_iff]
  refine ⟨fun h σ ↦ h _ (diagonalPermCharacterAut_mem_weylGroup σ), fun h w hw ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := mem_weylGroup_diagonalTorusCoordinateMap_iff.mp hw
  exact h σ

/-! ### Comparison with the Weyl group of the root datum -/

/-- **The scheme-theoretic Weyl group of the diagonal torus of `SL_{r+1}` is the Weyl group of its
root datum**, over every ring with connected spectrum: the group `BialgHom.weylGroup` of
automorphisms of the character lattice induced by the rational points of the scheme normalizer is
identified with the Weyl group of `diagonalRootDatum`, through the coordinate permutations. -/
noncomputable def diagonalTorusWeylGroupMulEquivWeylGroup :
    BialgHom.weylGroup (diagonalTorusCoordinateMap r R).hom
        (diagonalTorusCoordinateMap_surjective r R) ≃* (diagonalRootDatum.{u} r).weylGroup :=
  (permMulEquivDiagonalTorusWeylGroup (R := R) (r := r)).symm.trans
    (diagonalPermMulEquivWeylGroup r)

/-- The Weyl element induced by the determinant-one monomial matrices with permutation part `σ`
corresponds to the root-datum Weyl element attached to `σ`. -/
@[simp]
theorem diagonalTorusWeylGroupMulEquivWeylGroup_permToDiagonalTorusWeylGroup
    (σ : Equiv.Perm (Fin (r + 1))) :
    diagonalTorusWeylGroupMulEquivWeylGroup (permToDiagonalTorusWeylGroup (R := R) σ) =
      diagonalPermMulEquivWeylGroup.{u} r σ := by
  rw [← permMulEquivDiagonalTorusWeylGroup_apply, diagonalTorusWeylGroupMulEquivWeylGroup,
    MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

/-- **The identification intertwines the two actions on the character lattice**: the root-datum
Weyl element attached to `w` acts on a character as `w` does. -/
@[simp]
theorem diagonalTorusWeylGroupMulEquivWeylGroup_smul
    (w : BialgHom.weylGroup (diagonalTorusCoordinateMap r R).hom
      (diagonalTorusCoordinateMap_surjective r R)) (x : ULift.{u} (Fin r) →₀ ℤ) :
    diagonalTorusWeylGroupMulEquivWeylGroup w • x =
      Multiplicative.toAdd
        ((w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) (Multiplicative.ofAdd x)) := by
  obtain ⟨σ, rfl⟩ := (permMulEquivDiagonalTorusWeylGroup (R := R) (r := r)).surjective w
  rw [permMulEquivDiagonalTorusWeylGroup_apply,
    diagonalTorusWeylGroupMulEquivWeylGroup_permToDiagonalTorusWeylGroup,
    coe_permToDiagonalTorusWeylGroup_apply]
  exact congrArg Multiplicative.toAdd (diagonalPermCharacterAut_ofAdd σ x).symm

/-- A root reflection corresponds to the Weyl element induced by the determinant-one monomial
matrices over the transposition of its two coordinate lines. -/
@[simp]
theorem diagonalTorusWeylGroupMulEquivWeylGroup_symm_ofIdx
    (p : CoordinateRootIndex (Fin (r + 1))) :
    (diagonalTorusWeylGroupMulEquivWeylGroup (R := R)).symm
        (RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} r) p) =
      permToDiagonalTorusWeylGroup (Equiv.swap p.val.1 p.val.2) := by
  rw [MulEquiv.symm_apply_eq,
    diagonalTorusWeylGroupMulEquivWeylGroup_permToDiagonalTorusWeylGroup,
    diagonalPermMulEquivWeylGroup_swap _ _ p.property]

/-! ### The Weyl quotient of the scheme normalizer -/

/-- **The Weyl quotient `N(R) / T(R)` of `SL_{r+1}` is the Weyl group of its root datum**, over
every ring `R` with connected spectrum. Here `N(R)` is the group of rational points normalizing the
closed subgroup scheme `T` of diagonal matrices, and `T(R)` is the group of rational points of `T`.
For `SL₂` over a field with two or three elements `T(R)` is central, so that the normalizer of
`T(R)` in `SL₂(R)` is the whole group, whereas `N(R)` is the group of monomial matrices. -/
noncomputable def diagonalNormalizerPointsQuotientMulEquivWeylGroup :
    BialgHom.normalizerPoints (diagonalTorusCoordinateMap r R).hom
          (diagonalTorusCoordinateMap_surjective r R) ⧸
        (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R (r + 1))
          (diagonalTorusDefiningIdeal r R) (CommAlgCat.of R R)).subgroupOf
          (BialgHom.normalizerPoints (diagonalTorusCoordinateMap r R).hom
            (diagonalTorusCoordinateMap_surjective r R)) ≃*
      (diagonalRootDatum.{u} r).weylGroup :=
  (QuotientGroup.quotientMulEquivOfEq
    (by rw [centralizerPointsSubgroup_diagonalTorusCoordinateMap])).trans <|
    (BialgHom.normalizerQuotientCentralizerEquiv _ _).trans
      diagonalTorusWeylGroupMulEquivWeylGroup

/-- **The Weyl quotient acts on characters as the root-datum Weyl group does**: the root-datum
Weyl element attached to the class of a normalizing rational point `g` acts on a character as
inverse conjugation by `g` does on the characters of the diagonal torus. -/
@[simp]
theorem diagonalNormalizerPointsQuotientMulEquivWeylGroup_mk_smul
    (g : BialgHom.normalizerPoints (diagonalTorusCoordinateMap r R).hom
      (diagonalTorusCoordinateMap_surjective r R)) (x : ULift.{u} (Fin r) →₀ ℤ) :
    diagonalNormalizerPointsQuotientMulEquivWeylGroup (QuotientGroup.mk g) • x =
      Multiplicative.toAdd
        (BialgHom.normalizerCharacterHom (diagonalTorusCoordinateMap r R).hom
          (diagonalTorusCoordinateMap_surjective r R) g (Multiplicative.ofAdd x)) := by
  rw [diagonalNormalizerPointsQuotientMulEquivWeylGroup, MulEquiv.trans_apply,
    MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    diagonalTorusWeylGroupMulEquivWeylGroup_smul,
    BialgHom.coe_normalizerQuotientCentralizerEquiv_mk]

/-- **The Weyl element of a monomial matrix is that of its permutation.** If the matrix of a
normalizing rational point `g` is the product of a diagonal matrix and the permutation matrix of
`σ`, its class corresponds to the root-datum Weyl element attached to `σ`. Over a field every
normalizing rational point has such a matrix
(`TauCeti.SpecialLinear.map_normalizerPoints_diagonalTorusCoordinateMap`). -/
theorem diagonalNormalizerPointsQuotientMulEquivWeylGroup_mk_of_toGL_eq
    (g : BialgHom.normalizerPoints (diagonalTorusCoordinateMap r R).hom
      (diagonalTorusCoordinateMap_surjective r R)) (d : Fin (r + 1) → Rˣ)
    (σ : Equiv.Perm (Fin (r + 1)))
    (hg : Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := R) (r + 1)
        (g : WithConv (coordinateHopfAlgebra R (r + 1) →ₐ[R] R))) =
      Matrix.GeneralLinearGroup.diagonal d * permutationGL σ) :
    diagonalNormalizerPointsQuotientMulEquivWeylGroup (QuotientGroup.mk g) =
      diagonalPermMulEquivWeylGroup.{u} r σ := by
  rw [← diagonalTorusWeylGroupMulEquivWeylGroup_permToDiagonalTorusWeylGroup (R := R),
    diagonalNormalizerPointsQuotientMulEquivWeylGroup, MulEquiv.trans_apply,
    MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  congr 1
  apply Subtype.ext
  rw [BialgHom.coe_normalizerQuotientCentralizerEquiv_mk,
    normalizerCharacterHom_diagonalTorusCoordinateMap_of_toGL_eq g d σ hg,
    coe_permToDiagonalTorusWeylGroup_apply]

/-- **Root reflections are the classes of the monomial matrices over transpositions.** If the
matrix of a normalizing rational point `g` is the product of a diagonal matrix and the
permutation matrix of the transposition of the two coordinate lines of a root, the class of `g`
corresponds to the reflection in that root. -/
theorem diagonalNormalizerPointsQuotientMulEquivWeylGroup_mk_of_toGL_eq_swap
    (g : BialgHom.normalizerPoints (diagonalTorusCoordinateMap r R).hom
      (diagonalTorusCoordinateMap_surjective r R)) (d : Fin (r + 1) → Rˣ)
    (p : CoordinateRootIndex (Fin (r + 1)))
    (hg : Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := R) (r + 1)
        (g : WithConv (coordinateHopfAlgebra R (r + 1) →ₐ[R] R))) =
      Matrix.GeneralLinearGroup.diagonal d * permutationGL (Equiv.swap p.val.1 p.val.2)) :
    diagonalNormalizerPointsQuotientMulEquivWeylGroup (QuotientGroup.mk g) =
      RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} r) p := by
  rw [diagonalNormalizerPointsQuotientMulEquivWeylGroup_mk_of_toGL_eq g d _ hg,
    diagonalPermMulEquivWeylGroup_swap _ _ p.property]

/-- **The Weyl quotient `N(R) / T(R)` of `SL_{r+1}` has `(r + 1)!` elements**, over every ring with
connected spectrum; in particular for `SL₂` over the fields with two and three elements, where the
group of rational diagonal matrices is central. -/
theorem natCard_diagonalNormalizerPointsQuotient :
    Nat.card (BialgHom.normalizerPoints (diagonalTorusCoordinateMap r R).hom
          (diagonalTorusCoordinateMap_surjective r R) ⧸
        (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R (r + 1))
          (diagonalTorusDefiningIdeal r R) (CommAlgCat.of R R)).subgroupOf
          (BialgHom.normalizerPoints (diagonalTorusCoordinateMap r R).hom
            (diagonalTorusCoordinateMap_surjective r R))) = (r + 1).factorial := by
  rw [Nat.card_congr (diagonalNormalizerPointsQuotientMulEquivWeylGroup.trans
      (diagonalPermMulEquivWeylGroup.{u} r).symm).toEquiv, Nat.card_perm, Nat.card_fin]

end ConnectedBase

/-! ### Weyl invariance of formal characters -/

section FormalCharacter

variable {k : Type u} [Field k] (V : Type v) [AddCommGroup V] [Module k V]
  [Comodule k (coordinateHopfAlgebra k (r + 1)) V] [FiniteDimensional k V]

/-- **Formal characters of rational representations of `SL_{r+1}` are Weyl invariant.**
Restricted to the diagonal torus, the formal character of a finite-dimensional rational
representation of `SL_{r+1}` over a field is invariant under the character automorphism attached
to every permutation of the coordinate lines. -/
theorem mapDomain_diagonalPermCharacterAut_formalCharacter (σ : Equiv.Perm (Fin (r + 1))) :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) V :=
      Comodule.Corestrict (M := V) (diagonalTorusCoordinateMap r k).hom.toCoalgHom
    MonoidAlgebra.mapDomain (diagonalPermCharacterAut.{u} r σ)
        (Comodule.formalCharacter k _ V) =
      Comodule.formalCharacter k _ V :=
  BialgHom.mapDomain_formalCharacter_of_mem_weylGroup _
    (diagonalTorusCoordinateMap_surjective r k) V (diagonalPermCharacterAut_mem_weylGroup σ)

end FormalCharacter

end TauCeti.SpecialLinear
