/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.FormalCharacter
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Relabel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Character.BlockSymmetric
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The scheme-theoretic Weyl group of the diagonal torus of `GL_N`

Let `T ⊆ GL_N` be the diagonal split torus over a commutative ring `R`, with character group
`X = ℤ^N` (written `Multiplicative (ULift (Fin N) →₀ ℤ)`). Its Weyl group
`BialgHom.weylGroup` consists of the automorphisms of `X` induced by inverse conjugation by
rational points normalizing the closed subgroup scheme `T`.

Conjugation by a permutation matrix permutes the diagonal entries of the generic point of `T`, so it
normalizes `T` scheme-theoretically and acts on `X` by relabelling the coordinates
(`TauCeti.SplitTorus.characterRelabel`). If the spectrum of `R` is connected, these are the only
elements of the Weyl group: if `m` conjugates the generic diagonal matrix `diag(t₁, …, t_N)` over
`R[X]` to the diagonal matrix of the images `w(tᵢ)`, then a nonzero entry `mᵢⱼ` of `m`
forces `w(tᵢ) = tⱼ`, and `m` has a nonzero entry in every position `(i, σ i)` for some permutation
`σ`. So the Weyl group of the diagonal torus of `GL_N` is the symmetric group on the coordinates,
over every connected base. This includes `𝔽₂`, where the group of rational diagonal matrices is
trivial, so that the Weyl group is not visible on the rational points of the torus alone.

Consequently the formal character of every finite-dimensional rational representation of `GL_N`
over a field, restricted to the diagonal torus, is a symmetric Laurent polynomial: it is invariant
under every permutation of the coordinates.

## Main results

* `TauCeti.GeneralLinear.diagonalTorusCoordinateMap_comp_pointConjugationAlgHom_permutationGL`:
  inverse conjugation by a permutation matrix restricts to the diagonal torus as the coordinate
  relabelling.
* `TauCeti.GeneralLinear.generalLinearToPoint_permutationGL_mem_normalizerPoints` and
  `TauCeti.GeneralLinear.normalizerCharacterHom_generalLinearToPoint_permutationGL`: permutation
  matrices are rational points of the scheme normalizer of the diagonal torus, and act on its
  characters by the coordinate relabelling.
* `TauCeti.GeneralLinear.characterRelabel_mem_weylGroup_diagonalTorusCoordinateMap`: coordinate
  relabellings lie in the Weyl group of the diagonal torus.
* `TauCeti.GeneralLinear.exists_characterRelabel_eq_and_apply_ne_zero_of_conjugatesBy`: a rational
  point acting on the diagonal torus acts by a coordinate relabelling, along a permutation carrying
  nonzero entries of its matrix.
* `TauCeti.GeneralLinear.mem_weylGroup_diagonalTorusCoordinateMap_iff`: over a connected base, the
  Weyl group of the diagonal torus consists exactly of the coordinate relabellings.
* `TauCeti.GeneralLinear.permMulEquivDiagonalTorusWeylGroup`: over a connected base, the Weyl group
  of the diagonal torus is isomorphic to the symmetric group on the coordinates.
* `TauCeti.GeneralLinear.mem_weylInvariants_diagonalTorusCoordinateMap_iff`: over a connected base,
  the Weyl-invariant functions on the diagonal torus are the symmetric Laurent polynomials.
* `TauCeti.GeneralLinear.mem_adjoin_of_forall_domCongr_characterRelabel_permCongr_eq`: generators
  for the functions on the diagonal torus symmetric in each block of coordinates.
* `TauCeti.GeneralLinear.mapDomain_characterRelabel_formalCharacter`: the formal character of a
  finite-dimensional rational representation of `GL_N` is invariant under permutations of the
  coordinates.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 19.7 and §21.1.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §1.4.
-/

public section

open WithConv

namespace TauCeti.GeneralLinear

universe u v

variable {R : Type u} [CommRing R] {N : ℕ}

/-- The diagonal entries of the generic point of the diagonal torus: the coordinate characters,
as units of the coordinate ring of the torus. -/
private noncomputable def genericDiagonal :
    Fin N → (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)))ˣ := fun i ↦
  SplitTorus.pointsMulEquiv
    (toConv (AlgHom.id R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)))))
    (ULift.up i)

private theorem coe_genericDiagonal (i : Fin N) :
    (genericDiagonal (R := R) i : MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) =
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) 1 := by
  simp [genericDiagonal, SplitTorus.pointsMulEquiv_apply_coe]

/-- The diagonal entries of the generic point of the diagonal torus, mapped along the coordinate
map of a character automorphism `w`. -/
private noncomputable def mapGenericDiagonal
    (w : Multiplicative (ULift.{u} (Fin N) →₀ ℤ) ≃* Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) :
    Fin N → (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)))ˣ := fun i ↦
  Units.map (MonoidAlgebra.domCongr R R w :
    MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) →*
      MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) (genericDiagonal i)

private theorem coe_mapGenericDiagonal
    (w : Multiplicative (ULift.{u} (Fin N) →₀ ℤ) ≃* Multiplicative (ULift.{u} (Fin N) →₀ ℤ))
    (i : Fin N) :
    (mapGenericDiagonal (R := R) w i : MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) =
      MonoidAlgebra.single (w (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1))) 1 := by
  simp [mapGenericDiagonal, coe_genericDiagonal]

/-- The generic point of the diagonal torus, read as a matrix over the coordinate ring of the
torus, is the diagonal matrix of the coordinate characters. -/
private theorem pointsMulEquiv_toConv_diagonalTorusCoordinateMap :
    pointsMulEquiv N
        (toConv (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toAlgHom) =
      Matrix.GeneralLinearGroup.diagonal genericDiagonal := by
  have h := mapPointsFunctor_diagonalTorusCoordinateMap_app (R := R) (N := N)
    (CommAlgCat.of R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))))
    (toConv (AlgHom.id R _))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  simp only [AlgHom.id_comp] at h
  rw [h, pointsMulEquiv_diagonalTorusPoints]
  congr 1
  funext i
  exact diagonalTorusCoordinates_apply _ i

/-- The generic point of the diagonal torus, followed by the coordinate map of `w`, is the
diagonal matrix of the `w`-images of the coordinate characters. -/
private theorem pointsMulEquiv_toConv_domCongr_comp_diagonalTorusCoordinateMap
    (w : Multiplicative (ULift.{u} (Fin N) →₀ ℤ) ≃* Multiplicative (ULift.{u} (Fin N) →₀ ℤ)) :
    pointsMulEquiv N (toConv ((MonoidAlgebra.domCongr R R w).toAlgHom.comp
        (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toAlgHom)) =
      Matrix.GeneralLinearGroup.diagonal (mapGenericDiagonal w) := by
  have hmap := pointsMulEquiv_mapValue (R := R) (n := N)
    (MonoidAlgebra.domCongr R R w).toAlgHom
    (toConv (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toAlgHom)
  rw [AlgHom.mapValue_apply, ofConv_toConv] at hmap
  rw [hmap, pointsMulEquiv_toConv_diagonalTorusCoordinateMap, map_diagGL]
  refine congrArg Matrix.GeneralLinearGroup.diagonal (funext fun i ↦ Units.ext ?_)
  simp [coe_genericDiagonal, coe_mapGenericDiagonal]

/-- Inverse conjugation by a rational point `g`, evaluated at the generic point of the diagonal
torus, is the generic diagonal matrix conjugated by the inverse of the matrix of `g`. -/
private theorem pointsMulEquiv_toConv_diagonalTorusCoordinateMap_comp_pointConjugationAlgHom
    (g : WithConv (coordinateHopfAlgebra R N →ₐ[R] R)) :
    pointsMulEquiv N (toConv ((diagonalTorusCoordinateMap (R := R) (N := N)).hom.toAlgHom.comp
        (HopfAlgebra.pointConjugationAlgHom g⁻¹))) =
      Matrix.GeneralLinearGroup.map
          (algebraMap R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))))
          (pointsMulEquiv (R := R) (A := R) N g)⁻¹ *
        Matrix.GeneralLinearGroup.diagonal genericDiagonal *
        (Matrix.GeneralLinearGroup.map
          (algebraMap R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))))
          (pointsMulEquiv (R := R) (A := R) N g)⁻¹)⁻¹ := by
  have hg : g⁻¹ = (pointsMulEquiv (R := R) (A := R) N).symm
      (pointsMulEquiv (R := R) (A := R) N g)⁻¹ := by
    rw [map_inv, MulEquiv.symm_apply_apply]
  rw [hg, pointsMulEquiv_toConv_comp_pointConjugationAlgHom,
    pointsMulEquiv_toConv_diagonalTorusCoordinateMap]

/-- **The normalization equation on the generic point.** If inverse conjugation by a rational
point `g` restricts to the diagonal torus as the coordinate map of `w`, then conjugating the
generic diagonal matrix by the inverse of the matrix of `g` gives the diagonal matrix of the
`w`-images of the coordinate characters. -/
private theorem map_inv_mul_diagGL_genericDiagonal_mul_of_comp_eq
    (g : WithConv (coordinateHopfAlgebra R N →ₐ[R] R))
    (w : Multiplicative (ULift.{u} (Fin N) →₀ ℤ) ≃* Multiplicative (ULift.{u} (Fin N) →₀ ℤ))
    (hg : (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toAlgHom.comp
        (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp
        (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toAlgHom) :
    Matrix.GeneralLinearGroup.map
          (algebraMap R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))))
          (pointsMulEquiv (R := R) (A := R) N g)⁻¹ *
        Matrix.GeneralLinearGroup.diagonal genericDiagonal *
        (Matrix.GeneralLinearGroup.map
          (algebraMap R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))))
          (pointsMulEquiv (R := R) (A := R) N g)⁻¹)⁻¹ =
      Matrix.GeneralLinearGroup.diagonal (mapGenericDiagonal w) := by
  rw [← pointsMulEquiv_toConv_diagonalTorusCoordinateMap_comp_pointConjugationAlgHom, hg,
    pointsMulEquiv_toConv_domCongr_comp_diagonalTorusCoordinateMap]

/-- Relabelling the characters of the diagonal torus along a permutation `σ` of `Fin N` sends
the coordinate character of `i` to that of `σ i`. -/
private theorem characterRelabel_permCongr_single (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr σ)
        (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) =
      Multiplicative.ofAdd (Finsupp.single (ULift.up (σ i)) 1) := by
  rw [SplitTorus.characterRelabel_ofAdd_single, Equiv.permCongr_apply]
  simp

/-- **Inverse conjugation by a permutation matrix restricts to the diagonal torus as the
coordinate relabelling.** This is the normalization equation, over every commutative ring, for
the permutation matrix of `σ` and the relabelling of the characters of the diagonal torus
along `σ`. -/
theorem diagonalTorusCoordinateMap_comp_pointConjugationAlgHom_permutationGL
    (σ : Equiv.Perm (Fin N)) :
    (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toAlgHom.comp
        (HopfAlgebra.pointConjugationAlgHom
          ((pointsMulEquiv (R := R) (A := R) N).symm (permutationGL σ))⁻¹) =
      (MonoidAlgebra.domCongr R R
          (SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr σ))).toAlgHom.comp
        (diagonalTorusCoordinateMap (R := R) (N := N)).hom.toAlgHom := by
  apply toConv_injective
  apply (pointsMulEquiv (R := R)
    (A := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) N).injective
  -- Evaluate both coordinate maps at the generic point of the diagonal torus.
  rw [pointsMulEquiv_toConv_domCongr_comp_diagonalTorusCoordinateMap,
    pointsMulEquiv_toConv_diagonalTorusCoordinateMap_comp_pointConjugationAlgHom,
    MulEquiv.apply_symm_apply]
  -- The remaining matrix identity is conjugation of a diagonal matrix by a permutation matrix.
  rw [map_inv, map_permutationGL, ← map_inv, permutationGL_mul_diagGL_mul_inv]
  congr 1
  funext i
  apply Units.ext
  simp [coe_genericDiagonal, coe_mapGenericDiagonal]

/-- **Permutation matrices normalize the diagonal torus of `GL_N` scheme-theoretically**: over
every commutative ring, the rational point of a permutation matrix lies in the rational
normalizer of the closed subgroup scheme of diagonal matrices. -/
theorem generalLinearToPoint_permutationGL_mem_normalizerPoints (σ : Equiv.Perm (Fin N)) :
    generalLinearToPoint (R := R) N (permutationGL σ) ∈
      BialgHom.normalizerPoints (diagonalTorusCoordinateMap (R := R) (N := N)).hom
        (diagonalTorusCoordinateMap_surjective R N) := by
  rw [← pointsMulEquiv_symm_apply]
  exact BialgHom.mem_normalizerPoints_of_comp_eq _ _ _ _
    (diagonalTorusCoordinateMap_comp_pointConjugationAlgHom_permutationGL σ)

section WeylGroup

variable [ConnectedSpace (PrimeSpectrum R)]

/-- The permutation matrix of `σ` acts on the characters of the diagonal torus of `GL_N` by
relabelling the coordinates along `σ`. -/
@[simp]
theorem normalizerCharacterHom_generalLinearToPoint_permutationGL (σ : Equiv.Perm (Fin N)) :
    BialgHom.normalizerCharacterHom (diagonalTorusCoordinateMap (R := R) (N := N)).hom
        (diagonalTorusCoordinateMap_surjective R N)
        ⟨_, generalLinearToPoint_permutationGL_mem_normalizerPoints σ⟩ =
      SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr σ) :=
  BialgHom.normalizerCharacterHom_of_comp_eq _ _ _ _ <| by
    rw [← pointsMulEquiv_symm_apply]
    exact diagonalTorusCoordinateMap_comp_pointConjugationAlgHom_permutationGL σ

/-- **Coordinate permutations lie in the Weyl group of the diagonal torus of `GL_N`**: the
permutation matrix of `σ` normalizes the diagonal torus scheme-theoretically and acts on its
characters by relabelling the coordinates along `σ`. -/
theorem characterRelabel_mem_weylGroup_diagonalTorusCoordinateMap (σ : Equiv.Perm (Fin N)) :
    SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr σ) ∈
      BialgHom.weylGroup (diagonalTorusCoordinateMap (R := R) (N := N)).hom
        (diagonalTorusCoordinateMap_surjective R N) :=
  (BialgHom.mem_weylGroup_iff _ _).mpr
    ⟨_, diagonalTorusCoordinateMap_comp_pointConjugationAlgHom_permutationGL σ⟩

/-- The coordinate relabellings, as a homomorphism from the symmetric group on the coordinates
into the Weyl group of the diagonal torus of `GL_N`. -/
noncomputable def permToDiagonalTorusWeylGroup :
    Equiv.Perm (Fin N) →* BialgHom.weylGroup (diagonalTorusCoordinateMap (R := R) (N := N)).hom
      (diagonalTorusCoordinateMap_surjective R N) where
  toFun σ := ⟨SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr σ),
    characterRelabel_mem_weylGroup_diagonalTorusCoordinateMap σ⟩
  map_one' := Subtype.ext <| by
    simp only [Equiv.Perm.one_def, Equiv.permCongr_refl]
    exact map_one SplitTorus.characterRelabel
  map_mul' σ ρ := Subtype.ext <| by
    simp only [Equiv.permCongr_mul]
    exact map_mul SplitTorus.characterRelabel _ _

/-- The relabelling attached to `σ` is the character relabelling along `σ`. -/
@[simp]
theorem coe_permToDiagonalTorusWeylGroup_apply (σ : Equiv.Perm (Fin N)) :
    (permToDiagonalTorusWeylGroup (R := R) σ :
        MulAut (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) =
      SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr σ) :=
  (rfl)

/-- The homomorphism from coordinate permutations to the Weyl group is injective. -/
theorem permToDiagonalTorusWeylGroup_injective :
    Function.Injective (permToDiagonalTorusWeylGroup (R := R) (N := N)) := by
  intro σ ρ hσρ
  refine Equiv.ext fun i ↦ ?_
  have hi := DFunLike.congr_fun (congrArg Subtype.val hσρ)
    (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1))
  rw [coe_permToDiagonalTorusWeylGroup_apply, coe_permToDiagonalTorusWeylGroup_apply,
    characterRelabel_permCongr_single, characterRelabel_permCongr_single] at hi
  simpa using Finsupp.single_left_injective one_ne_zero (Multiplicative.ofAdd.injective hi)

omit [ConnectedSpace (PrimeSpectrum R)] in
/-- **A rational point normalizing the diagonal torus of `GL_N` acts by a coordinate relabelling.**
Let `g` be a rational point of `GL_N` acting on the diagonal torus through the automorphism `w` of
its characters. Then `w` is the relabelling along a permutation `σ` of `Fin N`, and the matrix of
`g` has a nonzero entry in position `(i, σ i)` for every `i`. -/
theorem exists_characterRelabel_eq_and_apply_ne_zero_of_conjugatesBy [Nontrivial R]
    {w : MulAut (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))}
    {g : WithConv (coordinateHopfAlgebra R N →ₐ[R] R)}
    (hg : (diagonalTorusCoordinateMap (R := R) (N := N)).hom.ConjugatesBy g w.toMonoidHom) :
    ∃ σ : Equiv.Perm (Fin N),
      SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr σ) = w ∧
        ∀ i, pointsMulEquiv (R := R) (A := R) N g i (σ i) ≠ 0 := by
  have hpt := map_inv_mul_diagGL_genericDiagonal_mul_of_comp_eq g⁻¹ w <| by
    rw [inv_inv]
    exact BialgHom.conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom.mp hg
  rw [map_inv (pointsMulEquiv N), inv_inv] at hpt
  set m : GL (Fin N) R := pointsMulEquiv (R := R) (A := R) N g
  -- A nonzero entry of `m` in position `(i, j)` forces `w` to send the coordinate character of `i`
  -- to that of `j`: compare the entries of `m * diag t = diag (w t) * m`.
  have hent {i j : Fin N} (hij : m i j ≠ 0) :
      w (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) =
        Multiplicative.ofAdd (Finsupp.single (ULift.up j) 1) := by
    have hc := congrArg (fun x : GL (Fin N) _ ↦ x i j) (mul_inv_eq_iff_eq_mul.mp hpt)
    simp only [Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_diagonal_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.GeneralLinearGroup.map_apply,
      coe_genericDiagonal, coe_mapGenericDiagonal, MonoidAlgebra.coe_algebraMap,
      Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
      MonoidAlgebra.single_mul_single, one_mul, mul_one] at hc
    exact (MonoidAlgebra.single_left_injective hij hc).symm
  -- As `det m ≠ 0`, some permutation picks a nonzero entry of `m` in every row.
  obtain ⟨σ, hσ⟩ := Matrix.exists_perm_forall_ne_zero_of_det_ne_zero m.det_ne_zero
  -- The coordinate characters generate the character lattice.
  refine ⟨σ.symm, MulEquiv.ext fun x ↦ ?_, fun i ↦ by simpa using hσ (σ.symm i)⟩
  obtain ⟨f, rfl⟩ : ∃ f, Multiplicative.ofAdd f = x := ⟨x.toAdd, rfl⟩
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [ofAdd_add, map_mul, map_mul, h₁, h₂]
  | single a n =>
    obtain ⟨i⟩ := a
    rw [← Finsupp.smul_single_one, ofAdd_zsmul, map_zpow, map_zpow,
      characterRelabel_permCongr_single, hent (by simpa using hσ (σ.symm i))]

/-- Over a connected base, **every element of the Weyl group of the diagonal torus of `GL_N` is a
coordinate relabelling**: it is the relabelling of the characters along some permutation of
`Fin N`. -/
theorem exists_characterRelabel_eq_of_mem_weylGroup_diagonalTorusCoordinateMap
    {w : MulAut (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))}
    (hw : w ∈ BialgHom.weylGroup (diagonalTorusCoordinateMap (R := R) (N := N)).hom
      (diagonalTorusCoordinateMap_surjective R N)) :
    ∃ σ : Equiv.Perm (Fin N),
      SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr σ) = w := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff_exists_conjugatesBy _ _).mp hw
  obtain ⟨σ, hσ, -⟩ := exists_characterRelabel_eq_and_apply_ne_zero_of_conjugatesBy hg
  exact ⟨σ, hσ⟩

/-- Over a connected base, **the Weyl group of the diagonal torus of `GL_N` consists exactly of the
coordinate relabellings.** -/
theorem mem_weylGroup_diagonalTorusCoordinateMap_iff
    {w : MulAut (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))} :
    w ∈ BialgHom.weylGroup (diagonalTorusCoordinateMap (R := R) (N := N)).hom
        (diagonalTorusCoordinateMap_surjective R N) ↔
      ∃ σ : Equiv.Perm (Fin N),
        SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr σ) = w := by
  refine ⟨exists_characterRelabel_eq_of_mem_weylGroup_diagonalTorusCoordinateMap, ?_⟩
  rintro ⟨σ, rfl⟩
  exact characterRelabel_mem_weylGroup_diagonalTorusCoordinateMap σ

/-- Over a connected base, **the Weyl group of the diagonal torus of `GL_N` is the symmetric group**
on the coordinates: a permutation `σ` of `Fin N` corresponds to the relabelling of the characters
along `σ`, induced by the permutation matrix of `σ`. -/
noncomputable def permMulEquivDiagonalTorusWeylGroup :
    Equiv.Perm (Fin N) ≃* BialgHom.weylGroup (diagonalTorusCoordinateMap (R := R) (N := N)).hom
      (diagonalTorusCoordinateMap_surjective R N) :=
  MulEquiv.ofBijective permToDiagonalTorusWeylGroup
    ⟨permToDiagonalTorusWeylGroup_injective, fun w ↦ by
      obtain ⟨σ, hσ⟩ :=
        exists_characterRelabel_eq_of_mem_weylGroup_diagonalTorusCoordinateMap w.property
      exact ⟨σ, Subtype.ext hσ⟩⟩

/-- The isomorphism with the symmetric group sends `σ` to the relabelling along `σ`. -/
@[simp]
theorem permMulEquivDiagonalTorusWeylGroup_apply (σ : Equiv.Perm (Fin N)) :
    permMulEquivDiagonalTorusWeylGroup (R := R) σ = permToDiagonalTorusWeylGroup σ :=
  MulEquiv.ofBijective_apply _ _ σ

/-- Over a connected base, **the Weyl-invariant functions on the diagonal torus of `GL_N` are the
symmetric Laurent polynomials**: those fixed by the relabelling of the characters along every
permutation of the coordinates. -/
theorem mem_weylInvariants_diagonalTorusCoordinateMap_iff
    {p : MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))} :
    p ∈ BialgHom.weylInvariants (diagonalTorusCoordinateMap (R := R) (N := N)).hom
        (diagonalTorusCoordinateMap_surjective R N) ↔
      ∀ σ : Equiv.Perm (Fin N), MonoidAlgebra.domCongr R R
        (SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr σ)) p = p := by
  rw [BialgHom.mem_weylInvariants_iff]
  refine ⟨fun h σ ↦ h _ (characterRelabel_mem_weylGroup_diagonalTorusCoordinateMap σ),
    fun h w hw ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := mem_weylGroup_diagonalTorusCoordinateMap_iff.mp hw
  exact h σ

end WeylGroup

section Generators

variable {κ : Type*} [DecidableEq κ]

/-- A product over a fibre of a labelling of `Fin N` is a product over a fibre of the lifted
labelling. -/
private theorem prod_subtype_uLift {M : Type*} [CommMonoid M] (f : Fin N → κ) (k : κ)
    (F : ULift.{u} (Fin N) → M) :
    ∏ i : {i : Fin N // f i = k}, F (ULift.up i) =
      ∏ i : {i : ULift.{u} (Fin N) // f i.down = k}, F i :=
  Fintype.prod_bijective (fun i ↦ ⟨ULift.up i, i.prop⟩)
    ⟨fun i j h ↦ by simpa [Subtype.ext_iff] using h, fun i ↦ ⟨⟨i.val.down, i.prop⟩, rfl⟩⟩ _ _
    fun _ ↦ rfl

/-- **Generators for the functions on the diagonal torus of `GL_N` symmetric in each block of
coordinates.** Let `f` label the coordinates `t i`. A function on the torus fixed by the
relabellings of the characters along the permutations preserving `f` is a polynomial in the
coefficients of the products `∏ (X - t i)` over the coordinates with a fixed label and the inverse
of the product of all the coordinates. -/
theorem mem_adjoin_of_forall_domCongr_characterRelabel_permCongr_eq (f : Fin N → κ)
    {p : MonoidAlgebra R (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))}
    (hp : ∀ σ : Equiv.Perm (Fin N), f ∘ σ = f → MonoidAlgebra.domCongr R R
      (SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr σ)) p = p) :
    p ∈ Algebra.adjoin R (insert (MonoidAlgebra.single
        (Multiplicative.ofAdd (-∑ i, Finsupp.single (ULift.up i) (1 : ℤ))) (1 : R))
      (Set.range fun x : κ × ℕ ↦ (∏ i : {i // f i = x.1}, (Polynomial.X - Polynomial.C
        (MonoidAlgebra.single (Multiplicative.ofAdd
          (Finsupp.single (ULift.up (i : Fin N)) (1 : ℤ))) (1 : R)))).coeff x.2)) := by
  have h := SplitTorus.mem_adjoin_of_forall_domCongr_characterRelabel_eq
    (fun i : ULift.{u} (Fin N) ↦ f i.down) (p := p) fun e he ↦ by
      have h := hp (Equiv.ulift.{u}.permCongr e) <| funext fun i ↦ by
        simpa using congrFun he (ULift.up i)
      rwa [← Equiv.permCongr_symm, Equiv.symm_apply_apply] at h
  rw [← Equiv.ulift.{u}.symm.sum_comp] at h
  simpa only [prod_subtype_uLift f _ fun i ↦ Polynomial.X - Polynomial.C (MonoidAlgebra.single
    (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) (1 : R)), Equiv.ulift_symm_apply] using h

end Generators

section FormalCharacter

variable {k : Type u} [Field k] (V : Type v) [AddCommGroup V] [Module k V]
  [Comodule k (coordinateHopfAlgebra k N) V] [FiniteDimensional k V]

/-- **Formal characters of rational representations of `GL_N` are symmetric.** Restricted to the
diagonal torus, the formal character of a finite-dimensional rational representation of `GL_N`
over a field is invariant under every permutation of the coordinates of the character lattice. -/
theorem mapDomain_characterRelabel_formalCharacter (σ : Equiv.Perm (Fin N)) :
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin N) →₀ ℤ))) V :=
      Comodule.Corestrict (M := V) (diagonalTorusCoordinateMap (R := k) (N := N)).hom.toCoalgHom
    MonoidAlgebra.mapDomain (SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr σ))
        (Comodule.formalCharacter k _ V) =
      Comodule.formalCharacter k _ V :=
  BialgHom.mapDomain_formalCharacter_of_mem_weylGroup _ (diagonalTorusCoordinateMap_surjective k N)
    V (characterRelabel_mem_weylGroup_diagonalTorusCoordinateMap σ)

end FormalCharacter

end TauCeti.GeneralLinear
