/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Conjugacy

/-!
# The normalizer action on characters

For a closed diagonalizable subgroup `D(X) → G`, a rational point normalizing the subgroup
induces an automorphism of `X` by pullback along inverse conjugation. These automorphisms form
a group homomorphism, with the variance suited to the action on weight spaces. Points of the
diagonalizable subgroup act trivially on characters. The kernel consists exactly of normalizing
points whose conjugation restricts to the identity on the subgroup scheme.

Normalization means stabilization of the defining Hopf ideal, not normalization of rational
points alone. Thus the construction detects the subgroup scheme, including nonreduced ones.
The coordinate map is assumed surjective, expressing that `D(X) → G` is a closed immersion.
The base has connected prime spectrum, as required to recover characters from group-like
elements. Neither smoothness nor finite generation is required.

The construction specializes `TauCeti.DiagonalizableGroup.characterEquivOfConjugate`
to two copies of the same closed subgroup and the inverse of the normalizing element.

For points with values in any algebra, the predicate `BialgHom.ConjugatesBy` says through which
endomorphism of `X` a point acts on `D(X)`. By `BialgHom.conjugatesBy_normalizerCharacterHom` a
rational point `n` of the normalizer acts through the value of `BialgHom.normalizerCharacterHom` at
`n⁻¹`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.2.
-/

public section

open WithConv

namespace BialgHom

open TauCeti

noncomputable section

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
variable (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)

/-- The rational points stabilizing the defining Hopf ideal of a closed diagonalizable
subgroup. This is the rational normalizer of the subgroup scheme. -/
noncomputable def normalizerPoints : Subgroup (WithConv (H →ₐ[R] R)) :=
  MulAction.stabilizer (WithConv (H →ₐ[R] R)) (HopfIdeal.kerOfSurjective π hπ)

/-- Normalizer membership means that conjugation preserves the defining Hopf ideal. -/
@[simp]
theorem mem_normalizerPoints (g : WithConv (H →ₐ[R] R)) :
    g ∈ normalizerPoints π hπ ↔
      (HopfIdeal.kerOfSurjective π hπ).conjugate g = HopfIdeal.kerOfSurjective π hπ := by
  rw [normalizerPoints, MulAction.mem_stabilizer_iff, HopfIdeal.smul_eq_conjugate]

/-- **A point satisfying a normalization equation normalizes the subgroup scheme.** If inverse
conjugation by `g` restricts to the closed diagonalizable subgroup as the coordinate map of an
automorphism `w` of its character group, then `g` stabilizes the defining Hopf ideal. -/
theorem mem_normalizerPoints_of_comp_eq (g : WithConv (H →ₐ[R] R)) (w : X ≃* X)
    (hg : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom) :
    g ∈ normalizerPoints π hπ := by
  have hinv := HopfAlgebra.comp_pointConjugationAlgHom_eq_symm_comp π.toAlgHom g _ hg
  rw [mem_normalizerPoints]
  apply HopfIdeal.ext
  intro x
  rw [HopfIdeal.mem_conjugate, HopfIdeal.mem_kerOfSurjective, HopfIdeal.mem_kerOfSurjective]
  have hx := AlgHom.congr_fun hinv x
  simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, AlgEquiv.coe_toAlgHom] at hx
  rw [hx, map_eq_zero_iff _ (AlgEquiv.injective _)]

/-- The points of the diagonalizable subgroup map into its scheme normalizer. -/
noncomputable def mapDomainToNormalizer :
    WithConv (MonoidAlgebra R X →ₐ[R] R) →* normalizerPoints π hπ :=
  (BialgHom.mapDomain π).codRestrict (normalizerPoints π hπ) fun t ↦ by
    rw [mem_normalizerPoints]
    apply HopfIdeal.ext
    intro x
    rw [HopfIdeal.mem_conjugate, HopfIdeal.mem_kerOfSurjective,
      HopfIdeal.mem_kerOfSurjective]
    have h := AlgHom.congr_fun (comp_pointConjugationAlgHom_mapDomain_of_isCocomm π t) x
    simpa only [AlgHom.comp_apply, BialgHom.coe_toAlgHom] using (congrArg (· = 0) h).to_iff

/-- The normalizer inclusion recovers the original point of the ambient group. -/
@[simp]
theorem coe_mapDomainToNormalizer (t : WithConv (MonoidAlgebra R X →ₐ[R] R)) :
    (mapDomainToNormalizer π hπ t : WithConv (H →ₐ[R] R)) = BialgHom.mapDomain π t := (rfl)

variable [ConnectedSpace (PrimeSpectrum R)]

/-- Pull characters back along conjugation by the inverse of a normalizing point. -/
private noncomputable def normalizerCharacterEquiv (g : normalizerPoints π hπ) : X ≃* X :=
  DiagonalizableGroup.characterEquivOfConjugate π π hπ hπ (g : WithConv (H →ₐ[R] R))⁻¹
    ((mem_normalizerPoints π hπ _).mp (g⁻¹).property).symm

private theorem conjugatesBy_normalizerCharacterEquiv (g : normalizerPoints π hπ) :
    π.ConjugatesBy (g : WithConv (H →ₐ[R] R))⁻¹ (normalizerCharacterEquiv π hπ g).toMonoidHom := by
  rw [normalizerCharacterEquiv, conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom]
  exact DiagonalizableGroup.characterEquivOfConjugate_comp π π hπ hπ _ _

/-- Inverse conjugation defines the normalizer's action on the character group. -/
noncomputable def normalizerCharacterHom : normalizerPoints π hπ →* MulAut X where
  toFun := normalizerCharacterEquiv π hπ
  map_one' := by
    let : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
    have h := conjugatesBy_normalizerCharacterEquiv π hπ 1
    rw [Subgroup.coe_one, inv_one] at h
    exact MulEquiv.toMonoidHom_injective (h.unique hπ conjugatesBy_one)
  map_mul' g h := by
    let : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
    have hh := conjugatesBy_normalizerCharacterEquiv π hπ (g * h)
    rw [Subgroup.coe_mul, mul_inv_rev] at hh
    exact MulEquiv.toMonoidHom_injective <| hh.unique hπ <|
      (conjugatesBy_normalizerCharacterEquiv π hπ h).mul
        (conjugatesBy_normalizerCharacterEquiv π hπ g)

/-- The induced character automorphism is characterized by the coordinate equation for
inverse conjugation on the closed subgroup. -/
@[simp]
theorem normalizerCharacterHom_comp (g : normalizerPoints π hπ) :
    π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom (g : WithConv (H →ₐ[R] R))⁻¹) =
      (MonoidAlgebra.domCongr R R (normalizerCharacterHom π hπ g)).toAlgHom.comp π.toAlgHom :=
  conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom.mp
    (conjugatesBy_normalizerCharacterEquiv π hπ g)

variable {π} in
/-- Let `D(X)` be a closed subgroup of `G` over a base with connected spectrum. A rational point `n`
of its normalizer acts on `D(X)` through the automorphism that `BialgHom.normalizerCharacterHom`
assigns to `n⁻¹`. The inverse occurs since the value of that map at `g` describes `t ↦ g⁻¹ t g`. -/
theorem conjugatesBy_normalizerCharacterHom (n : normalizerPoints π hπ) :
    π.ConjugatesBy (n : WithConv (H →ₐ[R] R)) (normalizerCharacterHom π hπ n⁻¹).toMonoidHom := by
  have h := normalizerCharacterHom_comp π hπ n⁻¹
  rw [Subgroup.coe_inv, inv_inv] at h
  exact conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom.mpr h

/-- The normalization equation determines the induced character automorphism uniquely. -/
theorem normalizerCharacterHom_unique (g : normalizerPoints π hπ) (w : X ≃* X)
    (hw : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom (g : WithConv (H →ₐ[R] R))⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom) :
    w = normalizerCharacterHom π hπ g := by
  let : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have h := conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom.mpr hw
  exact MulEquiv.toMonoidHom_injective <| h.unique hπ <|
    conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom.mpr <|
      normalizerCharacterHom_comp π hπ g

/-- A point satisfying the normalization equation for `w` acts on characters by `w`. -/
theorem normalizerCharacterHom_of_comp_eq (g : WithConv (H →ₐ[R] R)) (w : X ≃* X)
    (hg : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom) :
    normalizerCharacterHom π hπ ⟨g, mem_normalizerPoints_of_comp_eq π hπ g w hg⟩ = w :=
  (normalizerCharacterHom_unique π hπ _ w hg).symm

/-- A normalizing point acts trivially on characters exactly when its inverse conjugation
restricts to the identity on the subgroup scheme. -/
theorem normalizerCharacterHom_eq_one_iff (g : normalizerPoints π hπ) :
    normalizerCharacterHom π hπ g = 1 ↔
      π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom (g : WithConv (H →ₐ[R] R))⁻¹) =
        π.toAlgHom := by
  constructor
  · intro hg
    simpa only [hg, MulAut.one_def, MonoidAlgebra.domCongr_refl,
      AlgEquiv.refl_toAlgHom, AlgHom.id_comp] using normalizerCharacterHom_comp π hπ g
  · intro hg
    symm
    apply normalizerCharacterHom_unique
    simpa only [MulAut.one_def, MonoidAlgebra.domCongr_refl,
      AlgEquiv.refl_toAlgHom, AlgHom.id_comp] using hg

/-- **Conjugation of points of the diagonalizable subgroup.** Inverse conjugation by a normalizing
point `g` carries the point of the character `χ` to that of `χ ∘ w`, where `w` is the automorphism
of the character group induced by `g`. -/
theorem inv_mul_mapDomain_mul (g : normalizerPoints π hπ)
    (t : WithConv (MonoidAlgebra R X →ₐ[R] R)) :
    (g : WithConv (H →ₐ[R] R))⁻¹ * BialgHom.mapDomain π t * g =
      BialgHom.mapDomain π (toConv (DiagonalizableGroup.point
        ((DiagonalizableGroup.charOfPoint t.ofConv).comp
          (normalizerCharacterHom π hπ g).toMonoidHom))) := by
  have h := (conjugatesBy_normalizerCharacterHom hπ g⁻¹).mul_mapDomain t
  rw [inv_inv, Subgroup.coe_inv] at h
  rw [h, inv_mul_cancel_right, ← DiagonalizableGroup.pointsMulEquiv_symm_apply,
    ← DiagonalizableGroup.pointsMulEquiv_apply, ← DiagonalizableGroup.pointsMulEquiv_pointsMap,
    MulEquiv.symm_apply_apply]

/-- Points of the diagonalizable subgroup act trivially on its character group. -/
@[simp]
theorem normalizerCharacterHom_mapDomainToNormalizer
    (t : WithConv (MonoidAlgebra R X →ₐ[R] R)) :
    normalizerCharacterHom π hπ (mapDomainToNormalizer π hπ t) = 1 := by
  rw [normalizerCharacterHom_eq_one_iff, coe_mapDomainToNormalizer, ← map_inv]
  exact comp_pointConjugationAlgHom_mapDomain_of_isCocomm π t⁻¹

/-- If a normalizing point `g` conjugates a point `φ(t) f` of the coset of a normalizing point `f`
to a point `φ(t') f` of the same coset, then the automorphisms of the character group induced by `g`
and `f` commute. -/
theorem commute_normalizerCharacterHom_of_conj_mul {t t' : WithConv (MonoidAlgebra R X →ₐ[R] R)}
    {g f : normalizerPoints π hπ}
    (h : g⁻¹ * (mapDomainToNormalizer π hπ t * f) * g = mapDomainToNormalizer π hπ t' * f) :
    Commute (normalizerCharacterHom π hπ g) (normalizerCharacterHom π hπ f) := by
  have hw := congrArg (normalizerCharacterHom π hπ) h
  simp only [map_mul, map_inv, normalizerCharacterHom_mapDomainToNormalizer, one_mul] at hw
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hw
  exact ((commute_iff_eq _ _).mpr hw).symm

end

end BialgHom
