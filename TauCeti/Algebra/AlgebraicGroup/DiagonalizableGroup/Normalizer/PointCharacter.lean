/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Scheme
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.Coalgebra.Basic

/-!
# The action of the normalizer on characters, for points over an algebra

Let `D(X) → G` be a closed diagonalizable subgroup of an affine group over a commutative ring `R`,
and let `B` be a commutative `R`-algebra with connected spectrum. This file shows that a point `n`
of `G` over `B` normalizes `D(X)`, after every extension of `B`, exactly when it acts on `D(X)`
through an automorphism of the character group `X`. This defines a homomorphism

  `N_G(D(X))(B) → Aut X`, `BialgHom.universalNormalizerCharacterHom`,

natural in `B`, whose kernel consists of the points over `B` of the centralizer of `D(X)`. For
`B = R` it is `BialgHom.normalizerCharacterHom`. The automorphism assigned to `n` describes
`t ↦ n⁻¹ t n`, as for that homomorphism.

The image of this homomorphism can be larger than the Weyl group `BialgHom.weylGroup` of points
over `R`. The two agree if `B` has an `R`-algebra homomorphism to `R`, for instance
`B = R[t, t⁻¹]`.

## Main definitions

* `BialgHom.universalNormalizerCharacterHom`: the action of the points over `B` of the normalizer
  on the characters.

## Main results

* `BialgHom.mem_universalNormalizerPoints_iff_exists_conjugatesBy`: a point over `B` normalizes
  `D(X)` if and only if it acts through an automorphism of `X`.
* `BialgHom.universalNormalizerCharacterHom_eq_iff`: the characterization of its values.
* `BialgHom.universalNormalizerCharacterHom_eq_one_iff`: its kernel is the centralizer.
* `BialgHom.universalNormalizerCharacterHom_eq_one_iff_exists_mapDomain_eq`: if `D(X)` is its own
  centralizer, then the kernel consists of the points of `D(X)`.
* `BialgHom.universalNormalizerCharacterHom_universalNormalizerPointsMap`: naturality in `B`.
* `BialgHom.universalNormalizerCharacterHom_constantNormalizerPoint`: points over the base act as
  for `BialgHom.normalizerCharacterHom`.
* `BialgHom.range_universalNormalizerCharacterHom_of_algHom`: the image is the Weyl group if `B`
  has a homomorphism to `R`.

## References

* B. Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43, SMF, 2014, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), §21.1.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup WithConv
open scoped TensorProduct

namespace BialgHom

noncomputable section

section Existence

/-- A point `s` of a diagonalizable group satisfies `d(s) = l(s) r(s)`, for homomorphisms `d`, `l`
and `r` of its ring of values, if and only if all its values at characters satisfy this. -/
private theorem mapValue_eq_mul_iff {R X A C : Type*} [CommSemiring R] [CommGroup X]
    [CommSemiring A] [Algebra R A] [CommSemiring C] [Algebra R C] (d l r : A →ₐ[R] C)
    {s : WithConv (MonoidAlgebra R X →ₐ[R] A)} :
    AlgHom.mapValue d s = AlgHom.mapValue l s * AlgHom.mapValue r s ↔
      ∀ x, d (pointsMulEquiv s x) = l (pointsMulEquiv s x) * r (pointsMulEquiv s x) := by
  rw [← (pointsMulEquiv (R := R)).injective.eq_iff, map_mul, MonoidHom.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [_root_.mul_apply, pointsMulEquiv_mapValue, pointsMulEquiv_mapValue,
    pointsMulEquiv_mapValue, Units.ext_iff]
  simp [-pointsMulEquiv_apply]

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  {π : H →ₐc[R] MonoidAlgebra R X}

/-- Let `n t = s n` in `G(A)` for points `t` and `s` of a closed subgroup `D(X)`. If homomorphisms
`d`, `l` and `r` agree on `n` and `d(t) = l(t) r(t)`, then `d(s) = l(s) r(s)`. -/
private theorem mapValue_eq_mul_of_mul_eq (hπ : Function.Surjective π) {A C : Type*} [CommRing A]
    [Algebra R A] [CommRing C] [Algebra R C] (d l r : A →ₐ[R] C) {n : WithConv (H →ₐ[R] A)}
    {t s : WithConv (MonoidAlgebra R X →ₐ[R] A)} (h : n * π.mapDomain t = π.mapDomain s * n)
    (hl : AlgHom.mapValue l n = AlgHom.mapValue d n)
    (hr : AlgHom.mapValue r n = AlgHom.mapValue d n)
    (ht : AlgHom.mapValue d t = AlgHom.mapValue l t * AlgHom.mapValue r t) :
    AlgHom.mapValue d s = AlgHom.mapValue l s * AlgHom.mapValue r s := by
  have key (φ : A →ₐ[R] C) (hφ : AlgHom.mapValue φ n = AlgHom.mapValue d n) :
      AlgHom.mapValue d n * π.mapDomain (AlgHom.mapValue φ t) =
        π.mapDomain (AlgHom.mapValue φ s) * AlgHom.mapValue d n := by
    simpa only [map_mul, hφ, ← mapDomain_mapValue_apply] using congrArg (AlgHom.mapValue φ) h
  refine mapDomain_injective_of_surjective π hπ (mul_right_cancel (b := AlgHom.mapValue d n) ?_)
  rw [← key d rfl, ht, map_mul, ← mul_assoc, key l hl, mul_assoc, key r hr, ← mul_assoc, ← map_mul]

variable {B : Type*} [CommRing B] [Algebra R B]

/-- If `n t = s n` for the universal point `t` of a closed subgroup `D(X)` and some point `s` of
`D(X)` over `B[X]`, then `n` acts on `D(X)` through an endomorphism of the characters, when `B` has
connected spectrum. -/
private theorem exists_conjugatesBy_of_mul_eq [ConnectedSpace (PrimeSpectrum B)]
    (hπ : Function.Surjective π) {n : WithConv (H →ₐ[R] B)}
    {s : WithConv (MonoidAlgebra R X →ₐ[R] MonoidAlgebra B X)}
    (h : AlgHom.mapValue (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) n *
        π.mapDomain (groupLikePoint R B (.id X)) =
      π.mapDomain s * AlgHom.mapValue (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) n) :
    ∃ w : X →* X, π.ConjugatesBy n w := by
  -- The comultiplication of `B[X]` and the two inclusions `B[X] → B[X] ⊗ B[X]` are `B`-linear.
  let d := Bialgebra.comulAlgHom B (MonoidAlgebra B X)
  let l : MonoidAlgebra B X →ₐ[B] MonoidAlgebra B X ⊗[B] MonoidAlgebra B X :=
    Algebra.TensorProduct.includeLeft
  let r : MonoidAlgebra B X →ₐ[B] MonoidAlgebra B X ⊗[B] MonoidAlgebra B X :=
    Algebra.TensorProduct.includeRight
  have hB (φ : MonoidAlgebra B X →ₐ[B] MonoidAlgebra B X ⊗[B] MonoidAlgebra B X) :
      AlgHom.mapValue (φ.restrictScalars R)
          (AlgHom.mapValue (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) n) =
        AlgHom.mapValue (IsScalarTower.toAlgHom R B _) n := by
    have hφ : (φ.restrictScalars R).comp (IsScalarTower.toAlgHom R B (MonoidAlgebra B X)) =
        IsScalarTower.toAlgHom R B _ := AlgHom.ext fun b ↦ φ.commutes b
    rw [AlgHom.mapValue_mapValue, hφ]
  have hs := (mapValue_eq_mul_iff _ _ _).mp <| mapValue_eq_mul_of_mul_eq hπ
    (d.restrictScalars R) (l.restrictScalars R) (r.restrictScalars R) h
    ((hB l).trans (hB d).symm) ((hB r).trans (hB d).symm) <|
      (mapValue_eq_mul_iff _ _ _).mpr fun x ↦ by simp [d, l, r]
  -- The value of `s` at each character is a group-like unit of `B[X]`, that is, a character.
  have hg (x : X) : IsGroupLikeElem B (pointsMulEquiv s x : MonoidAlgebra B X) := by
    set y : MonoidAlgebra B X := ↑(pointsMulEquiv s x)
    have hc : CoalgebraStruct.comul (R := B) y = y ⊗ₜ[B] y := by
      simpa [d, l, r, -pointsMulEquiv_apply] using hs x
    refine ⟨?_, hc⟩
    -- The counit axiom gives `y = ε(y) y`, and `ε(y)` is a unit since `y` is.
    have h1 := congrArg (Coalgebra.counit (R := B)) (Coalgebra.eq_counit_smul_of_comul_eq_tmul hc)
    have hu : IsUnit (Coalgebra.counit (R := B) y) :=
      (pointsMulEquiv s x).isUnit.map (Bialgebra.counitAlgHom B (MonoidAlgebra B X))
    exact hu.mul_left_cancel (by simpa using h1.symm)
  let w : X →* X := (MonoidAlgebra.groupLikeEquiv (R := B)).toMonoidHom.comp
    { toFun x := ⟨_, hg x⟩
      map_one' := GroupLike.val_injective (by simp)
      map_mul' x y := GroupLike.val_injective (by simp) }
  have hw : s = groupLikePoint R B w := (pointsMulEquiv (R := R)).injective <| by
    ext x : 2
    rw [pointsMulEquiv_groupLikePoint_apply]
    exact (MonoidAlgebra.groupLikeEquiv_apply_eq_iff B ⟨_, hg x⟩ _).mp rfl
  exact ⟨w, conjugatesBy_iff_groupLikePoint.mpr (hw ▸ h)⟩

end Existence

universe u

variable {R H X : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  {π : H →ₐc[R] MonoidAlgebra R X} (hπ : Function.Surjective π)

include hπ in
/-- **Normalizing points act through automorphisms of the characters.** A point `n` of `G` over an
algebra `B` with connected spectrum normalizes the closed subgroup `D(X)`, after every extension of
`B`, if and only if it acts on `D(X)` through an automorphism of the character group. -/
theorem mem_universalNormalizerPoints_iff_exists_conjugatesBy {B : CommAlgCat.{u} R}
    [ConnectedSpace (PrimeSpectrum B)] {n : WithConv (H →ₐ[R] B)} :
    n ∈ π.universalNormalizerPoints B ↔ ∃ w : X ≃* X, π.ConjugatesBy n w.toMonoidHom := by
  refine ⟨fun hn ↦ ?_, fun ⟨w, hw⟩ ↦ hw.mem_universalNormalizerPoints⟩
  have : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have hex (m : WithConv (H →ₐ[R] B)) (hm : m ∈ π.universalNormalizerPoints B) :
      ∃ w : X →* X, π.ConjugatesBy m w := by
    obtain ⟨s, hs⟩ := (Subgroup.mem_normalizer_iff.mp ((π.mem_universalNormalizerPoints B m).mp hm
      (.of R (MonoidAlgebra B X)) (IsScalarTower.toAlgHom R B (MonoidAlgebra B X))) _).mp
        ⟨groupLikePoint R B (.id X), rfl⟩
    exact exists_conjugatesBy_of_mul_eq hπ (s := s) (mul_inv_eq_iff_eq_mul.mp hs.symm)
  obtain ⟨w, hw⟩ := hex n hn
  obtain ⟨v, hv⟩ := hex n⁻¹ (inv_mem hn)
  have h1 : v.comp w = .id X := (hw.mul hv).unique hπ (mul_inv_cancel n ▸ conjugatesBy_one)
  have h2 : w.comp v = .id X := (hv.mul hw).unique hπ (inv_mul_cancel n ▸ conjugatesBy_one)
  exact ⟨w.toMulEquiv v h1 h2, hw⟩

/-- The action of a point of the normalizer over an algebra `B` with connected spectrum on the
characters of `D(X)`. As for `BialgHom.normalizerCharacterHom`, the automorphism assigned to `n`
describes `t ↦ n⁻¹ t n`. -/
def universalNormalizerCharacterHom (B : CommAlgCat.{u} R) [ConnectedSpace (PrimeSpectrum B)] :
    π.universalNormalizerPoints B →* MulAut X :=
  have : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have hex (n : π.universalNormalizerPoints B) :=
    (mem_universalNormalizerPoints_iff_exists_conjugatesBy hπ).mp n⁻¹.property
  MonoidHom.mk' (fun n ↦ (hex n).choose) fun n m ↦ MulEquiv.toMonoidHom_injective <|
    (hex (n * m)).choose_spec.unique hπ <| by
      rw [mul_inv_rev, Subgroup.coe_mul, MulAut.mul_def, MulEquiv.toMonoidHom_eq_coe,
        MulEquiv.toMonoidHom_trans]
      exact (hex m).choose_spec.mul (hex n).choose_spec

section Points

variable {B : CommAlgCat.{u} R} [ConnectedSpace (PrimeSpectrum B)]

/-- The inverse of a normalizing point `n` acts on `D(X)` through the automorphism assigned to
`n`. -/
theorem conjugatesBy_inv_universalNormalizerCharacterHom (n : π.universalNormalizerPoints B) :
    π.ConjugatesBy (n : WithConv (H →ₐ[R] B))⁻¹
      (universalNormalizerCharacterHom hπ B n).toMonoidHom :=
  ((mem_universalNormalizerPoints_iff_exists_conjugatesBy hπ).mp n⁻¹.property).choose_spec

/-- A normalizing point `n` acts on `D(X)` through the automorphism assigned to `n⁻¹`. -/
theorem conjugatesBy_universalNormalizerCharacterHom (n : π.universalNormalizerPoints B) :
    π.ConjugatesBy (n : WithConv (H →ₐ[R] B))
      (universalNormalizerCharacterHom hπ B n⁻¹).toMonoidHom := by
  simpa using conjugatesBy_inv_universalNormalizerCharacterHom hπ n⁻¹

/-- The automorphism assigned to a normalizing point is determined by its action on `D(X)`. -/
theorem universalNormalizerCharacterHom_eq_iff {n : π.universalNormalizerPoints B}
    {w : MulAut X} : universalNormalizerCharacterHom hπ B n = w ↔
      π.ConjugatesBy (n : WithConv (H →ₐ[R] B))⁻¹ w.toMonoidHom := by
  have : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have h := conjugatesBy_inv_universalNormalizerCharacterHom hπ n
  exact ⟨fun hw ↦ hw ▸ h, fun hw ↦ MulEquiv.toMonoidHom_injective (h.unique hπ hw)⟩

/-- A normalizing point acts trivially on the characters if and only if it is a point of the
centralizer of `D(X)`. -/
theorem universalNormalizerCharacterHom_eq_one_iff {n : π.universalNormalizerPoints B} :
    universalNormalizerCharacterHom hπ B n = 1 ↔
      (n : WithConv (H →ₐ[R] B)) ∈ π.centralizerPointsSubgroup B := by
  rw [universalNormalizerCharacterHom_eq_iff, ← inv_mem_iff,
    ← conjugatesBy_id_iff_mem_centralizerPointsSubgroup, MulAut.one_def,
    MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_refl]

/-- The points of `D(X)` act trivially on the characters. -/
theorem universalNormalizerCharacterHom_eq_one_of_mapDomain_eq {n : π.universalNormalizerPoints B}
    {t : WithConv (MonoidAlgebra R X →ₐ[R] B)} (ht : π.mapDomain t = n) :
    universalNormalizerCharacterHom hπ B n = 1 := by
  rw [universalNormalizerCharacterHom_eq_iff, ← ht, ← map_inv, MulAut.one_def,
    MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_refl]
  exact conjugatesBy_mapDomain _

/-- If `D(X)` is its own centralizer, then a point of the normalizer acts trivially on the
characters if and only if it is a point of `D(X)`. -/
theorem universalNormalizerCharacterHom_eq_one_iff_exists_mapDomain_eq
    (hZ : centralizerHopfIdeal π = HopfIdeal.kerOfSurjective π hπ)
    {n : π.universalNormalizerPoints B} :
    universalNormalizerCharacterHom hπ B n = 1 ↔
      ∃ t : WithConv (MonoidAlgebra R X →ₐ[R] B), π.mapDomain t = n := by
  rw [universalNormalizerCharacterHom_eq_one_iff, centralizerPointsSubgroup, hZ,
    HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range π hπ, MonoidHom.mem_range]

/-- **Naturality in the coefficients.** The action on the characters of a normalizing point does not
change under a homomorphism of the algebra of values. -/
@[simp]
theorem universalNormalizerCharacterHom_universalNormalizerPointsMap {C : CommAlgCat.{u} R}
    [ConnectedSpace (PrimeSpectrum C)] (φ : B →ₐ[R] C) (n : π.universalNormalizerPoints B) :
    universalNormalizerCharacterHom hπ C (universalNormalizerPointsMap π φ n) =
      universalNormalizerCharacterHom hπ B n := by
  rw [universalNormalizerCharacterHom_eq_iff, coe_universalNormalizerPointsMap, ← map_inv]
  exact (conjugatesBy_inv_universalNormalizerCharacterHom hπ n).mapValue φ

end Points

section WeylGroup

variable [ConnectedSpace (PrimeSpectrum R)]

/-- For points over the base, the action on the characters is `BialgHom.normalizerCharacterHom`. -/
theorem universalNormalizerCharacterHom_base (n : normalizerPoints π hπ) :
    universalNormalizerCharacterHom hπ (.of R R)
        ⟨n, (universalNormalizerPoints_base_eq_normalizerPoints π hπ).ge n.property⟩ =
      normalizerCharacterHom π hπ n := by
  rw [universalNormalizerCharacterHom_eq_iff]
  simpa using conjugatesBy_normalizerCharacterHom hπ n⁻¹

/-- A constant point acts on the characters as over the base. -/
@[simp]
theorem universalNormalizerCharacterHom_constantNormalizerPoint {B : CommAlgCat.{u} R}
    [ConnectedSpace (PrimeSpectrum B)] (g : normalizerPoints π hπ) :
    universalNormalizerCharacterHom hπ B (constantNormalizerPoint hπ B g) =
      normalizerCharacterHom π hπ g := by
  rw [universalNormalizerCharacterHom_eq_iff, coe_constantNormalizerPoint, ← map_inv]
  simpa using (conjugatesBy_normalizerCharacterHom hπ g⁻¹).mapValue (Algebra.ofId R B)

variable (B : CommAlgCat.{u} R) [ConnectedSpace (PrimeSpectrum B)]

/-- Every element of the Weyl group is the action of a point over `B`, namely of a point over
the base. -/
theorem weylGroup_le_range_universalNormalizerCharacterHom :
    weylGroup π hπ ≤ (universalNormalizerCharacterHom hπ B).range := by
  intro w hw
  obtain ⟨g, hg⟩ := (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mp hw
  exact ⟨constantNormalizerPoint hπ B g,
    (universalNormalizerCharacterHom_constantNormalizerPoint hπ g).trans hg⟩

/-- **The Weyl group for points over an augmented algebra.** If `B` has a homomorphism to the base,
then the points over `B` of the normalizer act on the characters through the Weyl group. -/
theorem range_universalNormalizerCharacterHom_of_algHom (e : B →ₐ[R] R) :
    (universalNormalizerCharacterHom hπ B).range = weylGroup π hπ := by
  refine le_antisymm ?_ (weylGroup_le_range_universalNormalizerCharacterHom hπ B)
  rintro _ ⟨n, rfl⟩
  exact (mem_weylGroup_iff_exists_conjugatesBy π hπ).mpr
    ⟨_, (conjugatesBy_inv_universalNormalizerCharacterHom hπ n).mapValue e⟩

end WeylGroup

end

end BialgHom
