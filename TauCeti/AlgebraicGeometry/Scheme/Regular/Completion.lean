/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.AlgebraicGeometry.Scheme.Regular.Specializes
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap
import TauCeti.RingTheory.RegularLocalRing.Flat

/-!
# Regularity and base change to the completion

Let `R → R'` be a flat ring map and `I` an ideal of `R` such that `R ⧸ I → R' ⧸ I R'` is
surjective; the main example is the completion `R' = R̂` of a Noetherian local ring `R` at its
maximal ideal `I`. Let `X` be a scheme over `Spec R` and `Y = X ×_R R'`, with projection
`p : Y ⟶ X`. At a point `y` of `Y` lying over `V(I) ⊆ Spec R`, the local ring of `Y` is regular if
and only if the local ring of `X` at `p y` is
(`AlgebraicGeometry.Scheme.Hom.isRegularLocalRing_stalk_pullback_iff`). Indeed, on an affine open
`Spec A` of `X` with preimage `Spec (A ⊗[R] R')`, the map `A ⧸ I A → (A ⊗[R] R') ⧸ I (A ⊗[R] R')`
is surjective (`Ideal.quotientMap_tensorProduct_surjective`). So if `Q` is the prime at `y` and
`P` the prime of `A` below it, the maximal ideal of `A_P` generates that of `(A ⊗[R] R')_Q`
(`Ideal.map_maximalIdeal_localization_eq_of_quotientMap_surjective`), and the flat local
homomorphism `A_P → (A ⊗[R] R')_Q` preserves and reflects regularity
(`TauCeti.isRegularLocalRing_iff_of_flat_of_map_maximalIdeal_eq`).

For a scheme `X` universally closed and locally of finite type over a Noetherian local ring `A`, for
instance a proper one, `X` is regular if and only if its base change to the completion `Â` is
(`AlgebraicGeometry.Scheme.Hom.isRegular_pullback_adicCompletion_iff`). The closed points of the
base change lie over the closed point of `Spec Â`, hence over the closed point of `Spec A`, and
regularity can be checked at closed points
(`TauCeti.AlgebraicGeometry.IsRegular.of_forall_isClosed`); conversely, regularity descends along
the faithfully flat projection. This is Stacks, Lemma 54.11.2 (0BG6). In Lipman's resolution of
two-dimensional schemes by normalized blowups, it identifies the regularity of a normalized blowup
of a local ring with that of the corresponding normalized blowup of its completion.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isRegularLocalRing_stalk_pullback_iff`: along a flat base change
  `R → R'` which is surjective modulo `I`, the local rings over `V(I)` of the base change are
  regular exactly when the corresponding local rings of `X` are.
* `AlgebraicGeometry.Scheme.Hom.isRegular_pullback_adicCompletion_iff`: a scheme universally closed
  and locally of finite type over a Noetherian local ring is regular if and only if its base change
  to the completion is.

## References

* [Stacks Project, Lemma 54.11.2 (0BG6)](https://stacks.math.columbia.edu/tag/0BG6).
* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
-/

public section

open CategoryTheory Limits IsLocalRing TensorProduct TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] [Module.Flat R R']
  {I : Ideal R}

/-- The affine case of `isRegularLocalRing_stalk_pullback_iff`, for `X = Spec A`. -/
private theorem isRegularLocalRing_stalk_pullback_Spec_iff {A : Type u} [CommRing A]
    (f : Spec (.of A) ⟶ Spec (.of R))
    (hI : Function.Surjective
      (Ideal.quotientMap (I.map (algebraMap R R')) (algebraMap R R') Ideal.le_comap_map))
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) : Scheme.{u}))
    (hy : I ≤ (f (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) y)).asIdeal)
    [IsNoetherianRing ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap R R')))).presheaf.stalk
      y)] :
    IsRegularLocalRing ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap R R')))).presheaf.stalk
      y) ↔ IsRegularLocalRing ((Spec (.of A)).presheaf.stalk
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) y)) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = f := ⟨Spec.preimage f, Spec.map_preimage f⟩
  let : Algebra R A := φ.hom.toAlgebra
  -- Identify the pullback with `Spec (A ⊗[R] R')`, and `y` with a prime `Q` of `A ⊗[R] R'`.
  let e : pullback (Spec.map φ) (Spec.map (CommRingCat.ofHom (algebraMap R R'))) ≅
      Spec (.of (A ⊗[R] R')) := pullbackSpecIso R A R'
  have he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] R'))) =
      pullback.fst (Spec.map φ) (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    pullbackSpecIso_hom_fst' R A R'
  have hfst : pullback.fst (Spec.map φ) (Spec.map (CommRingCat.ofHom (algebraMap R R'))) y =
      Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] R'))) (e.hom y) := by
    rw [← he, Scheme.Hom.comp_apply]
  have := isNoetherianRing_of_ringEquiv _
    ((asIso (e.hom.stalkMap y)).symm.commRingCatIsoToRingEquiv.trans
      (Spec.stalkIso _ (e.hom y)).commRingCatIsoToRingEquiv)
  refine (isRegularLocalRing_stalk_iff_of_isOpenImmersion e.hom y).symm.trans ?_
  rw [hfst]
  refine (isRegularLocalRing_stalk_Spec_iff _ _).trans
    (Iff.trans ?_ (isRegularLocalRing_stalk_Spec_iff (.of A) _).symm)
  rw [hfst] at hy
  -- By `Spec.map_apply`, the points of `Spec A` and `Spec R` below `e.hom y` are its contractions.
  have hmap {S T : CommRingCat.{u}} (ψ : S ⟶ T) (x : Spec T) :
      (Spec.map ψ x).asIdeal = x.asIdeal.comap ψ.hom :=
    (congrArg PrimeSpectrum.asIdeal (Spec.map_apply ψ x)).trans (PrimeSpectrum.comap_asIdeal _ _)
  simp only [hmap, CommRingCat.hom_ofHom] at hy
  set Q := (e.hom y).asIdeal
  set P := Q.comap (algebraMap A (A ⊗[R] R'))
  have : Q.IsPrime := (e.hom y).isPrime
  have : P.IsPrime := Ideal.IsPrime.comap _
  have : Q.LiesOver P := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver P Q
  have : Module.Flat (Localization.AtPrime P) (Localization.AtPrime Q) :=
    RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance) Q P
      Ideal.LiesOver.over
  -- `Q` contains `I (A ⊗[R] R')`, and `A ⧸ I A → (A ⊗[R] R') ⧸ I (A ⊗[R] R')` is surjective.
  have hQ : (I.map (algebraMap R A)).map (algebraMap A (A ⊗[R] R')) ≤ Q :=
    Ideal.map_le_iff_le_comap.mpr (Ideal.map_le_iff_le_comap.mpr hy)
  -- The prime of `Spec A` below `e.hom y` is `P` by `hmap`. The `CommRing` instance on the
  -- localization depends on the prime, so the goal is restated by `change` instead of `rw`.
  change IsRegularLocalRing (Localization.AtPrime Q) ↔ IsRegularLocalRing (Localization.AtPrime P)
  exact isRegularLocalRing_iff_of_flat_of_map_maximalIdeal_eq
    (Ideal.map_maximalIdeal_localization_eq_of_quotientMap_surjective
      (Ideal.quotientMap_tensorProduct_surjective hI) P Q hQ)

/-- **Regularity at points over the closed fibre of a base change.** Let `R → R'` be flat with
`R ⧸ I → R' ⧸ I R'` surjective, for instance the completion of a Noetherian local ring `R` at its
maximal ideal `I`, and let `X` be a scheme over `R`. At a point `y` of `Y = X ×_R R'` lying over
`V(I)`, with `𝒪_{Y,y}` Noetherian, the local ring of `Y` at `y` is regular if and only if the
local ring of `X` at the image of `y` is. -/
@[stacks 0BG6 "(2), for any flat base change surjective modulo `I`"]
theorem isRegularLocalRing_stalk_pullback_iff {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (hI : Function.Surjective
      (Ideal.quotientMap (I.map (algebraMap R R')) (algebraMap R R') Ideal.le_comap_map))
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) : Scheme.{u}))
    (hy : I ≤ (f (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) y)).asIdeal)
    [IsNoetherianRing ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap R R')))).presheaf.stalk
      y)] :
    IsRegularLocalRing ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap R R')))).presheaf.stalk
      y) ↔ IsRegularLocalRing
        (X.presheaf.stalk (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) y)) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  -- Reduce to an affine open `Spec A` of `X` and the open of `Y` above it.
  let 𝒰 := X.affineOpenCover.openCover
  let 𝒱 := Scheme.Pullback.openCoverOfLeft 𝒰 f g
  obtain ⟨i, y', hy'⟩ := 𝒱.exists_eq y
  let A : Type u := X.affineOpenCover.X i
  let : CommRing A := inferInstanceAs (CommRing (X.affineOpenCover.X i))
  let j : Spec (.of A) ⟶ X := 𝒰.f i
  have : IsOpenImmersion j := 𝒰.map_prop i
  let k : pullback (j ≫ f) g ⟶ pullback f g := 𝒱.f i
  have : IsOpenImmersion k := 𝒱.map_prop i
  obtain ⟨z, rfl⟩ : ∃ z : (pullback (j ≫ f) g : Scheme.{u}), k z = y := ⟨y', hy'⟩
  have hfst : pullback.fst f g (k z) = j (pullback.fst (j ≫ f) g z) := by
    -- `k` is the `pullback.map` of `Scheme.Pullback.openCoverOfLeft_f`, a `pullback.lift`.
    have hk : k ≫ pullback.fst f g = pullback.fst (j ≫ f) g ≫ j :=
      (congrArg (· ≫ pullback.fst f g) (Scheme.Pullback.openCoverOfLeft_f 𝒰 f g i)).trans
        (pullback.lift_fst _ _ _)
    rw [← Scheme.Hom.comp_apply, hk, Scheme.Hom.comp_apply]
  have : IsNoetherianRing ((pullback (j ≫ f) g).presheaf.stalk z) :=
    isNoetherianRing_of_ringEquiv ((pullback f g).presheaf.stalk (k z))
      (asIso (k.stalkMap z)).commRingCatIsoToRingEquiv
  -- Restate the goal and `hy` with the local names `g` and `k` for `Spec R' ⟶ Spec R` and the
  -- chart `𝒱.f i`, so that `hfst` rewrites them.
  change IsRegularLocalRing ((pullback f g).presheaf.stalk (k z)) ↔
    IsRegularLocalRing (X.presheaf.stalk (pullback.fst f g (k z)))
  change I ≤ (f (pullback.fst f g (k z))).asIdeal at hy
  rw [hfst] at hy ⊢
  rw [isRegularLocalRing_stalk_iff_of_isOpenImmersion k z,
    isRegularLocalRing_stalk_iff_of_isOpenImmersion j]
  exact isRegularLocalRing_stalk_pullback_Spec_iff (j ≫ f) hI z hy

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- **Regularity is unchanged by base change to the completion** (Stacks, Lemma 54.11.2 (0BG6)).
Let `X` be universally closed and locally of finite type over a Noetherian local ring `A`, for
instance proper. Then `X` is regular if and only if its base change `X ×_A Â` to the completion of
`A` at its maximal ideal is. -/
@[stacks 0BG6 "(3), for universally closed instead of proper"]
theorem isRegular_pullback_adicCompletion_iff {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    [UniversallyClosed f] [LocallyOfFiniteType f] :
    IsRegular (pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap A (AdicCompletion (maximalIdeal A) A))))) ↔
      IsRegular X := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap A (AdicCompletion (maximalIdeal A) A)))
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f g)
  have hg : Flat g ∧ Surjective g := (flat_and_surjective_SpecMap_iff _).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have := hg.1
  have := hg.2
  refine ⟨fun _ ↦ IsRegular.of_flat_of_surjective (pullback.fst f g), fun _ ↦ ?_⟩
  refine IsRegular.of_forall_isClosed fun y hy ↦ ?_
  -- A closed point `y` lies over the closed point of `Spec Â`, hence over that of `Spec A`.
  have hclosed : IsClosed {pullback.snd f g y} := by
    simpa using (pullback.snd f g).isClosedMap _ hy
  have hmax : (pullback.snd f g y).asIdeal = maximalIdeal _ :=
    IsLocalRing.eq_maximalIdeal ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hclosed)
  have hy : maximalIdeal A ≤ (f (pullback.fst f g y)).asIdeal := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    rw [(congrArg PrimeSpectrum.asIdeal (Spec.map_apply _ (pullback.snd f g y))).trans
      (PrimeSpectrum.comap_asIdeal _ _), hmax, CommRingCat.hom_ofHom]
    exact Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le _)
  exact (isRegularLocalRing_stalk_pullback_iff f
    (AdicCompletion.quotientMap_algebraMap_bijective_one (IsNoetherian.noetherian _)).2 y hy).mpr
    inferInstance

end AlgebraicGeometry.Scheme.Hom
