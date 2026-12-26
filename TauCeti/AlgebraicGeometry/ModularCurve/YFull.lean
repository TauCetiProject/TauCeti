/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
public import TauCeti.CategoryTheory.Yoneda
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Lifts
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Smooth
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Basic
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility

/-!
# The fine moduli scheme `Y_full(N)` of naive `[Γ(N)]`-structures

For `N ≥ 3` and every scheme `B`, the naive moduli problem `[Γ(N)]` over `Ell/B`
(`ModuliProblem.gammaNaive`), whose level structures on an elliptic curve `E/S` are the pairs
`(P, Q)` of `N`-torsion points forming a basis of `E[N]` in every geometric fibre, is represented by
an elliptic curve over a scheme `Y_full(N)`, affine and smooth of relative dimension one over `B`
(`ModuliProblem.exists_representableBy_gammaNaive`). The object is `EllObj.yFull`; no Weil pairing
is fixed, so its geometric fibres over `B` are in general disconnected.

The construction does not descend elliptic curves from a cover.

* For `N ≥ 4` invertible on `B`, forgetting `P` is a morphism `[Γ(N)] ⟶ [Γ₁(N)]` to a problem
  represented by `Y₁(N)`. Hence `[Γ(N)]` is represented by the scheme over `Y₁(N)` of points `P`
  completing the universal point `Q` to a naive `[Γ(N)]`-structure
  (`ModuliProblem.RelRepData.liftsRepresentableBy`). It is finite étale over `Y₁(N)`, because
  `[Γ(N)]` and `[Γ₁(N)]` are finite étale over `Ell/B`.
* For `N = 3` the universal object is the universal level-three normal form
  (`ModuliProblem.gammaNaiveThreeRepresentableBy`).
* Over an arbitrary `B`, a naive `[Γ(N)]`-structure exists only over schemes on which `N` is
  invertible. So the object representing the problem over the open subscheme `B[1/N]`, whose
  inclusion into `B` is affine, represents it over `B`
  (`ModuliProblem.gammaNaiveRepresentableByOfBasicOpen`).

## Main definitions

* `TauCeti.AlgebraicGeometry.EllObj.yFull B N h3`: the scheme `Y_full(N)` over `B`, for `N ≥ 3`,
  with its universal elliptic curve.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveRepresentableBy`: it represents the naive
  problem `[Γ(N)]`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaRepresentableBy`: it represents the Drinfeld problem
  `[Γ(N)]` when `N` is invertible on `B`.
* `TauCeti.AlgebraicGeometry.EllObj.yFullToYOne`: the projection `Y_full(N) ⟶ Y₁(N)` which keeps the
  second point, for `N ≥ 4`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.exists_representableBy_gammaNaive`: for `N ≥ 3`, the
  naive problem `[Γ(N)]` is represented by an object affine and smooth of relative dimension one
  over `B`.
* `TauCeti.AlgebraicGeometry.EllObj.isAffineHom_yFull_structureMap` and
  `TauCeti.AlgebraicGeometry.EllObj.smoothOfRelativeDimension_one_yFull_structureMap`: the scheme
  `Y_full(N)` is affine and smooth of relative dimension one over `B`.
* `TauCeti.AlgebraicGeometry.EllObj.yFullIsoPullback`: the formation of `Y_full(N)` commutes with
  base change in `B`.
* `TauCeti.AlgebraicGeometry.EllObj.yFullToYOne_eq_comp_pullbackHom`: the projection
  `Y_full(N) ⟶ Y₁(N)` comes from the one over `B[1/N]`.
* `TauCeti.AlgebraicGeometry.EllObj.etale_yFullToYOne_base` and
  `TauCeti.AlgebraicGeometry.EllObj.isFinite_yFullToYOne_base`: the projection
  `Y_full(N) ⟶ Y₁(N)` is étale, and it is finite when `N` is invertible on `B`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 3.7.1 and Corollary 4.7.2 (the representability of
  `[Γ(N)]` for `N ≥ 3`, by a smooth affine curve over `ℤ[1/N]`).
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, in *Modular Functions
  of One Variable II*, Lecture Notes in Mathematics 349, Springer, 1973, Chapter IV.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {B : Scheme.{u}} {N : ℕ}

namespace ModuliProblem

/-! ### Reduction to a base on which `N` is invertible -/

section BasicOpen

variable [NeZero N]

/-- An elliptic curve over a `B`-scheme `S` with a naive `[Γ(N)]`-structure lives over the open
subscheme `B[1/N]`: the structure morphism `S ⟶ B` factors through it. -/
theorem exists_comp_basicOpen_ι_eq_structureMap_of_gammaNaive {X : EllObj B}
    (α : (gammaNaive B N).obj (op X)) :
    ∃ s : X.base ⟶ B.basicOpen (N : Γ(B, ⊤)),
      s ≫ (B.basicOpen (N : Γ(B, ⊤))).ι = X.structureMap := by
  refine ⟨IsOpenImmersion.lift (B.basicOpen (N : Γ(B, ⊤))).ι X.structureMap ?_,
    IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.mem_basicOpen_natCast_iff,
    ← X.structureMap.natCast_residueField_ne_zero_iff]
  exact (naiveLevelEquiv X α).property.natCast_residueField_ne_zero x

/-- **The fine moduli scheme of naive `[Γ(N)]`-structures lives over `B[1/N]`**: an object which
represents the problem over the open subscheme `B[1/N]` also represents it over `B`. -/
noncomputable def gammaNaiveRepresentableByOfBasicOpen
    {X : EllObj (B.basicOpen (N : Γ(B, ⊤))).toScheme}
    (R : (gammaNaive (B.basicOpen (N : Γ(B, ⊤))) N).RepresentableBy X) :
    (gammaNaive B N).RepresentableBy ((EllObj.map (B.basicOpen (N : Γ(B, ⊤))).ι).obj X) :=
  .ofFull (fun _ ⟨α⟩ ↦
      (EllObj.essImage_map_iff _).mpr (exists_comp_basicOpen_ι_eq_structureMap_of_gammaNaive α))
    (R.ofIso (naiveLevelRestrictIso _).symm)

/-- On elliptic curves over schemes over `B[1/N]`, the representation
`gammaNaiveRepresentableByOfBasicOpen R` is `R`. -/
@[simp]
theorem gammaNaiveRepresentableByOfBasicOpen_homEquiv_map
    {X Y : EllObj (B.basicOpen (N : Γ(B, ⊤))).toScheme}
    (R : (gammaNaive (B.basicOpen (N : Γ(B, ⊤))) N).RepresentableBy X) (k : Y ⟶ X) :
    (gammaNaiveRepresentableByOfBasicOpen R).homEquiv
        ((EllObj.map (B.basicOpen (N : Γ(B, ⊤))).ι).map k) =
      (naiveLevelRestrictIso _).inv.app (op Y) (R.homEquiv k) :=
  -- the forward map of `(naiveLevelRestrictIso _).symm` is the inverse map, by `Iso.symm_hom`
  (Functor.RepresentableBy.ofFull_homEquiv_map _ _ k).trans
    (Functor.RepresentableBy.ofIso_homEquiv_apply _ _ k)

end BasicOpen

/-! ### Representability of `[Γ(N)]` -/

/-- Where `N` is invertible, the scheme of points `P` completing a given naive `[Γ₁(N)]`-structure
`Q` to a naive `[Γ(N)]`-structure `(P, Q)` is finite étale over the base. -/
private theorem isFinite_and_etale_lifts_gammaNaive [NeZero N]
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) {X : EllObj B} (β : (gammaOneNaive B N).obj (op X)) :
    IsFinite (gammaNaiveRelRepData.lifts gammaOneNaiveRelRepData
        (gammaNaiveToGammaOneNaive B N) β).hom ∧
      Etale (gammaNaiveRelRepData.lifts gammaOneNaiveRelRepData
        (gammaNaiveToGammaOneNaive B N) β).hom := by
  have hfin : IsFinite (gammaOneNaiveRelRepData.rep X).hom :=
    (RelRepData.hasProperty_iff _).mp (hasProperty_isFinite_gammaOneNaiveRelRepData hN) X
  exact ⟨RelRepData.lifts_hom_mem _ _ _ _ (W := @IsFinite) (W' := @IsSeparated)
      ((RelRepData.hasProperty_iff _).mp (hasProperty_isFinite_gammaNaiveRelRepData hN) X)
      inferInstance,
    RelRepData.lifts_hom_mem _ _ _ _ (W := @Etale) (W' := @Etale)
      ((RelRepData.hasProperty_iff _).mp hasProperty_etale_gammaNaiveRelRepData X)
      ((RelRepData.hasProperty_iff _).mp (hasProperty_etale_gammaOneNaiveRelRepData hN) X)⟩

variable (B N) in
/-- **The naive problem `[Γ(N)]` is representable for `N ≥ 3`** (Katz–Mazur, Corollary 4.7.2). Over
every scheme `B`, the naive moduli problem `[Γ(N)]` is represented by an elliptic curve over a
scheme which is affine and smooth of relative dimension one over `B`. -/
theorem exists_representableBy_gammaNaive (h3 : 3 ≤ N) :
    ∃ X : EllObj B, Nonempty ((gammaNaive B N).RepresentableBy X) ∧
      IsAffineHom X.structureMap ∧ SmoothOfRelativeDimension 1 X.structureMap := by
  obtain rfl | h4 := h3.eq_or_lt
  · exact ⟨_, ⟨gammaNaiveThreeRepresentableBy B⟩, inferInstance, inferInstance⟩
  · have : NeZero N := ⟨by omega⟩
    -- over `B[1/N]`, complete the universal point over `Y₁(N)` to a naive `[Γ(N)]`-structure
    have hN := Scheme.natCast_residueField_basicOpen_natCast_ne_zero (n := N) (X := B)
    let U := EllObj.yOne (B.basicOpen (N : Γ(B, ⊤))) N
    let R := gammaOneNaiveRepresentableBy (B := B.basicOpen (N : Γ(B, ⊤))) h4
    let Z := gammaNaiveRelRepData.lifts gammaOneNaiveRelRepData
      (gammaNaiveToGammaOneNaive _ N) (R.homEquiv (𝟙 U))
    obtain ⟨hfin, het⟩ : IsFinite Z.hom ∧ Etale Z.hom := isFinite_and_etale_lifts_gammaNaive hN _
    have haff : IsAffineHom U.structureMap := EllObj.isAffineHom_yOne_structureMap _ N hN
    have hsm : SmoothOfRelativeDimension 1 U.structureMap :=
      EllObj.smoothOfRelativeDimension_one_yOne_structureMap _ N hN h4
    refine ⟨_, ⟨gammaNaiveRepresentableByOfBasicOpen
      (gammaNaiveRelRepData.liftsRepresentableBy gammaOneNaiveRelRepData
        (gammaNaiveToGammaOneNaive _ N) R)⟩, ?_, ?_⟩ <;>
      rw [EllObj.map_obj_structureMap, EllObj.baseChangeFunctor_obj_structureMap]
    -- the sources `Z.left` and `(U.baseChangeFunctor.obj Z).base` agree by definition, and so do
    -- the relative dimensions `0 + 1 + 0` and `1`
    · exact inferInstanceAs
        (IsAffineHom ((Z.hom ≫ U.structureMap) ≫ (B.basicOpen (N : Γ(B, ⊤))).ι))
    · exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1 + 0)
        ((Z.hom ≫ U.structureMap) ≫ (B.basicOpen (N : Γ(B, ⊤))).ι))

end ModuliProblem

/-! ### The fine moduli scheme `Y_full(N)` -/

namespace EllObj

variable (B N) in
/-- **The fine moduli scheme `Y_full(N)`** over `B` for `N ≥ 3`, with its universal elliptic curve:
an object of `Ell/B` representing the naive moduli problem `[Γ(N)]`
(`ModuliProblem.gammaNaiveRepresentableBy`). It is chosen among the representing objects, which are
canonically isomorphic, so it should only be used through its universal property. -/
noncomputable def yFull (h3 : 3 ≤ N) : EllObj B :=
  (ModuliProblem.exists_representableBy_gammaNaive B N h3).choose

variable (B) in
/-- `Y_full(N)` is affine over `B`. -/
instance isAffineHom_yFull_structureMap (h3 : 3 ≤ N) : IsAffineHom (yFull B N h3).structureMap :=
  (ModuliProblem.exists_representableBy_gammaNaive B N h3).choose_spec.2.1

variable (B) in
/-- `Y_full(N)` is smooth of relative dimension one over `B`. -/
instance smoothOfRelativeDimension_one_yFull_structureMap (h3 : 3 ≤ N) :
    SmoothOfRelativeDimension 1 (yFull B N h3).structureMap :=
  (ModuliProblem.exists_representableBy_gammaNaive B N h3).choose_spec.2.2

/-- `Y_full(N)` is an affine scheme when `B` is, for example for `B = Spec ℤ`. -/
instance isAffine_yFull_base [IsAffine B] (h3 : 3 ≤ N) : IsAffine (yFull B N h3).base :=
  isAffine_of_isAffineHom (yFull B N h3).structureMap

end EllObj

namespace ModuliProblem

variable (B) in
/-- **`Y_full(N)` represents the naive problem `[Γ(N)]`** for `N ≥ 3`: arrows `X ⟶ Y_full(N)` of
`Ell/B` correspond to the naive `[Γ(N)]`-structures on `X`. -/
noncomputable def gammaNaiveRepresentableBy (h3 : 3 ≤ N) :
    (gammaNaive B N).RepresentableBy (EllObj.yFull B N h3) :=
  (exists_representableBy_gammaNaive B N h3).choose_spec.1.some

/-- For `N ≥ 3` invertible on `B`, the scheme `Y_full(N)` also represents the problem `[Γ(N)]` of
Drinfeld bases of the `N`-torsion. -/
noncomputable def gammaRepresentableBy [NeZero N] (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (h3 : 3 ≤ N) : (gamma B N).RepresentableBy (EllObj.yFull B N h3) :=
  (gammaNaiveRepresentableBy B h3).ofIso (gammaIsoGammaNaive B N hN).symm

/-- An arrow to `Y_full(N)` classifies the Drinfeld basis given by the naive `[Γ(N)]`-structure
which it classifies. -/
@[simp]
theorem gammaRepresentableBy_homEquiv [NeZero N] (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (h3 : 3 ≤ N) {X : EllObj B} (f : X ⟶ EllObj.yFull B N h3) :
    (gammaRepresentableBy hN h3).homEquiv f =
      (gammaNaiveToGamma B N).app (op X) ((gammaNaiveRepresentableBy B h3).homEquiv f) := by
  rw [gammaRepresentableBy, Functor.RepresentableBy.ofIso_homEquiv_apply, Iso.symm_hom,
    gammaIsoGammaNaive_inv]

end ModuliProblem

namespace EllObj

open ModuliProblem

/-- **`Y_full(N)` commutes with base change**: for `p : B' ⟶ B`, the scheme `Y_full(N)` over `B'`
with its universal curve is the base change along `p` of the one over `B`. -/
noncomputable def yFullIsoPullback {B' : Scheme.{u}} (p : B' ⟶ B) (h3 : 3 ≤ N) :
    yFull B' N h3 ≅ (yFull B N h3).pullback p :=
  (gammaNaiveRepresentableBy B' h3).uniqueUpToIso
    ((restrictRepresentableBy p (gammaNaiveRepresentableBy B h3)).ofIso (naiveLevelRestrictIso p))

/-- The arrow from `Y_full(N)` over `B'` to `Y_full(N)` over `B` given by `yFullIsoPullback`
classifies the universal naive `[Γ(N)]`-structure over `B'`, regarded as a structure in `Ell/B`. -/
theorem homEquiv_yFullIsoPullback_hom_comp {B' : Scheme.{u}} (p : B' ⟶ B) (h3 : 3 ≤ N) :
    (gammaNaiveRepresentableBy B h3).homEquiv
        ((map p).map (yFullIsoPullback p h3).hom ≫ (yFull B N h3).pullbackHom p) =
      (naiveLevelRestrictIso p).inv.app _ ((gammaNaiveRepresentableBy B' h3).homEquiv (𝟙 _)) := by
  rw [homEquiv_map_comp_pullbackHom p _ (naiveLevelRestrictIso p), yFullIsoPullback,
    Functor.RepresentableBy.homEquiv_uniqueUpToIso_hom]

/-! ### The projection to `Y₁(N)` -/

variable [NeZero N] (h4 : 4 ≤ N)

variable (B) in
/-- **The projection `Y_full(N) ⟶ Y₁(N)`** for `N ≥ 4`, sending a naive `[Γ(N)]`-structure `(P, Q)`
to the point `Q` of exact order `N` (`homEquiv_comp_yFullToYOne`). -/
noncomputable def yFullToYOne : yFull B N (by omega) ⟶ yOne B N :=
  (gammaNaiveRepresentableBy B _).homOfNatTrans (gammaOneNaiveRepresentableBy h4)
    (gammaNaiveToGammaOneNaive B N)

/-- If the arrow `f : X ⟶ Y_full(N)` classifies the naive `[Γ(N)]`-structure `(P, Q)`, then its
composite with the projection to `Y₁(N)` classifies the point `Q`. -/
@[simp]
theorem homEquiv_comp_yFullToYOne {X : EllObj B} (f : X ⟶ yFull B N (by omega)) :
    (gammaOneNaiveRepresentableBy h4).homEquiv (f ≫ yFullToYOne B h4) =
      (gammaNaiveToGammaOneNaive B N).app (op X) ((gammaNaiveRepresentableBy B _).homEquiv f) :=
  Functor.RepresentableBy.homEquiv_comp_homOfNatTrans _ _ _ _

/-- **The projection `Y_full(N) ⟶ Y₁(N)` comes from `B[1/N]`.** Up to the comparison of `Y_full(N)`
over `B` with `Y_full(N)` over `B[1/N]`, it is the projection over `B[1/N]`, from `Y_full(N)` to the
base change of `Y₁(N)`, followed by the projection of this base change to `Y₁(N)`. -/
theorem yFullToYOne_eq_comp_pullbackHom :
    yFullToYOne B h4 =
      ((gammaNaiveRepresentableBy B _).uniqueUpToIso (gammaNaiveRepresentableByOfBasicOpen
          (gammaNaiveRepresentableBy (B.basicOpen (N : Γ(B, ⊤))) (by omega)))).hom ≫
        (map (B.basicOpen (N : Γ(B, ⊤))).ι).map
          ((gammaNaiveRepresentableBy (B.basicOpen (N : Γ(B, ⊤))) _).homOfNatTrans
            ((restrictRepresentableBy _ (gammaOneNaiveRepresentableBy h4)).ofIso
              (naiveLevelRestrictIso _)) (gammaNaiveToGammaOneNaive _ N)) ≫
          (yOne B N).pullbackHom (B.basicOpen (N : Γ(B, ⊤))).ι := by
  rw [← Iso.inv_comp_eq, ← Category.id_comp (Iso.inv _)]
  refine (gammaOneNaiveRepresentableBy h4).homEquiv.injective ?_
  -- both sides are the image of the universal structure over `B[1/N]`
  rw [homEquiv_comp_yFullToYOne, Functor.RepresentableBy.homEquiv_comp_uniqueUpToIso_inv,
    homEquiv_map_comp_pullbackHom _ _ (naiveLevelRestrictIso _),
    Functor.RepresentableBy.homEquiv_homOfNatTrans,
    ← gammaNaiveToGammaOneNaive_app_naiveLevelRestrictIso_inv_app,
    ← gammaNaiveRepresentableByOfBasicOpen_homEquiv_map, CategoryTheory.Functor.map_id]

/-- For `N ≥ 4`, the projection `Y_full(N) ⟶ Y₁(N)` is étale, over every base `B`. -/
theorem etale_yFullToYOne_base : Etale (yFullToYOne B h4).base := by
  rw [yFullToYOne_eq_comp_pullbackHom, comp_base, comp_base, map_map_base]
  refine MorphismProperty.comp_mem @Etale _ _ inferInstance
    (MorphismProperty.comp_mem @Etale _ _ ?_ inferInstance)
  -- over `B[1/N]`, both problems are étale over `Ell/B[1/N]`
  exact gammaNaiveRelRepData.homOfNatTrans_base_mem gammaOneNaiveRelRepData _ _
    (W := @Etale) (W' := @Etale) _
    ((RelRepData.hasProperty_iff _).mp hasProperty_etale_gammaNaiveRelRepData _)
    ((RelRepData.hasProperty_iff _).mp (hasProperty_etale_gammaOneNaiveRelRepData
      (B := B.basicOpen (N : Γ(B, ⊤))) Scheme.natCast_residueField_basicOpen_natCast_ne_zero) _)

/-- For `N ≥ 4` invertible on `B`, the projection `Y_full(N) ⟶ Y₁(N)` is finite. The hypothesis on
`B` is needed: `Y_full(N)` lies over `B[1/N]`, while `Y₁(N)` also has points in characteristics
dividing `N`, so the image of the projection need not be closed in `Y₁(N)`. -/
theorem isFinite_yFullToYOne_base (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    IsFinite (yFullToYOne B h4).base :=
  have : IsFinite (gammaOneNaiveRelRepData.rep (yOne B N)).hom :=
    (RelRepData.hasProperty_iff _).mp (hasProperty_isFinite_gammaOneNaiveRelRepData hN) _
  gammaNaiveRelRepData.homOfNatTrans_base_mem gammaOneNaiveRelRepData _ _
    (W := @IsFinite) (W' := @IsSeparated) _
    ((RelRepData.hasProperty_iff _).mp (hasProperty_isFinite_gammaNaiveRelRepData hN) _)
    inferInstance

end EllObj

end TauCeti.AlgebraicGeometry
