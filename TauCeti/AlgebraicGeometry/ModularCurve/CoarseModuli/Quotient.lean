/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Atlas
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.TransitiveAction
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import TauCeti.AlgebraicGeometry.ModularCurve.YFull
import TauCeti.AlgebraicGeometry.Morphisms.Integral.FieldPoints
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.BaseChange

/-!
# Coarse moduli schemes as quotients of rigidified moduli schemes

Let `𝒫` be a relatively representable moduli problem over `Ell/B`, and let `𝒬` be a rigidifier: a
representable moduli problem, étale and surjective over `Ell/B`, with an action of a finite group
`G` which is transitive on the level structures of elliptic curves over algebraically closed fields.
Then `(𝒫, 𝒬)` is represented by a scheme `𝕄(𝒫, 𝒬)` with an action of `G`. If the `G`-invariant
affine opens cover `𝕄(𝒫, 𝒬)`, for instance if it is affine over `B`, then the quotient `𝕄(𝒫, 𝒬)/G`
is a coarse moduli scheme for `𝒫`. Here `𝒫` need not be rigid.

For `N ≥ 3` invertible on `B`, the naive full level problem `[Γ(N)]^naive` with the action of
`GL₂(ℤ/N)` is a rigidifier, so that every relatively representable `𝒫` which is affine over `Ell/B`
has the coarse moduli scheme `𝕄(𝒫, [Γ(N)]^naive)/GL₂(ℤ/N)`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.isCoarseAtlas_projection`: the projection
  `𝕄(𝒫, 𝒬) ⟶ 𝕄(𝒫, 𝒬)/G` is a coarse atlas for `𝒫`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isUniversalOver_projection`: this projection is universal
  over every flat scheme over the quotient, and over every one on which the order of `G` is
  invertible.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isAffineHom_baseChangeFunctor_obj_rep_structureMap`: if
  `𝒫` is affine over `Ell/B` and `𝒬` is represented over an affine `B`-scheme, then `𝕄(𝒫, 𝒬)` is
  affine over `B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.exists_isCoarseAtlas_of_natCast_ne_zero`: a coarse atlas
  with these properties exists if some `N ≥ 3` is invertible on `B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.exists_coarseModuliData_of_natCast_ne_zero`: the coarse
  moduli scheme exists, and is affine over `B`, if some `N ≥ 3` is invertible on `B`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §8.1.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

universe u v

namespace TauCeti.AlgebraicGeometry.ModuliProblem

open InvariantQuotient

variable {B : Scheme.{u}} {P Q : ModuliProblem B} {V : EllObj B}
  (R : (P ⊗ Q).RepresentableBy V) {G : Type v} [Group G] [Finite G] {ρ : G →* Aut Q}

/-- Let `V` represent `(𝒫, 𝒬)`, with an action of a finite group `G` on `𝒬`, and let
`i : O ⟶ V.base/G` be a morphism. If `i` is flat, or if the order of `G` is invertible on `O`, then
the projection `V.base ⟶ V.base/G` is universal over `i` for the `𝒫`-structure of `V`. -/
theorem isUniversalOver_projection (hσ : HasInvariantAffineCover (simultaneousBaseAction R ρ))
    {O : Scheme.{u}} {i : O ⟶ quotient (simultaneousBaseAction R ρ)}
    (hi : Flat i ∨ Scheme.IsInvertibleOn (Nat.card G) O) :
    IsUniversalOver (R.homEquiv (𝟙 V)).1 (projection (simultaneousBaseAction R ρ) hσ) i := by
  refine isUniversalOver_iff.mpr fun Z h hh ↦ ?_
  let q := projection (simultaneousBaseAction R ρ) hσ
  let p := V.baseChangeFunctorHom (Over.mk (pullback.fst q i))
  have hp : p.base = pullback.fst q i := EllObj.baseChangeFunctorHom_base _
  have hg (g : G) : pullback.fst q i ≫ (simultaneousBaseAction R ρ g).asIso.hom ≫ q =
      pullback.snd q i ≫ i := by rw [asIso_hom_projection, pullback.condition]
  refine existsUnique_comp_eq_of_isPullback_projection hσ hi (IsPullback.of_hasPullback q i)
    (σ' := fun g ↦ pullback.lift (pullback.fst q i ≫ (simultaneousBaseAction R ρ g).asIso.hom)
      (pullback.snd q i) (by rw [Category.assoc, hg])) (fun g ↦ pullback.lift_fst _ _ _)
    (fun g ↦ pullback.lift_snd _ _ _) h fun g ↦ ?_
  have hpg : (p ≫ (simultaneousAction R ρ g).asIso.hom).base =
      pullback.fst q i ≫ (simultaneousBaseAction R ρ g).asIso.hom := by
    rw [EllObj.comp_base, hp, simultaneousBaseAction_asIso_hom]
    -- the two sides differ in the base of `V.baseChangeFunctor.obj T`, which is `T.left` by
    -- definition of `baseChangeFunctor`
    rfl
  have := hh (p ≫ (simultaneousAction R ρ g).asIso.hom) p (pullback.snd q i)
    (by rw [hpg]; exact (Category.assoc _ _ _).trans (hg g))
    (by rw [hp]; exact pullback.condition)
    (by rw [map_fst_homEquiv_id, map_fst_homEquiv_id, homEquiv_comp_simultaneousAction_hom])
  simp only [hpg, hp] at this
  exact this.trans ((congrArg (· ≫ h) (pullback.lift_fst_snd _ _)).trans (Category.id_comp h))

/-- **The quotient of the rigidified moduli scheme is a coarse moduli scheme.** Let `V` represent
`(𝒫, 𝒬)`, where `𝒬` is étale and surjective over `Ell/B` with an action `ρ` of a finite group `G`
transitive on geometric points, and suppose that the `G`-invariant affine opens cover
`𝕄(𝒫, 𝒬) = V.base`. Then the projection from `V.base` to its quotient by `G` is a coarse atlas for
`𝒫`. -/
theorem isCoarseAtlas_projection (D : Q.RelRepData) (he : D.HasProperty @Etale)
    (hs : D.HasProperty @Surjective) (hρ : ActsTransitivelyOnGeometricPoints ρ)
    (hσ : HasInvariantAffineCover (simultaneousBaseAction R ρ)) :
    IsCoarseAtlas (R.homEquiv (𝟙 V)).1 (projection (simultaneousBaseAction R ρ) hσ)
      (desc (simultaneousBaseAction R ρ) V.structureMap
        (simultaneousBaseAction_asIso_hom_comp_structureMap R ρ)) where
  comp_structureMap := projection_desc hσ _ _
  isFppfLocallyPullback X α := by
    refine D.isFppfLocallyPullback_fst_homEquiv_id R ?_ ?_ hs α <;>
    · refine D.hasProperty_iff.mpr fun X ↦ ?_
      have := D.hasProperty_iff.mp he X
      infer_instance
  base_comp_eq k l hkl := by
    refine hρ.base_comp_eq D he R _ (fun g ↦ ?_) k l ?_
    · rw [← simultaneousBaseAction_asIso_hom, asIso_hom_projection]
    · rwa [map_fst_homEquiv_id, map_fst_homEquiv_id] at hkl
  isUniversalOver _ _ := isUniversalOver_projection R hσ (.inl inferInstance)
  exists_comp_eq t := (projection (simultaneousBaseAction R ρ) hσ).exists_comp_eq_of_isIntegralHom t
  exists_lifts {K _ _ x y} hxy := by
    obtain ⟨g, hg⟩ := exists_comp_eq_of_comp_projection_eq hσ hxy
    refine ⟨V, 𝟙 V, (simultaneousAction R ρ g).asIso.hom, x, ?_, ?_, ?_⟩
    · rw [map_fst_homEquiv_id, map_fst_homEquiv_id, ← Category.id_comp
        (simultaneousAction R ρ g).asIso.hom, homEquiv_comp_simultaneousAction_hom]
    · rw [EllObj.id_base, Category.comp_id]
    · rw [← simultaneousBaseAction_asIso_hom, hg]

/-- Let `𝒫` be affine over `Ell/B`, and let `U` be an elliptic curve over an affine `B`-scheme.
Then the representing scheme `𝒫_U`, regarded as the base of an elliptic curve, is affine over `B`.
If `U` represents `𝒬`, this is the simultaneous moduli scheme `𝕄(𝒫, 𝒬)`. -/
theorem isAffineHom_baseChangeFunctor_obj_rep_structureMap (D : P.RelRepData)
    (hD : D.HasProperty @IsAffineHom) (U : EllObj B) [IsAffineHom U.structureMap] :
    IsAffineHom (U.baseChangeFunctor.obj (D.rep U)).structureMap := by
  rw [EllObj.baseChangeFunctor_obj_structureMap]
  let f : (D.rep U).left ⟶ U.base := (D.rep U).hom
  have : IsAffineHom f := D.hasProperty_iff.mp hD U
  -- the base of `U.baseChangeFunctor.obj T` is `T.left`, by definition of `baseChangeFunctor`
  exact inferInstanceAs (IsAffineHom (f ≫ U.structureMap))

/-- A relatively representable moduli problem `𝒫` which is affine over `Ell/B` has a coarse atlas
`q : V.base ⟶ M`, with `M` affine over `B`, if there is a rigidifier `𝒬`: a problem represented by
an elliptic curve over an affine `B`-scheme, étale and surjective over `Ell/B`, with an action of a
finite group `G` transitive on geometric points. Moreover `q` is universal over every flat `O ⟶ M`,
and over every `O ⟶ M` such that the order of `G` is invertible on `O`. -/
theorem exists_isCoarseAtlas_of_actsTransitivelyOnGeometricPoints (D : P.RelRepData)
    (hD : D.HasProperty @IsAffineHom) (DQ : Q.RelRepData) (he : DQ.HasProperty @Etale)
    (hs : DQ.HasProperty @Surjective) (hρ : ActsTransitivelyOnGeometricPoints ρ) {U : EllObj B}
    (RQ : Q.RepresentableBy U) [IsAffineHom U.structureMap] :
    ∃ (V : EllObj B) (s : P.obj (op V)) (M : Scheme.{u}) (q : V.base ⟶ M) (f : M ⟶ B),
      IsCoarseAtlas s q f ∧ IsAffineHom f ∧ ∀ {O : Scheme.{u}} {i : O ⟶ M},
        Flat i ∨ Scheme.IsInvertibleOn (Nat.card G) O → IsUniversalOver s q i := by
  let R := D.tensorRepresentableBy RQ
  have hB := simultaneousBaseAction_asIso_hom_comp_structureMap R ρ
  have := isAffineHom_baseChangeFunctor_obj_rep_structureMap D hD U
  have hσ := hasInvariantAffineCover_of_isAffineHom _ hB
  exact ⟨_, _, _, _, _, isCoarseAtlas_projection R DQ he hs hρ hσ, isAffineHom_desc _ hB,
    isUniversalOver_projection R hσ⟩

/-- **Coarse atlases where some `N ≥ 3` is invertible.** A relatively representable moduli problem
`𝒫` which is affine over `Ell/B` has a coarse atlas `q : V.base ⟶ M`, with `M` affine over `B`.
Moreover `q` is universal over every flat `O ⟶ M`, and over every `O ⟶ M` such that the order of
`GL₂(ℤ/N)` is invertible on `O`. -/
theorem exists_isCoarseAtlas_of_natCast_ne_zero {N : ℕ} (h3 : 3 ≤ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (D : P.RelRepData)
    (hD : D.HasProperty @IsAffineHom) :
    ∃ (V : EllObj B) (s : P.obj (op V)) (M : Scheme.{u}) (q : V.base ⟶ M) (f : M ⟶ B),
      IsCoarseAtlas s q f ∧ IsAffineHom f ∧ ∀ {O : Scheme.{u}} {i : O ⟶ M},
        Flat i ∨ Scheme.IsInvertibleOn (Nat.card (GL (Fin 2) (ZMod N))) O →
          IsUniversalOver s q i := by
  have : NeZero N := ⟨by omega⟩
  have : Finite (GL (Fin 2) (ZMod N))ᵐᵒᵖ :=
    have : Finite (GL (Fin 2) (ZMod N)) :=
      inferInstanceAs (Finite (Matrix (Fin 2) (Fin 2) (ZMod N))ˣ)
    .of_equiv _ MulOpposite.opEquiv
  rw [Nat.card_congr (MulOpposite.opEquiv (α := GL (Fin 2) (ZMod N)))]
  exact exists_isCoarseAtlas_of_actsTransitivelyOnGeometricPoints D hD
    (gammaNaiveRelRepData (B := B) (N := N)) hasProperty_etale_gammaNaiveRelRepData
    (hasProperty_surjective_gammaNaiveRelRepData hN)
    actsTransitivelyOnGeometricPoints_gammaNaiveAction (gammaNaiveRepresentableBy B h3)

/-- **Coarse moduli schemes where some `N ≥ 3` is invertible** (Katz–Mazur 8.1.1). A relatively
representable moduli problem `𝒫` which is affine over `Ell/B` has a coarse moduli scheme, affine
over `B`. The data are moreover Zariski-local, so that they can be glued. -/
theorem exists_coarseModuliData_of_natCast_ne_zero {N : ℕ} (h3 : 3 ≤ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (D : P.RelRepData)
    (hD : D.HasProperty @IsAffineHom) :
    ∃ C : CoarseModuliData P, IsAffineHom C.structureMap ∧ C.IsZariskiLocal := by
  obtain ⟨_, _, _, _, _, h, hf, -⟩ := exists_isCoarseAtlas_of_natCast_ne_zero h3 hN D hD
  exact ⟨h.coarseModuliData, hf, h.isZariskiLocal_coarseModuliData⟩

end TauCeti.AlgebraicGeometry.ModuliProblem
