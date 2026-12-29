/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Units
public import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.FiniteEtale
public import TauCeti.NumberTheory.ArithmeticFunction.DedekindPsi
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.FieldPoints
import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Descent
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Rank
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.Topology.Sets.OpenCover

/-!
# The moduli problem `[Γ₀(N)]` where `N` is invertible

Let `N` be invertible on `B`. The morphism `[Γ₁(N)] ⟶ [Γ₀(N)]`, `(E, P) ↦ (E, ⟨P⟩)`, exhibits
`[Γ₀(N)]` as the quotient of `[Γ₁(N)]` by the diamond operators of `(ℤ/Nℤ)ˣ`
(`ModuliProblem.isFppfQuotient_gammaOneToGammaZero`): two points of exact order `N` which generate
the same cyclic subgroup are locally multiples of each other by a unit of `ℤ/Nℤ`, and cyclic
subgroups have generators fppf-locally and descend along flat coverings.

It follows that `[Γ₀(N)]` is relatively representable and finite étale over `Ell/B`. For an
elliptic curve `E/S`, the scheme representing the cyclic subgroups of order `N` of the base
changes of `E` is the quotient by `(ℤ/Nℤ)ˣ` of the scheme of points of exact order `N`
(`ModuliProblem.gammaZeroRelRepData`). Its rank over `S` is the number
`ψ(N) = N ∏_{p ∣ N} (1 + p⁻¹)` of cyclic subgroups of order `N` of an elliptic curve over a
separably closed field in which `N` is invertible
(`EllipticCurveGeom.natCard_isCyclicSubgroup`).

The quotient is also one in the sense of Katz and Mazur
(`ModuliProblem.gammaZeroKatzMazurQuotientData`): a morphism from `[Γ₁(N)]` to a relatively
representable moduli problem which is invariant under the diamond operators factors uniquely through
`[Γ₀(N)]` (`ModuliProblem.existsUnique_gammaOneToGammaZero_comp_eq`).

It also follows that a cyclic subgroup of order `N` has a generator after a finite étale covering of
the base (`ModuliProblem.exists_isFinite_etale_surjective_gammaOneToGammaZero`). So where `N` is
invertible, the fppf-local generators in the definition of `[Γ₀(N)]` can be taken étale-locally, as
in the classical definition of a cyclic subgroup.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroRelRepData`: relative-representability data of
  `[Γ₀(N)]`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroKatzMazurQuotientData`: `[Γ₀(N)]` is the
  Katz–Mazur quotient of `[Γ₁(N)]` by the diamond operators.

The map from the scheme of points of exact order `N` to the scheme of cyclic subgroups of order `N`
is the morphism `ModuliProblem.RelRepData.mapRep` induced by `[Γ₁(N)] ⟶ [Γ₀(N)]`. It is finite,
étale and surjective.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.isFppfQuotient_gammaOneToGammaZero`: `[Γ₀(N)]` is the
  quotient of `[Γ₁(N)]` by the diamond operators.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroRelRepData_rep` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.mapRep_gammaOneToGammaZero_comp_eqToHom`: the
  representing scheme and the map to it are the quotient by the diamond operators in finite étale
  schemes.
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaZeroRelRepData`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaZeroRelRepData` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_surjective_gammaZero`: `[Γ₀(N)]`
  is finite étale and surjective over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.finrank_gammaZero_rep_hom`: it has rank `ψ(N)`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.natCard_isCyclicSubgroup`: an elliptic curve over a
  separably closed field in which `N` is invertible has `ψ(N)` cyclic subgroups of order `N`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.exists_isFinite_etale_surjective_gammaOneToGammaZero`:
  finite étale local generators.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §3.4 (the moduli problem
  `[Γ₀(N)]`), 3.7.1 (étaleness where `N` is invertible), and 7.4.2 (`[Γ₀(N)]` as the quotient of
  `[Γ₁(N)]` by `(ℤ/Nℤ)ˣ`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonObj Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace ModuliProblem

variable {B : Scheme.{u}} {N : ℕ}

/-- **Generators of a cyclic subgroup are locally conjugate under the diamond operators.** Let `N`
be invertible on the base `S` of `X = (E/S)`. If two points of exact order `N` generate the same
cyclic subgroup, then on a covering of `S` one is carried to the other by a diamond operator. -/
theorem exists_mem_fppfTopology_map_gammaOneDiamondHom_app_eq {X : EllObj B}
    (hN : ∀ s : X.base, (N : X.base.residueField s) ≠ 0) {P P' : (gammaOne B N).obj (op X)}
    (h : (gammaOneToGammaZero B N).app _ P = (gammaOneToGammaZero B N).app _ P') :
    ∃ R ∈ Scheme.fppfTopology X.base, ∀ ⦃Y : EllObj B⦄ (f : Y ⟶ X), R f.base →
      ∃ a : (ZMod N)ˣ, (gammaOne B N).map f.op ((gammaOneDiamondHom a).app _ P) =
        (gammaOne B N).map f.op P' := by
  have hD : X.curve.multiplesDivisor (gammaOneEquiv X P').val N =
      X.curve.multiplesDivisor (gammaOneEquiv X P).val N := by
    rw [← gammaZeroEquiv_gammaOneToGammaZero_app, ← gammaZeroEquiv_gammaOneToGammaZero_app, h]
  choose U a hs hU using fun s ↦ (gammaOneEquiv X P).property.exists_opens_ι_comp_eq_zpow hN hD s
  refine ⟨_, Scheme.ofArrows_opens_mem_fppfTopology U <|
    (TopologicalSpace.Opens.iSup_eq_top_iff_forall_exists_mem U).2 fun s ↦ ⟨s, hs s⟩,
    fun Y f hf ↦ ?_⟩
  obtain ⟨s, k, hk⟩ := Sieve.ofArrows.exists hf
  refine ⟨a s, (gammaOneEquiv Y).injective (Subtype.ext ?_)⟩
  rw [gammaOneEquiv_map, gammaOneEquiv_map, gammaOneEquiv_gammaOneDiamondHom_app,
    EllipticCurveGeom.eq_pointsPullback_iff, EllipticCurveGeom.pointsPullback_left_comp, hk,
    Category.assoc, Category.assoc, hU]

variable (B N) in
/-- **`[Γ₀(N)] = [Γ₁(N)] / (ℤ/Nℤ)ˣ` where `N` is invertible** (Katz–Mazur, 7.4.2): the morphism
`(E, P) ↦ (E, ⟨P⟩)` exhibits `[Γ₀(N)]` as the fppf quotient of `[Γ₁(N)]` by the diamond
operators. -/
theorem isFppfQuotient_gammaOneToGammaZero (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    IsFppfQuotient (gammaOneDiamond B N) (gammaOneToGammaZero B N) where
  comp_eq a := by simp
  exists_map_eq X P P' h := by
    simpa using exists_mem_fppfTopology_map_gammaOneDiamondHom_app_eq
      (fun s ↦ X.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)) h
  exists_app_eq _ a := exists_mem_fppfTopology_gammaOneToGammaZero a
  isSeparated X _ R hR := isSeparated_fibre_gammaZero X R
    (GrothendieckTopology.over_mono Scheme.fppfTopology_le_fpqcTopology _ _ hR)
  isSheafFor _ _ f _ _ _ := isSheafFor_gammaZero f

section Invertible

variable (hN : ∀ b : B, (N : B.residueField b) ≠ 0)

variable (B N) in
/-- **The moduli problem `[Γ₀(N)]` is relatively representable where `N` is invertible.** For an
object `(E/S)` of `Ell/B`, the functor `T ↦ [Γ₀(N)](E_T/T)` of cyclic subgroups of order `N` is
represented by the quotient of the exact-order scheme of `E` by the diamond operators of
`(ℤ/Nℤ)ˣ`. -/
noncomputable def gammaZeroRelRepData : (gammaZero B N).RelRepData :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).fppfQuotient (isFppfQuotient_gammaOneToGammaZero B N hN)

/-- The scheme representing `[Γ₀(N)]`-structures on base changes of `X = (E/S)` is the quotient of
the scheme representing `[Γ₁(N)]`-structures by the diamond operators. -/
theorem gammaZeroRelRepData_rep (X : EllObj B) :
    haveI := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
    (gammaZeroRelRepData B N hN).rep X = (FiniteEtaleScheme.quotient
      ((gammaOneRelRepData B N).finiteEtaleAction (gammaOneDiamond B N) X)).obj :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).fppfQuotient_rep (isFppfQuotient_gammaOneToGammaZero B N hN) X

/-- **The scheme of points of exact order `N` maps to the scheme of cyclic subgroups by the quotient
map**: the morphism of representing schemes induced by `(E, P) ↦ (E, ⟨P⟩)` is the quotient map
`FiniteEtaleScheme.quotientπ` by the diamond operators, under the identification
`gammaZeroRelRepData_rep` of the targets. -/
theorem mapRep_gammaOneToGammaZero_comp_eqToHom (X : EllObj B) :
    haveI := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
    (gammaOneRelRepData B N).mapRep (gammaZeroRelRepData B N hN) (gammaOneToGammaZero B N) X ≫
        eqToHom (gammaZeroRelRepData_rep hN X) =
      (FiniteEtaleScheme.quotientπ
        ((gammaOneRelRepData B N).finiteEtaleAction (gammaOneDiamond B N) X)).hom :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).mapRep_fppfQuotient_comp_eqToHom _ X

instance isFinite_mapRep_gammaOneToGammaZero_left (X : EllObj B) :
    IsFinite ((gammaOneRelRepData B N).mapRep (gammaZeroRelRepData B N hN)
      (gammaOneToGammaZero B N) X).left :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).isFinite_mapRep_fppfQuotient_left _ X

instance etale_mapRep_gammaOneToGammaZero_left (X : EllObj B) :
    Etale ((gammaOneRelRepData B N).mapRep (gammaZeroRelRepData B N hN)
      (gammaOneToGammaZero B N) X).left :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).etale_mapRep_fppfQuotient_left _ X

instance surjective_mapRep_gammaOneToGammaZero_left (X : EllObj B) :
    Surjective ((gammaOneRelRepData B N).mapRep (gammaZeroRelRepData B N hN)
      (gammaOneToGammaZero B N) X).left :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).surjective_mapRep_fppfQuotient_left _ X

variable (B N) in
/-- **`[Γ₀(N)] = [Γ₁(N)] / (ℤ/Nℤ)ˣ` as a Katz–Mazur quotient** (Katz–Mazur, 7.4.2): where `N` is
invertible, `[Γ₀(N)]` is the quotient of `[Γ₁(N)]` by the diamond operators in the sense of
`KatzMazurQuotientData`. -/
noncomputable def gammaZeroKatzMazurQuotientData :
    KatzMazurQuotientData (gammaOne B N) (gammaZero B N) (ZMod N)ˣ :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (isFppfQuotient_gammaOneToGammaZero B N hN).katzMazurQuotientData (gammaOneRelRepData B N)

/-- The quotient morphism of `gammaZeroKatzMazurQuotientData` is `(E, P) ↦ (E, ⟨P⟩)`. -/
@[simp]
theorem gammaZeroKatzMazurQuotientData_q :
    (gammaZeroKatzMazurQuotientData B N hN).q = gammaOneToGammaZero B N :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (isFppfQuotient_gammaOneToGammaZero B N hN).katzMazurQuotientData_q (gammaOneRelRepData B N)

/-- The action of `gammaZeroKatzMazurQuotientData` is the one by diamond operators. -/
@[simp]
theorem gammaZeroKatzMazurQuotientData_act :
    (gammaZeroKatzMazurQuotientData B N hN).act = gammaOneDiamond B N :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (isFppfQuotient_gammaOneToGammaZero B N hN).katzMazurQuotientData_act (gammaOneRelRepData B N)

/-- The representing schemes of `[Γ₁(N)]` in `gammaZeroKatzMazurQuotientData` are the exact-order
schemes. -/
@[simp]
theorem gammaZeroKatzMazurQuotientData_relRep :
    (gammaZeroKatzMazurQuotientData B N hN).relRep = gammaOneRelRepData B N :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (isFppfQuotient_gammaOneToGammaZero B N hN).katzMazurQuotientData_relRep (gammaOneRelRepData B N)

/-- The representing schemes of `[Γ₀(N)]` in `gammaZeroKatzMazurQuotientData` are those of
`gammaZeroRelRepData`. -/
@[simp]
theorem gammaZeroKatzMazurQuotientData_relRep' :
    (gammaZeroKatzMazurQuotientData B N hN).relRep' = gammaZeroRelRepData B N hN :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (isFppfQuotient_gammaOneToGammaZero B N hN).katzMazurQuotientData_relRep' (gammaOneRelRepData B N)

include hN in
/-- **The universal property of `[Γ₀(N)]` where `N` is invertible**: every morphism from `[Γ₁(N)]`
to a relatively representable moduli problem which is invariant under the diamond operators factors
uniquely through `(E, P) ↦ (E, ⟨P⟩)`. -/
theorem existsUnique_gammaOneToGammaZero_comp_eq {P : ModuliProblem B} (D : P.RelRepData)
    (φ : gammaOne B N ⟶ P) (hφ : ∀ a : (ZMod N)ˣ, gammaOneDiamondHom a ≫ φ = φ) :
    ∃! χ : gammaZero B N ⟶ P, gammaOneToGammaZero B N ≫ χ = φ :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (isFppfQuotient_gammaOneToGammaZero B N hN).existsUnique_comp_eq (gammaOneRelRepData B N) D φ
    fun a ↦ by simpa using hφ a

variable (B N) in
/-- **The moduli problem `[Γ₀(N)]` is finite over `Ell/B` where `N` is invertible.** -/
theorem hasProperty_isFinite_gammaZeroRelRepData :
    (gammaZeroRelRepData B N hN).HasProperty @IsFinite :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).hasProperty_isFinite_fppfQuotient _

variable (B N) in
/-- The moduli problem `[Γ₀(N)]` is affine over `Ell/B` where `N` is invertible, being finite. -/
theorem hasProperty_isAffineHom_gammaZeroRelRepData :
    (gammaZeroRelRepData B N hN).HasProperty @IsAffineHom :=
  (RelRepData.hasProperty_iff _).mpr fun X ↦
    have := (RelRepData.hasProperty_iff _).mp (hasProperty_isFinite_gammaZeroRelRepData B N hN) X
    inferInstance

variable (B N) in
/-- **The moduli problem `[Γ₀(N)]` is étale over `Ell/B` where `N` is invertible.** -/
theorem hasProperty_etale_gammaZeroRelRepData :
    (gammaZeroRelRepData B N hN).HasProperty @Etale :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).hasProperty_etale_fppfQuotient _

include hN

/-- The number of `[Γ₀(N)]`-structures on an elliptic curve over an algebraically closed field over
`B` is `ψ(N)`. -/
private theorem natCard_gammaZero_obj_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K]
    (b : Spec (.of K) ⟶ B) (E : EllipticCurveGeom (Spec (.of K))) :
    (Nat.card ((gammaZero B N).obj (op ⟨_, b, E⟩)) : ℤ) = ArithmeticFunction.dedekindPsi N := by
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  rw [Nat.card_congr (gammaZeroEquiv _)]
  exact E.natCard_isCyclicSubgroup_of_isAlgClosed <| (Spec.natCast_residueField_ne_zero_iff p).mp
    (b.natCast_residueField_ne_zero_iff.mpr (hN _))

/-- **The rank of `[Γ₀(N)]`.** Where `N` is invertible on `B`, every scheme representing `[Γ₀(N)]`
over an object `(E/S)` of `Ell/B` has rank `ψ(N) = N ∏_{p ∣ N} (1 + p⁻¹)` over `S`, the number of
cyclic subgroups of order `N` in each geometric fibre. -/
theorem finrank_gammaZero_rep_hom (D : (gammaZero B N).RelRepData) (X : EllObj B) (s : X.base) :
    ((D.rep X).hom.finrank s : ℤ) = ArithmeticFunction.dedekindPsi N :=
  D.finrank_rep_hom_eq
    ((D.hasProperty_congr _ _).mpr (hasProperty_isFinite_gammaZeroRelRepData B N hN))
    ((D.hasProperty_congr _ _).mpr (hasProperty_etale_gammaZeroRelRepData B N hN))
    (natCard_gammaZero_obj_of_isAlgClosed hN) X s

/-- **The moduli problem `[Γ₀(N)]` is surjective over `Ell/B` where `N` is invertible**: every
elliptic curve has a cyclic subgroup of order `N` over some covering of its base. -/
theorem hasProperty_surjective_gammaZero (D : (gammaZero B N).RelRepData) :
    D.HasProperty @Surjective := by
  refine D.hasProperty_iff.2 fun X ↦ ?_
  have := D.hasProperty_iff.1
    ((D.hasProperty_congr _ _).mpr (hasProperty_isFinite_gammaZeroRelRepData B N hN)) X
  have := D.hasProperty_iff.1
    ((D.hasProperty_congr _ _).mpr (hasProperty_etale_gammaZeroRelRepData B N hN)) X
  -- the rank `ψ(N)` is positive
  refine (Scheme.Hom.one_le_finrank_iff_surjective _).1 fun s ↦ ?_
  have hN0 : N ≠ 0 := fun h ↦ hN (X.structureMap s) (by simp [h])
  have h := ArithmeticFunction.dedekindPsi_pos hN0
  rw [← finrank_gammaZero_rep_hom hN D X s] at h
  exact_mod_cast h

/-- **Cyclic subgroups have generators after a finite étale covering.** Where `N` is invertible,
every cyclic subgroup of order `N` of an elliptic curve `E/S` is generated by a point of exact order
`N` after base change along a finite étale surjective morphism to `S`. -/
theorem exists_isFinite_etale_surjective_gammaOneToGammaZero {X : EllObj B}
    (a : (gammaZero B N).obj (op X)) :
    ∃ (Y : EllObj B) (f : Y ⟶ X), IsFinite f.base ∧ Etale f.base ∧ Surjective f.base ∧
      ∃ P : (gammaOne B N).obj (op Y),
        (gammaOneToGammaZero B N).app _ P = (gammaZero B N).map f.op a :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (isFppfQuotient_gammaOneToGammaZero B N hN).exists_isFinite_etale_surjective_app_eq
    (gammaOneRelRepData B N) a

end Invertible

end ModuliProblem

/-- **The number of cyclic subgroups of order `N`.** An elliptic curve over a separably closed field
in which `N` is invertible has `ψ(N) = N ∏_{p ∣ N} (1 + p⁻¹)` cyclic subgroups of order `N`. If `N`
is not invertible the number can be smaller: a supersingular curve in characteristic `p` has one
cyclic subgroup of order `p`. -/
theorem EllipticCurveGeom.natCard_isCyclicSubgroup {K : Type u} [Field K] [IsSepClosed K]
    (E : EllipticCurveGeom (Spec (.of K))) (hN : (N : K) ≠ 0) :
    (Nat.card {I : E.carrier.IdealSheafData // E.IsCyclicSubgroup I N} : ℤ) =
      ArithmeticFunction.dedekindPsi N := by
  have hN' (p : Spec (.of K)) := (Spec.natCast_residueField_ne_zero_iff p).mpr hN
  let D := ModuliProblem.gammaZeroRelRepData (Spec (.of K)) N hN'
  let X : EllObj (Spec (.of K)) := ⟨_, 𝟙 _, E⟩
  have := D.hasProperty_iff.1 (ModuliProblem.hasProperty_isFinite_gammaZeroRelRepData _ N hN') X
  have := D.hasProperty_iff.1 (ModuliProblem.hasProperty_etale_gammaZeroRelRepData _ N hN') X
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  have e := ((ModuliProblem.gammaZero _ N).mapIso (EllObj.isoBaseChange (𝟙 X)).op).toEquiv
  rw [← ModuliProblem.finrank_gammaZero_rep_hom hN' D X ((𝟙 X : X ⟶ X).base p),
    D.finrank_rep_hom_apply X (𝟙 X : X ⟶ X).base p]
  exact_mod_cast Nat.card_congr ((ModuliProblem.gammaZeroEquiv X).symm.trans e.symm)

/-- Over a separably closed field in which `N` is nonzero, the number of `[Γ₀(N)]`-structures
on a given elliptic curve is `ψ(N)`, regardless of invertibility elsewhere on `B`. -/
theorem ModuliProblem.natCard_gammaZero_obj {B : Scheme.{u}} {N : ℕ} {K : Type u} [Field K]
    [IsSepClosed K] (hN : (N : K) ≠ 0) (b : Spec (.of K) ⟶ B)
    (E : EllipticCurveGeom (Spec (.of K))) :
    (Nat.card ((ModuliProblem.gammaZero B N).obj (op ⟨_, b, E⟩)) : ℤ) =
      ArithmeticFunction.dedekindPsi N := by
  rw [Nat.card_congr (ModuliProblem.gammaZeroEquiv _)]
  exact E.natCard_isCyclicSubgroup hN

end TauCeti.AlgebraicGeometry
