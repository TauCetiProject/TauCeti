/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.FppfQuotient
public import TauCeti.NumberTheory.ArithmeticFunction.DedekindPsi
import Mathlib.Data.ZMod.Units
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.FieldPoints
import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Descent
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Rank
import TauCeti.AlgebraicGeometry.Sites.Fpqc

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

It also follows that a cyclic subgroup of order `N` has a generator after a finite étale covering of
the base (`ModuliProblem.exists_isFinite_etale_surjective_gammaOneToGammaZero`). So where `N` is
invertible, the fppf-local generators in the definition of `[Γ₀(N)]` can be taken étale-locally, as
in the classical definition of a cyclic subgroup.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroRelRepData`: relative-representability data of
  `[Γ₀(N)]`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneToGammaZeroRep`: the finite étale quotient map
  from the scheme of points of exact order `N` to the scheme of cyclic subgroups of order `N`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.isFppfQuotient_gammaOneToGammaZero`: `[Γ₀(N)]` is the
  quotient of `[Γ₁(N)]` by the diamond operators.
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
  refine ⟨Sieve.ofArrows _ fun s ↦ (U s).ι, Scheme.zariskiTopology_le_fppfTopology _
    (X.base.openCoverOfIsOpenCover U (.mk (eq_top_iff.2 fun s _ ↦
      TopologicalSpace.Opens.mem_iSup.2 ⟨s, hs s⟩))).mem_grothendieckTopology, fun Y f hf ↦ ?_⟩
  obtain ⟨s, k, hk⟩ := Sieve.ofArrows.exists hf
  refine ⟨a s, (gammaOneEquiv Y).injective (Subtype.ext ?_)⟩
  rw [gammaOneEquiv_map, gammaOneEquiv_map, gammaOneEquiv_gammaOneDiamondHom_app,
    EllipticCurveGeom.eq_pointsPullback_iff, EllipticCurveGeom.pointsPullback_left_comp, hk,
    Category.assoc, Category.assoc, hU]

/-- Every cyclic subgroup is generated by a point of exact order `N` after pull-back along any arrow
of `Ell/B` whose morphism of bases belongs to a suitable fppf covering sieve. This is
`exists_cover_gammaOneToGammaZero` in terms of sieves; `N` need not be invertible. -/
theorem exists_mem_fppfTopology_gammaOneToGammaZero {X : EllObj B}
    (a : (gammaZero B N).obj (op X)) :
    ∃ R ∈ Scheme.fppfTopology X.base, ∀ ⦃Y : EllObj B⦄ (f : Y ⟶ X), R f.base →
      ∃ P : (gammaOne B N).obj (op Y),
        (gammaOneToGammaZero B N).app _ P = (gammaZero B N).map f.op a := by
  obtain ⟨𝒰, h𝒰⟩ := exists_cover_gammaOneToGammaZero a
  refine ⟨Sieve.ofArrows _ 𝒰.f, Precoverage.generate_mem_toGrothendieck 𝒰.mem₀, fun Y f hf ↦ ?_⟩
  obtain ⟨i, k, hk⟩ := Sieve.ofArrows.exists hf
  obtain ⟨P, hP⟩ := h𝒰 i
  let l := EllObj.Hom.lift (X.baseChangeFunctorHom (Over.mk (𝒰.f i))) f k
    (by rw [EllObj.baseChangeFunctorHom_base]; exact hk.symm)
  have hl : l ≫ X.baseChangeFunctorHom (Over.mk (𝒰.f i)) = f := EllObj.Hom.lift_comp ..
  refine ⟨(gammaOne B N).map l.op P, ?_⟩
  rw [NatTrans.naturality_apply, hP, ← Functor.map_comp_apply, ← op_comp, hl]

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

/-- The count of cyclic subgroups of order `N` over an algebraically closed field `K` in which `N`
is invertible. A subgroup and a unit of `ℤ/Nℤ` determine a point of exact order `N`, the multiple of
a chosen generator by the unit, and every point of exact order `N` arises once. The public statement
is `EllipticCurveGeom.natCard_isCyclicSubgroup`, over separably closed fields. -/
private theorem natCard_isCyclicSubgroup_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K]
    (E : EllipticCurveGeom (Spec (.of K))) (hN : (N : K) ≠ 0) :
    (Nat.card {I : E.carrier.IdealSheafData // E.IsCyclicSubgroup I N} : ℤ) =
      ArithmeticFunction.dedekindPsi N := by
  have : NeZero N := ⟨fun h ↦ hN (by simp [h])⟩
  choose gen hgen hdiv using fun I : {I : E.carrier.IdealSheafData // E.IsCyclicSubgroup I N} ↦
    I.property.exists_generator_of_isAlgClosed
  -- a point of exact order `N` is a unit multiple of the chosen generator of its subgroup
  let f : {I : E.carrier.IdealSheafData // E.IsCyclicSubgroup I N} × (ZMod N)ˣ →
      {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap // E.IsOfExactOrder P N} :=
    fun x ↦ ⟨gen x.1 ^ (x.2.val.cast : ℤ), (hgen x.1).zpow (by simp)⟩
  have hf (x) : E.multiplesDivisor (f x).val N = x.1.val :=
    (EllipticCurveGeom.multiplesDivisor_zpow (hgen x.1).pow_eq_one (by simp)).trans (hdiv x.1).symm
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h ↦ ?_, fun P ↦ ?_⟩
    · obtain ⟨I, a⟩ := x
      obtain ⟨J, b⟩ := y
      obtain rfl : I = J := Subtype.ext ((hf _).symm.trans ((congrArg (fun P ↦
        E.multiplesDivisor P.val N) h).trans (hf _)))
      have h' : gen I ^ (a.val.cast : ℤ) = gen I ^ (b.val.cast : ℤ) := congrArg Subtype.val h
      rw [zpow_eq_zpow_iff_modEq, (hgen I).orderOf_eq hN, ← ZMod.intCast_eq_intCast_iff] at h'
      simpa [Units.ext_iff] using h'
    · let I : {I : E.carrier.IdealSheafData // E.IsCyclicSubgroup I N} :=
        ⟨_, P.property.isCyclicSubgroup_multiplesDivisor⟩
      obtain ⟨a, ha⟩ := (hgen I).multiplesDivisor_eq_iff.1 (hdiv I)
      exact ⟨(I, a), Subtype.ext ha.symm⟩
  have h := E.natCard_isOfExactOrder hN
  rw [← Nat.card_congr (.ofBijective f hbij), Nat.card_prod,
    Nat.card_eq_fintype_card (α := (ZMod N)ˣ), ZMod.card_units_eq_totient,
    ← ArithmeticFunction.dedekindPsi_mul_totient, Nat.cast_mul] at h
  exact mul_right_cancel₀ (by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos N)).ne') h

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

/-- **The scheme of points of exact order `N` maps to the scheme of cyclic subgroups**: over an
object `X = (E/S)` of `Ell/B`, the quotient map by the diamond operators from the scheme
representing `[Γ₁(N)]` to the scheme representing `[Γ₀(N)]`. It sends a point to the subgroup it
generates (`gammaZeroRelRepData_homEquiv_comp_gammaOneToGammaZeroRep`), and is finite, étale and
surjective. -/
noncomputable def gammaOneToGammaZeroRep (X : EllObj B) :
    (gammaOneRelRepData B N).rep X ⟶ (gammaZeroRelRepData B N hN).rep X :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).fppfQuotientπ (isFppfQuotient_gammaOneToGammaZero B N hN) X

/-- If `y` is the point of the exact-order scheme given by a point `P` of exact order `N` on a base
change of `E`, then its image under `gammaOneToGammaZeroRep` is the point given by the cyclic
subgroup `⟨P⟩`. -/
@[simp]
theorem gammaZeroRelRepData_homEquiv_comp_gammaOneToGammaZeroRep (X : EllObj B) {T : Over X.base}
    (y : T ⟶ (gammaOneRelRepData B N).rep X) :
    ((gammaZeroRelRepData B N hN).representableBy X).homEquiv
        (y ≫ gammaOneToGammaZeroRep hN X) =
      (gammaOneToGammaZero B N).app _ (((gammaOneRelRepData B N).representableBy X).homEquiv y) :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).fppfQuotient_homEquiv_comp_fppfQuotientπ _ X y

instance isFinite_gammaOneToGammaZeroRep_left (X : EllObj B) :
    IsFinite (gammaOneToGammaZeroRep hN X).left :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).isFinite_fppfQuotientπ_left _ X

instance etale_gammaOneToGammaZeroRep_left (X : EllObj B) :
    Etale (gammaOneToGammaZeroRep hN X).left :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).etale_fppfQuotientπ_left _ X

instance surjective_gammaOneToGammaZeroRep_left (X : EllObj B) :
    Surjective (gammaOneToGammaZeroRep hN X).left :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).surjective_fppfQuotientπ_left _ X

variable (B N) in
/-- **The moduli problem `[Γ₀(N)]` is finite over `Ell/B` where `N` is invertible.** -/
theorem hasProperty_isFinite_gammaZeroRelRepData :
    (gammaZeroRelRepData B N hN).HasProperty @IsFinite :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).hasProperty_isFinite_fppfQuotient _

variable (B N) in
/-- **The moduli problem `[Γ₀(N)]` is étale over `Ell/B` where `N` is invertible.** -/
theorem hasProperty_etale_gammaZeroRelRepData :
    (gammaZeroRelRepData B N hN).HasProperty @Etale :=
  have := (RelRepData.hasProperty_iff _).1 (hasProperty_etale_gammaOneRelRepData B N hN)
  (gammaOneRelRepData B N).hasProperty_etale_fppfQuotient _

include hN

/-- The number of `[Γ₀(N)]`-structures on an elliptic curve over an algebraically closed field over
`B` is `ψ(N)`. -/
private theorem natCard_gammaZero_obj {K : Type u} [Field K] [IsAlgClosed K]
    (b : Spec (.of K) ⟶ B) (E : EllipticCurveGeom (Spec (.of K))) :
    (Nat.card ((gammaZero B N).obj (op ⟨_, b, E⟩)) : ℤ) = ArithmeticFunction.dedekindPsi N := by
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  rw [Nat.card_congr (gammaZeroEquiv _)]
  exact natCard_isCyclicSubgroup_of_isAlgClosed E <| (Spec.natCast_residueField_ne_zero_iff p).mp
    (b.natCast_residueField_ne_zero_iff.mpr (hN _))

/-- **The rank of `[Γ₀(N)]`.** Where `N` is invertible on `B`, every scheme representing `[Γ₀(N)]`
over an object `(E/S)` of `Ell/B` has rank `ψ(N) = N ∏_{p ∣ N} (1 + p⁻¹)` over `S`, the number of
cyclic subgroups of order `N` in each geometric fibre. -/
theorem finrank_gammaZero_rep_hom (D : (gammaZero B N).RelRepData) (X : EllObj B) (s : X.base) :
    ((D.rep X).hom.finrank s : ℤ) = ArithmeticFunction.dedekindPsi N :=
  D.finrank_rep_hom_eq
    ((D.hasProperty_congr _ _).mpr (hasProperty_isFinite_gammaZeroRelRepData B N hN))
    ((D.hasProperty_congr _ _).mpr (hasProperty_etale_gammaZeroRelRepData B N hN))
    (natCard_gammaZero_obj hN) X s

/-- **The moduli problem `[Γ₀(N)]` is surjective over `Ell/B` where `N` is invertible**: every
elliptic curve has a cyclic subgroup of order `N` over some covering of its base. -/
theorem hasProperty_surjective_gammaZero (D : (gammaZero B N).RelRepData) :
    D.HasProperty @Surjective := by
  refine D.hasProperty_surjective_iff.mpr fun X s ↦ ?_
  have hN0 : N ≠ 0 := fun h ↦ hN (X.structureMap s) (by simp [h])
  refine ⟨Over.mk (X.base.fromSpecAlgebraicClosure s), ?_, (Nat.card_pos_iff.mp ?_).1⟩
  · obtain ⟨p⟩ : Nonempty (Spec (.of (AlgebraicClosure (X.base.residueField s)))) := inferInstance
    exact ⟨p, Scheme.fromSpecAlgebraicClosure_apply _ s p⟩
  · have h := natCard_gammaZero_obj hN (X.base.fromSpecAlgebraicClosure s ≫ X.structureMap)
      (X.curve.baseChange (X.base.fromSpecAlgebraicClosure s))
    exact_mod_cast h.symm ▸ ArithmeticFunction.dedekindPsi_pos hN0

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
  rw [← ModuliProblem.finrank_gammaZero_rep_hom hN' D X ((𝟙 X.base) p),
    D.finrank_rep_hom_apply X (𝟙 X.base) p]
  exact_mod_cast Nat.card_congr ((ModuliProblem.gammaZeroEquiv X).symm.trans e.symm)

end TauCeti.AlgebraicGeometry
