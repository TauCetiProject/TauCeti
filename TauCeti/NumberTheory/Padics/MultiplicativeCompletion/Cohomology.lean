/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Reciprocity
public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic
import Mathlib.NumberTheory.Padics.LocalField
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.NumberTheory.ClassFieldTheory.Local.CohomologicalDimension.Strict
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClassModule.Sylow

/-!
# The low-degree cohomology of `A(L)`

Let `L/K` be a finite Galois extension of `p`-adic fields with group `G = Gal(L/K)`, and let
`A(L) = lim_m Lˣ/(Lˣ)^(p^m)` be the `p`-adic completion of `Lˣ`, a `ℤ_p`-representation of `G`.
Through local reciprocity (`TauCeti.padicCompletionUnitsEquivAbelianizationProP`), `A(L)` is the
class module `V^ab(p)` of `G_K ⧸ V ≃ G`, where `V = G_L`, equivariantly
(`TauCeti.padicCompletionUnitsEquivAbelianizationProP_smul`). As `scd_p G_K = 2` (NSW (7.2.5)),
NSW (3.6.4) computes the low-degree cohomology of the class module, and this file reads it on
`A(L)`:

* for every subgroup `S` of `G`, `H¹(S, A(L)) = 0` and `H²(S, A(L))` is cyclic of order the
  `p`-part of `#S`; in particular `H²(S, A(L))` has order `#S` when `S` is a `p`-group;
* `H²(G, A(L))` is cyclic of order the `p`-part of `#G`, and one class generates after
  restriction to every subgroup.

These are the inputs of Tate's theorem for `A(L)` on the `p`-subgroups of `G`.

## Main statements

* `TauCeti.isZero_groupCohomology_one_res_padicCompletionUnits`: `H¹(S, A(L)) = 0`.
* `TauCeti.exists_zmultiples_eq_top_groupCohomology_two_res_padicCompletionUnits`: `H²(S, A(L))`
  is cyclic of order `p ^ v_p(#S)`.
* `TauCeti.exists_zmultiples_eq_top_restriction_groupCohomology_two_padicCompletionUnits`:
  one class restricts to a generator on every subgroup.
* `TauCeti.natCard_groupCohomology_two_res_padicCompletionUnits`: `#H²(S, A(L)) = #S` for a
  `p`-subgroup `S`.
* `TauCeti.exists_zmultiples_eq_top_groupCohomology_two_padicCompletionUnits`: `H²(G, A(L))` is
  cyclic of order `p ^ v_p(#G)`.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (3.6.4) and
  (7.2.5).
-/

public section

namespace TauCeti

open CategoryTheory Limits ContCohomology

variable (p : ℕ) [Fact p.Prime]

section ClassModule

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]

/-- Local reciprocity for `A(L)`, as an additive isomorphism from the class module `V^ab(p)`. -/
private noncomputable def classModuleAddEquiv (ι : L →ₐ[K] SeparableClosure K) :
    Additive (abelianizationProP p (AbsoluteGaloisGroup K) (galoisSubgroup K L ι).toSubgroup) ≃+
      Rep.of (padicCompletionUnitsRepresentation p L K) :=
  (padicCompletionUnitsEquivAbelianizationProP p K L ι).symm.toMulEquiv.toAdditive

/-- `classModuleAddEquiv` is the inverse of local reciprocity, read additively. -/
private theorem classModuleAddEquiv_apply (ι : L →ₐ[K] SeparableClosure K)
    (m : Additive (abelianizationProP p (AbsoluteGaloisGroup K)
      (galoisSubgroup K L ι).toSubgroup)) :
    classModuleAddEquiv p K L ι m =
      Additive.ofMul ((padicCompletionUnitsEquivAbelianizationProP p K L ι).symm m.toMul) :=
  (rfl)

variable [Normal K L] in
/-- `classModuleAddEquiv` intertwines the action of `G_K ⧸ V` on `V^ab(p)` with the action of
`Gal(L/K)` on `A(L)`, along `G_K ⧸ V ≃ Gal(L/K)`. -/
private theorem classModuleAddEquiv_smul (ι : L →ₐ[K] SeparableClosure K)
    (q : AbsoluteGaloisGroup K ⧸ (galoisSubgroup K L ι).toSubgroup)
    (m : Additive (abelianizationProP p (AbsoluteGaloisGroup K)
      (galoisSubgroup K L ι).toSubgroup)) :
    classModuleAddEquiv p K L ι (q • m) =
      (Rep.of (padicCompletionUnitsRepresentation p L K)).ρ
        (quotientGaloisSubgroupEquiv K L ι q) (classModuleAddEquiv p K L ι m) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    set e := padicCompletionUnitsEquivAbelianizationProP p K L ι
    obtain ⟨z, rfl⟩ : ∃ z, Additive.ofMul (e z) = m := ⟨e.symm m.toMul, by simp⟩
    rw [quotientGaloisSubgroupEquiv_mk, classModuleAddEquiv_apply, classModuleAddEquiv_apply]
    simp [Additive.toMul_smul, ← padicCompletionUnitsEquivAbelianizationProP_smul, e,
      padicCompletionUnitsRepresentation_apply, padicCompletionUnitsLinearMap_apply]

end ClassModule

/-- For a finite normal extension `L/K` of finite extensions of `ℚ_p`, local reciprocity identifies
the class module `V^ab(p)` with `A(L)`, equivariantly along `G_K ⧸ V ≃ Gal(L/K)`. The local-field
structure of `L` is only used in the proof. -/
private theorem exists_classModuleAddEquiv (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Normal K L] [Algebra ℚ_[p] L] [Module.Finite ℚ_[p] L]
    (ι : L →ₐ[K] SeparableClosure K) :
    ∃ ψ : Additive (abelianizationProP p (AbsoluteGaloisGroup K)
        (galoisSubgroup K L ι).toSubgroup) ≃+ Rep.of (padicCompletionUnitsRepresentation p L K),
      ∀ (q : AbsoluteGaloisGroup K ⧸ (galoisSubgroup K L ι).toSubgroup) (m),
        ψ (q • m) = (Rep.of (padicCompletionUnitsRepresentation p L K)).ρ
          (quotientGaloisSubgroupEquiv K L ι q) (ψ m) := by
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have : Algebra.IsAlgebraic ℚ_[p] L := Algebra.IsAlgebraic.of_finite ℚ_[p] L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  let _ := algebraicExtensionValuativeRel ℚ_[p] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[p] L
  have := finiteExtension_isNonarchimedeanLocalField ℚ_[p] L
  exact ⟨classModuleAddEquiv p K L ι, classModuleAddEquiv_smul p K L ι⟩

section BaseField

variable (K : Type) [Field K] [Algebra ℚ_[p] K] [Module.Finite ℚ_[p] K]

/-- `scd_p G_K ≤ 2` for a finite extension `K` of `ℚ_p` (NSW (7.2.5)). The local-field structure of
`K` is only used in the proof. -/
private theorem strictCohomologicalDimensionAt_absoluteGaloisGroup_le_two :
    strictCohomologicalDimensionAt.{0} p (AbsoluteGaloisGroup K) ≤ 2 := by
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let _ := algebraicExtensionValuativeRel ℚ_[p] K
  let _ := algebraicExtensionNormedFieldTopology ℚ_[p] K
  have := finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  exact (ClassFieldTheory.strictCohomologicalDimensionAt_galSeparableClosure_eq_two (K := K) p).le

/-- The low-degree cohomology of a representation `B` of a group `H`, matched with `V^ab(p)` on
`W.map (mk' V) ≤ G_K ⧸ V` for an open `W ⊇ V` compatibly with the actions, read off from the class
module of `G_K` (NSW (3.6.4)): `H¹(H, B) = 0`, and `H²(H, B)` is cyclic of order the `p`-part of
`#H`. -/
private theorem groupCohomology_of_le {V W : Subgroup (AbsoluteGaloisGroup K)} [V.Normal]
    (hV : IsOpen (V : Set (AbsoluteGaloisGroup K))) (hVW : V ≤ W) {H : Type} [Group H]
    {B : Rep ℤ_[p] H} (φ : W.map (QuotientGroup.mk' V) ≃* H)
    (ψ : Additive (abelianizationProP p (AbsoluteGaloisGroup K) V) ≃+ B)
    (hψ : ∀ t m, ψ (t • m) = B.ρ (φ t) (ψ m)) :
    Subsingleton (groupCohomology B 1) ∧ ∃ u : groupCohomology B 2,
      AddSubgroup.zmultiples u = ⊤ ∧
        Nat.card (groupCohomology B 2) = p ^ padicValNat p (Nat.card H) := by
  have hp : p.Prime := Fact.out
  have hdim := strictCohomologicalDimensionAt_absoluteGaloisGroup_le_two p K
  have : DiscreteTopology (AbsoluteGaloisGroup K ⧸ V) := QuotientGroup.discreteTopology hV
  have := subsingleton_h1_map_abelianizationProP hp hdim hV hVW
  obtain ⟨hgen, hcard⟩ := explicitRes2_abelianizationProPClass_generates hp hdim hV hVW
  let E := explicitH2AddEquivGroupCohomology φ ψ hψ
  let u := explicitRes2 _ _ (W.map (QuotientGroup.mk' V)) (abelianizationProPClass p _ V hV)
  refine ⟨(explicitH1AddEquivGroupCohomology φ ψ hψ).symm.injective.subsingleton, E u, ?_, ?_⟩
  · have := AddMonoidHom.map_zmultiples E.toAddMonoidHom u
    rw [hgen, AddSubgroup.map_top_of_surjective _ E.surjective] at this
    exact this.symm
  · rw [← Nat.card_congr E.toEquiv, hcard, Nat.card_congr φ.toEquiv]

/-- Transport the class-module generator once, retaining its compatibility with restriction. -/
private theorem exists_restriction_generator {V : Subgroup (AbsoluteGaloisGroup K)} [V.Normal]
    (hV : IsOpen (V : Set (AbsoluteGaloisGroup K))) {H : Type} [Group H]
    {B : Rep ℤ_[p] H} (e : AbsoluteGaloisGroup K ⧸ V ≃* H)
    (ψ : Additive (abelianizationProP p (AbsoluteGaloisGroup K) V) ≃+ B)
    (hψ : ∀ t m, ψ (t • m) = B.ρ (e t) (ψ m)) :
    ∃ u : groupCohomology B 2, ∀ S : Subgroup H,
      AddSubgroup.zmultiples
        (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype B)) 2 u) = ⊤ := by
  have : DiscreteTopology (AbsoluteGaloisGroup K ⧸ V) := QuotientGroup.discreteTopology hV
  let E := explicitH2AddEquivGroupCohomology e ψ hψ
  let c := abelianizationProPClass p (AbsoluteGaloisGroup K) V hV
  refine ⟨E c, fun S ↦ ?_⟩
  let T := S.comap e.toMonoidHom
  let W := T.comap (QuotientGroup.mk' V)
  have hmap : W.map (QuotientGroup.mk' V) = T :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective V) T
  have hTS : T.map e.toMonoidHom = S := Subgroup.map_comap_eq_self_of_surjective e.surjective S
  let eS := Subgroup.congrOfMapEq e hTS
  have heS (t : T) : (eS t : H) = e t := Subgroup.coe_congrOfMapEq_apply e hTS t
  let ES := explicitH2AddEquivGroupCohomology (B := Rep.res S.subtype B) eS ψ
    (fun t m ↦ (hψ t m).trans (by simp [heS]))
  have hdim := strictCohomologicalDimensionAt_absoluteGaloisGroup_le_two p K
  have hgen := (explicitRes2_abelianizationProPClass_generates
    (Fact.out : p.Prime) hdim hV (QuotientGroup.le_comap_mk' V T)).1
  rw [hmap] at hgen
  have h : AddSubgroup.zmultiples (ES (explicitRes2 _ _ T c)) = ⊤ := by
    calc
      _ = (AddSubgroup.zmultiples (explicitRes2 _ _ T c)).map ES.toAddMonoidHom :=
        (AddMonoidHom.map_zmultiples ES.toAddMonoidHom _).symm
      _ = (⊤ : AddSubgroup (H2 T _)).map ES.toAddMonoidHom := congrArg _ hgen
      _ = ⊤ := AddSubgroup.map_top_of_surjective _ ES.surjective
  exact (congrArg AddSubgroup.zmultiples
    (explicitH2AddEquivGroupCohomology_explicitRes2 e ψ hψ T S eS heS c)).symm.trans h

end BaseField

section PadicCompletionUnits

variable (K L : Type) [Field K] [Field L] [Algebra K L] [Normal K L]
  [Algebra ℚ_[p] K] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] K L] [Module.Finite ℚ_[p] L]

/-- Both statements on a subgroup `S`, through the pair `V ◁ W` with `W` the preimage of `S` in
`G_K`. -/
private theorem groupCohomology_res_padicCompletionUnits (S : Subgroup (L ≃ₐ[K] L)) :
    Subsingleton (groupCohomology
        (Rep.res S.subtype (Rep.of (padicCompletionUnitsRepresentation p L K))) 1) ∧
      ∃ u : groupCohomology
          (Rep.res S.subtype (Rep.of (padicCompletionUnitsRepresentation p L K))) 2,
        AddSubgroup.zmultiples u = ⊤ ∧
          Nat.card (groupCohomology
            (Rep.res S.subtype (Rep.of (padicCompletionUnitsRepresentation p L K))) 2) =
            p ^ padicValNat p (Nat.card S) := by
  have : Module.Finite ℚ_[p] K := .left ℚ_[p] K L
  have : FiniteDimensional K L := .right ℚ_[p] K L
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  obtain ⟨ψ, hψ⟩ := exists_classModuleAddEquiv p K L ι
  let V := (galoisSubgroup K L ι).toSubgroup
  let e : AbsoluteGaloisGroup K ⧸ V ≃* (L ≃ₐ[K] L) :=
    (quotientGaloisSubgroupEquiv K L ι).toMulEquiv
  -- `S` is the image of `T ≤ G_K ⧸ V`, which is the image of its preimage `W ≤ G_K`.
  let T : Subgroup (AbsoluteGaloisGroup K ⧸ V) := S.comap e.toMonoidHom
  let W : Subgroup (AbsoluteGaloisGroup K) := T.comap (QuotientGroup.mk' V)
  have hmap : W.map (QuotientGroup.mk' V) = T :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective V) T
  have hTS : T.map e.toMonoidHom = S := Subgroup.map_comap_eq_self_of_surjective e.surjective S
  exact groupCohomology_of_le p K (galoisSubgroup K L ι).isOpen (QuotientGroup.le_comap_mk' V T)
    (B := Rep.res S.subtype (Rep.of (padicCompletionUnitsRepresentation p L K)))
    (((MulEquiv.subgroupCongr hmap).trans (e.subgroupMap T)).trans (MulEquiv.subgroupCongr hTS))
    ψ fun t m ↦ hψ t m

/-- **`H¹` of `A(L)` vanishes on every subgroup** (NSW (3.6.4), read through local reciprocity):
`H¹(S, A(L)) = 0` for every subgroup `S` of `Gal(L/K)`. -/
theorem isZero_groupCohomology_one_res_padicCompletionUnits (S : Subgroup (L ≃ₐ[K] L)) :
    IsZero (groupCohomology
      (Rep.res S.subtype (Rep.of (padicCompletionUnitsRepresentation p L K))) 1) :=
  have := (groupCohomology_res_padicCompletionUnits p K L S).1
  ModuleCat.isZero_of_subsingleton _

/-- **`H²` of `A(L)` on a subgroup is cyclic of order the `p`-part of the subgroup** (NSW (3.6.4),
read through local reciprocity): for every subgroup `S` of `Gal(L/K)`, some class `u` generates
`H²(S, A(L))`, and this group has order `p ^ v_p(#S)`. -/
theorem exists_zmultiples_eq_top_groupCohomology_two_res_padicCompletionUnits
    (S : Subgroup (L ≃ₐ[K] L)) :
    ∃ u : groupCohomology
        (Rep.res S.subtype (Rep.of (padicCompletionUnitsRepresentation p L K))) 2,
      AddSubgroup.zmultiples u = ⊤ ∧
        Nat.card (groupCohomology
          (Rep.res S.subtype (Rep.of (padicCompletionUnitsRepresentation p L K))) 2) =
          p ^ padicValNat p (Nat.card S) := by
  exact (groupCohomology_res_padicCompletionUnits p K L S).2

/-- **One class of `A(L)` generates after every restriction** (NSW (3.6.4)). Unlike choosing
separate generators for the subgroups, this supplies the compatible class required by the
Tate splitting-module construction. The class is transported from the class module through
local reciprocity. -/
theorem exists_zmultiples_eq_top_restriction_groupCohomology_two_padicCompletionUnits :
    ∃ u : groupCohomology (Rep.of (padicCompletionUnitsRepresentation p L K)) 2,
      ∀ S : Subgroup (L ≃ₐ[K] L),
        AddSubgroup.zmultiples
          (groupCohomology.map S.subtype
            (𝟙 (Rep.res S.subtype (Rep.of (padicCompletionUnitsRepresentation p L K))))
            2 u) = ⊤ := by
  have : Module.Finite ℚ_[p] K := .left ℚ_[p] K L
  have : FiniteDimensional K L := .right ℚ_[p] K L
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  obtain ⟨ψ, hψ⟩ := exists_classModuleAddEquiv p K L ι
  exact exists_restriction_generator p K (galoisSubgroup K L ι).isOpen
    (quotientGaloisSubgroupEquiv K L ι).toMulEquiv ψ hψ

/-- **`H²` of `A(L)` on a `p`-subgroup has the order of the subgroup** (NSW (3.6.4), read through
local reciprocity): `#H²(S, A(L)) = #S` for every `p`-subgroup `S` of `Gal(L/K)`. -/
theorem natCard_groupCohomology_two_res_padicCompletionUnits
    (S : Subgroup (L ≃ₐ[K] L)) (hS : IsPGroup p S) :
    Nat.card (groupCohomology
      (Rep.res S.subtype (Rep.of (padicCompletionUnitsRepresentation p L K))) 2) =
      Nat.card S := by
  obtain ⟨-, -, hcard⟩ := exists_zmultiples_eq_top_groupCohomology_two_res_padicCompletionUnits
    p K L S
  -- `S` is finite because `L` is finite over `ℚ_[p]`, hence over `K`.
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ_[p] K L
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hS
  rw [hcard, hn, Nat.padicValNat_def, Nat.multiplicity_prime_pow]

/-- **`H²(Gal(L/K), A(L))` is cyclic of order the `p`-part of `[L : K]`** (NSW (3.6.4), read
through local reciprocity): some class `u` generates `H²(Gal(L/K), A(L))`, and this group has
order `p ^ v_p(#Gal(L/K))`. The generator is the image of the class `u_{G_K/V}(p)` of the class
module. -/
theorem exists_zmultiples_eq_top_groupCohomology_two_padicCompletionUnits :
    ∃ u : groupCohomology (Rep.of (padicCompletionUnitsRepresentation p L K)) 2,
      AddSubgroup.zmultiples u = ⊤ ∧
        Nat.card (groupCohomology (Rep.of (padicCompletionUnitsRepresentation p L K)) 2) =
          p ^ padicValNat p (Nat.card (L ≃ₐ[K] L)) := by
  have : Module.Finite ℚ_[p] K := .left ℚ_[p] K L
  have : FiniteDimensional K L := .right ℚ_[p] K L
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  obtain ⟨ψ, hψ⟩ := exists_classModuleAddEquiv p K L ι
  let V := (galoisSubgroup K L ι).toSubgroup
  have hmap : (⊤ : Subgroup (AbsoluteGaloisGroup K)).map (QuotientGroup.mk' V) = ⊤ :=
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective V)
  exact (groupCohomology_of_le p K (galoisSubgroup K L ι).isOpen le_top
    (((MulEquiv.subgroupCongr hmap).trans Subgroup.topEquiv).trans
      (quotientGaloisSubgroupEquiv K L ι).toMulEquiv)
    ψ fun t m ↦ hψ t m).2

end PadicCompletionUnits

end TauCeti
