/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.HeckeOrbit
public import TauCeti.Geometry.Shimura.Reciprocity.SpecialPair
public import TauCeti.Geometry.Shimura.ShimuraData.ReflexNorm.Functoriality
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Tower.Absolute
import TauCeti.Geometry.Shimura.ShimuraData.Conjugation

/-!
# Reciprocity at special points: independence of choices and functoriality

Let `(G, X)` be a pure Shimura datum, `K` an open subgroup of `G(𝔸_f)` and `P = (T, h)` a special
pair with reflex field `E`. For `σ ∈ G_E^ab` and `a ∈ G(𝔸_f)`, the point `σ[h, a]_K` prescribed by
the reciprocity law, `TauCeti.Shimura.PureDatum.SpecialPair.galoisConj`, is defined in terms of the
torus `T` and the representative `(h, a)`. This file proves that it depends only on the point
`[h, a]_K` of `Sh_K(G, X)`, and that it is functorial in the datum.

Both statements are cases of the following one. Let `g : (G, X) → (G', X')` be a morphism of data
that induces a map `Sh_K(G, X) → Sh_L(G', X')`, and let `Q = (T', h')` be a special pair of
`(G', X')` such that this map sends `[h, a]_K` to `[h', b]_L`. Then the reflex field `E'` of `Q` is
contained in `E`, and the map sends `σ[h, a]_K` to `σ'[h', b]_L`, where `σ'` is the image of `σ` in
`G_{E'}^ab`. No relation between `T` and `T'` is assumed. For `g = 1` this is the independence of
the special pair and of the representative.

The reason is that the homomorphism `r_h : Res_{E/ℚ} 𝔾ₘ → G` depends only on `h`
(`TauCeti.Shimura.PureDatum.SpecialPair.reflexNorm_comp_mkQuotient_comp`), and that conjugation by
`q ∈ G(ℚ)` carries it to `r_{q h}`.

It follows that `G_E^ab` acts on the Hecke orbit of `h`, the set of the points `[h, a]_K` for fixed
`h` and varying `a`. On a canonical model of the Shimura variety this is the Galois action on these
points. Each of them has finitely many conjugates.

## Main definitions

* `TauCeti.Shimura.PureDatum.SpecialPair.galoisAction`: the action of `G_E^ab` on the Hecke orbit
  of `h`.

## Main results

* `TauCeti.Shimura.PureDatum.SpecialPair.map_galoisConj_finiteIdeleArtinMap` and
  `TauCeti.Shimura.PureDatum.SpecialPair.map_galoisConj`: functoriality, in terms of finite ideles
  and in terms of Galois groups.
* `TauCeti.Shimura.PureDatum.SpecialPair.galoisConj_eq_galoisConj_of_mk_eq_mk`: independence of the
  special pair and of the representative.
* `TauCeti.Shimura.PureDatum.SpecialPair.levelMap_galoisAction`,
  `TauCeti.Shimura.PureDatum.SpecialPair.rightTranslation_galoisAction`: the action commutes with
  change of level and with right translation by `G(𝔸_f)`.
* `TauCeti.Shimura.PureDatum.SpecialPair.map_galoisAction`: functoriality of the action.
* `TauCeti.Shimura.PureDatum.SpecialPair.finite_range_galoisAction`: a point `[h, a]_K` has finitely
  many conjugates.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §12, Definition
  12.8, p. 114.
* J. S. Milne, *Descent for Shimura varieties*, Michigan Math. J. 46 (1999), §2.
-/

public section

open CategoryTheory IsDedekindDomain NumberField TauCeti.ClassFieldTheory
open TauCeti.GlobalNumberFields
open TauCeti.Shimura.AnalyticPoints
  (heckeOrbit mem_heckeOrbit image_levelMap_heckeOrbit image_rightTranslation_heckeOrbit
    mapsTo_map_heckeOrbit_of_map_mk_eq_mk)
open scoped TauCeti.PointTopology

namespace TauCeti.Shimura.PureDatum.SpecialPair

open AdelicPoints (LocallySymmetricSpace)

noncomputable section

variable {D D' : PureDatum} {K : Subgroup D.FiniteAdelicPoints} {L : Subgroup D'.FiniteAdelicPoints}

/-! ### Functoriality -/

section Functoriality

variable {P : D.SpecialPair} {Q : D'.SpecialPair} {a : D.FiniteAdelicPoints}
  {b : D'.FiniteAdelicPoints}

/-- If a morphism of data sends the special point `[h, a]_K` to the special point `[h', b]_L`, then
the reflex field of `(T', h')` is contained in that of `(T, h)`. -/
theorem reflexField_le_of_map_mk_eq_mk (g : D ⟶ D')
    (hg : ∀ k ∈ K, g.mapFiniteAdelicPoints k ∈ L)
    (h : AnalyticPoints.map g hg (.mk K P.point a) = .mk L Q.point b) :
    Q.datum.reflexField ≤ P.datum.reflexField := by
  rw [AnalyticPoints.map_mk, LocallySymmetricSpace.mk_eq_mk_iff] at h
  obtain ⟨q, k, -, hq, -⟩ := h
  exact reflexField_le_of_mapPoint_eq (g ≫ conj q) (by rw [comp_mapPoint, conj_mapPoint, hq])

variable [Algebra Q.datum.reflexField P.datum.reflexField]
  [IsScalarTower Q.datum.reflexField P.datum.reflexField ℂ]

/-- **Functoriality of the reciprocity law, on finite ideles.** Suppose that a morphism of data
sends the special point `[h, a]_K` to the special point `[h', b]_L`, with reflex fields `E' ⊆ E`.
For a finite idele `s` of `E`, it sends `art_E(s)[h, a]_K` to `art_{E'}(N_{E/E'}(s))[h', b]_L`. -/
theorem map_galoisConj_finiteIdeleArtinMap (g : D ⟶ D')
    (hg : ∀ k ∈ K, g.mapFiniteAdelicPoints k ∈ L) (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (hL : IsOpen (L : Set D'.FiniteAdelicPoints))
    (h : AnalyticPoints.map g hg (.mk K P.point a) = .mk L Q.point b)
    (s : (FiniteAdeleRing (𝓞 P.datum.reflexField) P.datum.reflexField)ˣ) :
    AnalyticPoints.map g hg (P.galoisConj hK (finiteIdeleArtinMap _ s) a) =
      Q.galoisConj hL (finiteIdeleArtinMap _
        (Units.map (finiteAdeleNorm Q.datum.reflexField P.datum.reflexField) s)) b := by
  rw [AnalyticPoints.map_mk, LocallySymmetricSpace.mk_eq_mk_iff] at h
  obtain ⟨q, k, hk, hq, rfl⟩ := h
  -- `g` followed by conjugation by `q` sends `h` to `h'`, so it carries `r_h(s)` to `r_{h'}(N(s))`
  have hr := mapFiniteAdelicPoints_finiteIdelicReflexNorm (P := P) (Q := Q) (g ≫ conj q)
    (by rw [comp_mapPoint, conj_mapPoint, hq]) s
  rw [comp_mapFiniteAdelicPoints, conj_mapFiniteAdelicPoints] at hr
  rw [galoisConj_finiteIdeleArtinMap, galoisConj_finiteIdeleArtinMap, AnalyticPoints.map_mk,
    map_mul, ← hr, hq, ← mul_assoc, LocallySymmetricSpace.mk_mul_of_mem _ _ hk,
    ← LocallySymmetricSpace.mk_smul_smul q]
  simp [AdelicPoints.rational_smul_def, mul_assoc]

variable [Algebra (AlgebraicClosure Q.datum.reflexField) (AlgebraicClosure P.datum.reflexField)]
  [IsScalarTower Q.datum.reflexField (AlgebraicClosure Q.datum.reflexField)
    (AlgebraicClosure P.datum.reflexField)]

/-- **Functoriality of the reciprocity law.** Suppose that a morphism of data sends the special
point `[h, a]_K` to the special point `[h', b]_L`, with reflex fields `E' ⊆ E`. For `σ ∈ G_E`, it
sends `σ[h, a]_K` to `σ'[h', b]_L`, where `σ'` is the image of `σ` in `G_{E'}`. -/
theorem map_galoisConj (g : D ⟶ D') (hg : ∀ k ∈ K, g.mapFiniteAdelicPoints k ∈ L)
    (hK : IsOpen (K : Set D.FiniteAdelicPoints)) (hL : IsOpen (L : Set D'.FiniteAdelicPoints))
    (h : AnalyticPoints.map g hg (.mk K P.point a) = .mk L Q.point b)
    (σ : Field.absoluteGaloisGroup P.datum.reflexField) :
    AnalyticPoints.map g hg (P.galoisConj hK σ a) =
      Q.galoisConj hL (Field.absoluteGaloisGroup.mapOfAlgebra Q.datum.reflexField
        P.datum.reflexField σ) b := by
  obtain ⟨s, hs⟩ := surjective_finiteIdeleArtinMap P.datum.reflexField σ
  rw [← hs, map_galoisConj_finiteIdeleArtinMap g hg hK hL h,
    s.finiteIdeleArtinMap_unitsMap_finiteAdeleNorm σ hs.symm]

end Functoriality

/-! ### Independence of the special pair and of the representative -/

section Independence

/-- The reflex field of a special pair `(T, h)` depends only on the point `[h, a]_K`. -/
theorem reflexField_eq_of_mk_eq_mk {P Q : D.SpecialPair} {a b : D.FiniteAdelicPoints}
    (h : LocallySymmetricSpace.mk K P.point a = .mk K Q.point b) :
    P.datum.reflexField = Q.datum.reflexField :=
  le_antisymm
    (reflexField_le_of_map_mk_eq_mk (K := K) (L := K) (𝟙 D) (by simp) (by simpa using h.symm))
    (reflexField_le_of_map_mk_eq_mk (K := K) (L := K) (𝟙 D) (by simp) (by simpa using h))

/-- **The conjugate of a special point is well defined.** If two special pairs `P = (T, h)` and
`Q = (T', h')` give the same point `[h, a]_K = [h', b]_K`, then `σ[h, a]_K = σ[h', b]_K`. The reflex
fields of `P` and `Q` are equal as subfields of `ℂ` (`reflexField_eq_of_mk_eq_mk`), but not by
definition, so `σ` is transported from one absolute Galois group to the other. -/
theorem galoisConj_eq_galoisConj_of_mk_eq_mk {P Q : D.SpecialPair} {a b : D.FiniteAdelicPoints}
    [Algebra Q.datum.reflexField P.datum.reflexField]
    [IsScalarTower Q.datum.reflexField P.datum.reflexField ℂ]
    [Algebra (AlgebraicClosure Q.datum.reflexField) (AlgebraicClosure P.datum.reflexField)]
    [IsScalarTower Q.datum.reflexField (AlgebraicClosure Q.datum.reflexField)
      (AlgebraicClosure P.datum.reflexField)]
    (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (h : LocallySymmetricSpace.mk K P.point a = .mk K Q.point b)
    (σ : Field.absoluteGaloisGroup P.datum.reflexField) :
    P.galoisConj hK σ a = Q.galoisConj hK (Field.absoluteGaloisGroup.mapOfAlgebra
      Q.datum.reflexField P.datum.reflexField σ) b := by
  simpa using map_galoisConj (𝟙 D) (by simp) hK hK (by simpa using h) σ

variable (P : D.SpecialPair) (hK : IsOpen (K : Set D.FiniteAdelicPoints))

/-- **Independence of the representative.** For a fixed special pair `(T, h)`, the conjugate
`σ[h, a]_K` depends only on the point `[h, a]_K`. -/
theorem galoisConj_congr {a b : D.FiniteAdelicPoints}
    (h : LocallySymmetricSpace.mk K P.point a = .mk K P.point b)
    (σ : Field.absoluteGaloisGroupAbelianization P.datum.reflexField) :
    P.galoisConj hK σ a = P.galoisConj hK σ b := by
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective σ
  have hσ : Field.absoluteGaloisGroup.mapOfAlgebra P.datum.reflexField P.datum.reflexField σ = σ :=
    AlgEquiv.ext fun x ↦ absoluteGaloisGroup_mapOfAlgebra_commutes _ _ σ x
  simpa only [hσ] using galoisConj_eq_galoisConj_of_mk_eq_mk hK h σ

/-- **Conjugation by a product**: if `τ[h, a]_K = [h, b]_K`, then `(σ τ)[h, a]_K = σ[h, b]_K`. -/
theorem galoisConj_mul_of_eq_mk {a b : D.FiniteAdelicPoints}
    {τ : Field.absoluteGaloisGroupAbelianization P.datum.reflexField}
    (h : P.galoisConj hK τ a = .mk K P.point b)
    (σ : Field.absoluteGaloisGroupAbelianization P.datum.reflexField) :
    P.galoisConj hK (σ * τ) a = P.galoisConj hK σ b := by
  obtain ⟨t, rfl⟩ := surjective_finiteIdeleArtinMap _ τ
  rw [galoisConj_finiteIdeleArtinMap] at h
  rw [galoisConj_mul_finiteIdeleArtinMap, P.galoisConj_congr hK h]

end Independence

/-! ### The action on the Hecke orbit of `h` -/

section Action

variable (P : D.SpecialPair) (hK : IsOpen (K : Set D.FiniteAdelicPoints))

/-- The conjugates of `[h, a]_K` lie in the Hecke orbit of `h`. -/
@[simp]
theorem galoisConj_mem_heckeOrbit
    (σ : Field.absoluteGaloisGroupAbelianization P.datum.reflexField)
    (a : D.FiniteAdelicPoints) : P.galoisConj hK σ a ∈ heckeOrbit K P.point := by
  obtain ⟨s, rfl⟩ := surjective_finiteIdeleArtinMap _ σ
  simp

/-- **The reciprocity action at a special point.** For an open subgroup `K` of `G(𝔸_f)` and a
special pair `(T, h)` with reflex field `E`, the group `G_E^ab` acts on the set of the points
`[h, a]_K` by `σ · [h, a]_K = σ[h, a]_K`. In particular `art_E(s)` sends `[h, a]_K` to
`[h, r_h(s) a]_K`, where `r_h : Res_{E/ℚ} 𝔾ₘ → G` is the reflex norm followed by `T → G`. -/
def galoisAction : Field.absoluteGaloisGroupAbelianization P.datum.reflexField →*
    Equiv.Perm (heckeOrbit K P.point) :=
  -- In `Function.End`, `1` is the identity function and `*` is composition, by definition.
  MonoidHom.toHomPerm
    { toFun σ z := ⟨P.galoisConj hK σ (mem_heckeOrbit.1 z.property).choose,
        P.galoisConj_mem_heckeOrbit hK σ _⟩
      map_one' := funext fun z ↦ Subtype.ext <|
        (P.galoisConj_one hK _).trans (mem_heckeOrbit.1 z.property).choose_spec
      map_mul' σ τ := funext fun _ ↦ Subtype.ext <| P.galoisConj_mul_of_eq_mk hK
        (mem_heckeOrbit.1 (P.galoisConj_mem_heckeOrbit hK τ _)).choose_spec.symm σ }

/-- The element `σ` sends the point `[h, a]_K` to its conjugate `σ[h, a]_K`. -/
@[simp]
theorem coe_galoisAction_mk (σ : Field.absoluteGaloisGroupAbelianization P.datum.reflexField)
    (a : D.FiniteAdelicPoints) (ha : LocallySymmetricSpace.mk K P.point a ∈ heckeOrbit K P.point) :
    (P.galoisAction hK σ ⟨.mk K P.point a, ha⟩ : AnalyticPoints D K) = P.galoisConj hK σ a := by
  rw [galoisAction, MonoidHom.toHomPerm_apply_apply]
  -- An element of `Function.End` is applied as a function, here the one given in `galoisAction`.
  exact P.galoisConj_congr hK (mem_heckeOrbit.1 ha).choose_spec σ

/-- The reciprocity action on the Hecke orbit of `h` commutes with change of level. -/
theorem levelMap_galoisAction {K' : Subgroup D.FiniteAdelicPoints}
    (hK' : IsOpen (K' : Set D.FiniteAdelicPoints)) (hKK' : K' ≤ K)
    (σ : Field.absoluteGaloisGroupAbelianization P.datum.reflexField)
    (z : heckeOrbit K' P.point) :
    LocallySymmetricSpace.levelMap (E := D.Point) hKK' (P.galoisAction hK' σ z) =
      P.galoisAction hK σ ⟨LocallySymmetricSpace.levelMap hKK' z,
        image_levelMap_heckeOrbit hKK' P.point ▸ Set.mem_image_of_mem _ z.property⟩ := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨a, rfl⟩ := mem_heckeOrbit.1 hz
  simp only [LocallySymmetricSpace.levelMap_mk, coe_galoisAction_mk, P.levelMap_galoisConj hK hK']

/-- The reciprocity action on the Hecke orbit of `h` commutes with right translation by
`G(𝔸_f)`. -/
theorem rightTranslation_galoisAction {K' : Subgroup D.FiniteAdelicPoints}
    (hK' : IsOpen (K' : Set D.FiniteAdelicPoints)) {g : D.FiniteAdelicPoints}
    (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ K')
    (σ : Field.absoluteGaloisGroupAbelianization P.datum.reflexField)
    (z : heckeOrbit K P.point) :
    LocallySymmetricSpace.rightTranslation (E := D.Point) g hg (P.galoisAction hK σ z) =
      P.galoisAction hK' σ ⟨LocallySymmetricSpace.rightTranslation g hg z,
        image_rightTranslation_heckeOrbit hg P.point ▸ Set.mem_image_of_mem _ z.property⟩ := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨a, rfl⟩ := mem_heckeOrbit.1 hz
  simp only [LocallySymmetricSpace.rightTranslation_mk, coe_galoisAction_mk,
    P.rightTranslation_galoisConj hK hK']

/-- **Functoriality of the reciprocity action.** Suppose that a morphism of data sends one special
point `[h, a]_K` to a special point `[h', b]_L`, with reflex fields `E' ⊆ E`. Then the map from the
Hecke orbit of `h` to that of `h'` is equivariant for `G_E → G_{E'}`. -/
theorem map_galoisAction {P : D.SpecialPair} {Q : D'.SpecialPair}
    [Algebra Q.datum.reflexField P.datum.reflexField]
    [IsScalarTower Q.datum.reflexField P.datum.reflexField ℂ]
    [Algebra (AlgebraicClosure Q.datum.reflexField) (AlgebraicClosure P.datum.reflexField)]
    [IsScalarTower Q.datum.reflexField (AlgebraicClosure Q.datum.reflexField)
      (AlgebraicClosure P.datum.reflexField)]
    {a : D.FiniteAdelicPoints} {b : D'.FiniteAdelicPoints} (g : D ⟶ D')
    (hg : ∀ k ∈ K, g.mapFiniteAdelicPoints k ∈ L) (hL : IsOpen (L : Set D'.FiniteAdelicPoints))
    (h : AnalyticPoints.map g hg (.mk K P.point a) = .mk L Q.point b)
    (σ : Field.absoluteGaloisGroup P.datum.reflexField) (z : heckeOrbit K P.point) :
    AnalyticPoints.map g hg (P.galoisAction hK σ z) =
      Q.galoisAction hL (Field.absoluteGaloisGroup.mapOfAlgebra Q.datum.reflexField
        P.datum.reflexField σ)
          ⟨AnalyticPoints.map g hg z, mapsTo_map_heckeOrbit_of_map_mk_eq_mk g hg h z.property⟩ := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨c, rfl⟩ := mem_heckeOrbit.1 hz
  obtain ⟨d, hd⟩ := mem_heckeOrbit.1 (mapsTo_map_heckeOrbit_of_map_mk_eq_mk g hg h hz)
  simp only [← hd, coe_galoisAction_mk]
  exact map_galoisConj g hg hK hL hd.symm σ

/-- The image of a point of the Hecke orbit under `σ` is locally constant in `σ`. -/
theorem isLocallyConstant_galoisAction (z : heckeOrbit K P.point) :
    IsLocallyConstant fun σ ↦ P.galoisAction hK σ z := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨a, rfl⟩ := mem_heckeOrbit.1 hz
  refine .desc _ Subtype.val ?_ Subtype.val_injective
  simpa only [Function.comp_def, coe_galoisAction_mk] using P.isLocallyConstant_galoisConj hK a

/-- The stabilizer in `G_E^ab` of a point `[h, a]_K` is open. So on a canonical model the point is
defined over a finite abelian extension of `E`. -/
theorem isOpen_setOf_galoisAction_eq (z : heckeOrbit K P.point) :
    IsOpen {σ | P.galoisAction hK σ z = z} :=
  (P.isLocallyConstant_galoisAction hK z).isOpen_fiber z

/-- A point `[h, a]_K` has finitely many conjugates under `G_E^ab`. -/
theorem finite_range_galoisAction (z : heckeOrbit K P.point) :
    (Set.range fun σ ↦ P.galoisAction hK σ z).Finite :=
  (P.isLocallyConstant_galoisAction hK z).range_finite

end Action

end

end TauCeti.Shimura.PureDatum.SpecialPair
