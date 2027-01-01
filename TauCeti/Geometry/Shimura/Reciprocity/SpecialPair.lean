/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.Map
public import TauCeti.Geometry.Shimura.Reciprocity.Torus

/-!
# Reciprocity at the special points of a Shimura variety

Let `(G, X)` be a pure Shimura datum and let `(T, h)` be a special pair, with inclusion `i : T → G`,
reflex field `E = E(T, h)` and reflex norm `r_h : 𝔸_{E,f}^× → T(𝔸_f)`. For an open subgroup `K` of
`G(𝔸_f)` and `a ∈ G(𝔸_f)`, this file defines the point

`σ[h, a]_K ∈ Sh_K(G, X)`, for `σ ∈ G_E^ab`,

by the reciprocity law `art_E(s)[h, a]_K = [h, i(r_h(s)) a]_K`, where `art_E` is the global Artin
map in the geometric normalization. This is the formula that Galois conjugation of special points is
required to satisfy on a canonical model of the Shimura variety.

The formula does not depend on the choice of the finite idele `s` with `art_E(s) = σ`. To see this,
let `K_a = {t ∈ T(𝔸_f) | a⁻¹ i(t) a ∈ K}`, an open subgroup of `T(𝔸_f)`. The inclusion `i` followed
by right translation by `a` is a map

`Sh_{K_a}(T, h) → Sh_K(G, X)`, `[h, t] ↦ [h, i(t) a]`,

and `σ[h, a]_K` is the image of `σ[h, 1]` for the action of `G_E^ab` on `Sh_{K_a}(T, h)`.

The conjugate is defined in terms of the special pair and the representative `a`. The file
`TauCeti.Geometry.Shimura.Reciprocity.Functoriality` proves that it depends only on the point
`[h, a]_K` of `Sh_K(G, X)`.

## Main definitions

* `TauCeti.Shimura.PureDatum.SpecialPair.torusLevel`: the subgroup `K_a` of `T(𝔸_f)`.
* `TauCeti.Shimura.PureDatum.SpecialPair.torusMap`: the map `Sh_{K_a}(T, h) → Sh_K(G, X)`.
* `TauCeti.Shimura.PureDatum.SpecialPair.galoisConj`: the point `σ[h, a]_K`.

## Main results

* `TauCeti.Shimura.PureDatum.SpecialPair.galoisConj_eq_mk`: the conjugate in terms of the
  reciprocity homomorphism of `(T, h)`.
* `TauCeti.Shimura.PureDatum.SpecialPair.galoisConj_finiteIdeleArtinMap`: the reciprocity law.
* `TauCeti.Shimura.PureDatum.SpecialPair.mk_finiteIdelicReflexNorm_mul_eq`: independence of the
  idele.
* `TauCeti.Shimura.PureDatum.SpecialPair.galoisConj_mul_finiteIdeleArtinMap`: conjugation by a
  product.
* `TauCeti.Shimura.PureDatum.SpecialPair.levelMap_galoisConj`,
  `TauCeti.Shimura.PureDatum.SpecialPair.rightTranslation_galoisConj`: compatibility with change of
  level and with right translation by `G(𝔸_f)`.
* `TauCeti.Shimura.PureDatum.SpecialPair.isLocallyConstant_galoisConj`: `σ[h, a]_K` is locally
  constant in `σ`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Definition 12.8,
  p. 114.
* J. S. Milne, *Descent for Shimura varieties*, Michigan Math. J. 46 (1999), §2.
-/

public section

open IsDedekindDomain NumberField TauCeti.ClassFieldTheory
open scoped TauCeti.PointTopology

namespace TauCeti.Shimura.PureDatum.SpecialPair

open AdelicPoints (LocallySymmetricSpace)

noncomputable section

variable {D : PureDatum} (P : D.SpecialPair) {K K' : Subgroup D.FiniteAdelicPoints}

/-- The reflex field `E(T, h)`. -/
local notation "E" => PureDatum.reflexField P.datum

variable (K) in
/-- The subgroup `K_a = {t ∈ T(𝔸_f) | a⁻¹ i(t) a ∈ K}` of `T(𝔸_f)`, for `a ∈ G(𝔸_f)`. -/
def torusLevel (a : D.FiniteAdelicPoints) : Subgroup P.datum.FiniteAdelicPoints :=
  K.comap ((MulAut.conj a⁻¹).toMonoidHom.comp P.inclusion.mapFiniteAdelicPoints.toMonoidHom)

/-- An element `t` lies in `K_a` exactly when `a⁻¹ i(t) a` lies in `K`. -/
@[simp]
theorem mem_torusLevel {a : D.FiniteAdelicPoints} {t : P.datum.FiniteAdelicPoints} :
    t ∈ P.torusLevel K a ↔ a⁻¹ * P.inclusion.mapFiniteAdelicPoints t * a ∈ K := by
  simp [torusLevel]

/-- If `K` is open, so is `K_a`. -/
theorem isOpen_torusLevel (hK : IsOpen (K : Set D.FiniteAdelicPoints))
    (a : D.FiniteAdelicPoints) :
    IsOpen (P.torusLevel K a : Set P.datum.FiniteAdelicPoints) := by
  have hc : Continuous fun t ↦ a⁻¹ * P.inclusion.mapFiniteAdelicPoints t * a :=
    (continuous_const.mul P.inclusion.mapFiniteAdelicPoints.continuous_toFun).mul continuous_const
  convert hK.preimage hc using 1
  ext t
  simp

/-! ### The map from the torus -/

variable (K) in
/-- The map `Sh_{K_a}(T, h) → Sh_K(G, X)`, `[h, t] ↦ [h, i(t) a]`, given by the inclusion of the
torus followed by right translation by `a`. -/
def torusMap (a : D.FiniteAdelicPoints) :
    AnalyticPoints P.datum (P.torusLevel K a) → AnalyticPoints D K :=
  LocallySymmetricSpace.rightTranslation a (U' := K.comap (MulAut.conj a⁻¹).toMonoidHom)
      (fun k hk ↦ by simpa using hk) ∘
    AnalyticPoints.map P.inclusion fun t ht ↦ by simpa using ht

/-- The map from the torus sends `[h, t]` to `[h, i(t) a]`. -/
@[simp]
theorem torusMap_mk (a : D.FiniteAdelicPoints) (x : P.datum.Point)
    (t : P.datum.FiniteAdelicPoints) :
    P.torusMap K a (.mk _ x t) = .mk K P.point (P.inclusion.mapFiniteAdelicPoints t * a) := by
  rw [torusMap, Function.comp_apply, AnalyticPoints.map_mk, inclusion_mapPoint,
    LocallySymmetricSpace.rightTranslation_mk]

/-! ### Conjugates of a special point -/

variable (hK : IsOpen (K : Set D.FiniteAdelicPoints))

/-- **The conjugate `σ[h, a]_K` of a special point** prescribed by the reciprocity law, for an open
subgroup `K` of `G(𝔸_f)`: the image of `σ[h, 1]` under the map `Sh_{K_a}(T, h) → Sh_K(G, X)`. -/
def galoisConj (σ : Field.absoluteGaloisGroupAbelianization E) (a : D.FiniteAdelicPoints) :
    AnalyticPoints D K :=
  P.torusMap K a (torusGaloisAction (P.isOpen_torusLevel hK a) σ (.mk _ default 1))

/-- **Conjugation through the reciprocity homomorphism.** If `g ∈ T(𝔸_f)` represents the image of
`σ` under `G_E^ab → T(𝔸_f) / closure(T(ℚ))`, then `σ[h, a]_K = [h, i(g) a]_K`. -/
theorem galoisConj_eq_mk {σ : Field.absoluteGaloisGroupAbelianization E}
    {g : P.datum.FiniteAdelicPoints} (hg : torusReciprocity P.torus P.lift σ = (g : _ ⧸ _))
    (a : D.FiniteAdelicPoints) :
    P.galoisConj hK σ a = .mk K P.point (P.inclusion.mapFiniteAdelicPoints g * a) := by
  simp [galoisConj, torusGaloisAction_eq_translationHom _ hg]

/-- **The reciprocity law at a special point**: `art_E(s)[h, a]_K = [h, i(r_h(s)) a]_K`. -/
@[simp]
theorem galoisConj_finiteIdeleArtinMap (s : (FiniteAdeleRing (𝓞 E) E)ˣ)
    (a : D.FiniteAdelicPoints) :
    P.galoisConj hK (finiteIdeleArtinMap E s) a = .mk K P.point
      (P.inclusion.mapFiniteAdelicPoints (finiteIdelicReflexNorm P.torus P.lift s) * a) := by
  simp [galoisConj]

/-- **The reciprocity law on full ideles.** The absolute global Artin map is in the arithmetic
normalization, hence the inverse. The infinite components of `y` do not contribute. -/
@[simp]
theorem galoisConj_absoluteGlobalArtinMap (y : IdeleGroup (𝓞 E) E) (a : D.FiniteAdelicPoints) :
    P.galoisConj hK (absoluteGlobalArtinMap E y) a = .mk K P.point
      ((P.inclusion.mapFiniteAdelicPoints
        (finiteIdelicReflexNorm P.torus P.lift (IdeleGroup.toFiniteIdele (𝓞 E) E y)))⁻¹ * a) := by
  simp [galoisConj]

include hK in
/-- **Independence of the idele.** For an open subgroup `K`, the point `[h, i(r_h(s)) a]_K` depends
on the finite idele `s` only through its Artin symbol. -/
theorem mk_finiteIdelicReflexNorm_mul_eq {s t : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (hst : finiteIdeleArtinMap E s = finiteIdeleArtinMap E t) (a : D.FiniteAdelicPoints) :
    LocallySymmetricSpace.mk K P.point
        (P.inclusion.mapFiniteAdelicPoints (finiteIdelicReflexNorm P.torus P.lift s) * a) =
      .mk K P.point
        (P.inclusion.mapFiniteAdelicPoints (finiteIdelicReflexNorm P.torus P.lift t) * a) := by
  rw [← P.galoisConj_finiteIdeleArtinMap hK, hst, galoisConj_finiteIdeleArtinMap]

/-- The identity fixes `[h, a]_K`. -/
@[simp]
theorem galoisConj_one (a : D.FiniteAdelicPoints) : P.galoisConj hK 1 a = .mk K P.point a := by
  simp [galoisConj]

/-- **Conjugation by a product**: `(σ art_E(s))[h, a]_K = σ[h, i(r_h(s)) a]_K`. -/
theorem galoisConj_mul_finiteIdeleArtinMap (σ : Field.absoluteGaloisGroupAbelianization E)
    (s : (FiniteAdeleRing (𝓞 E) E)ˣ) (a : D.FiniteAdelicPoints) :
    P.galoisConj hK (σ * finiteIdeleArtinMap E s) a = P.galoisConj hK σ
      (P.inclusion.mapFiniteAdelicPoints (finiteIdelicReflexNorm P.torus P.lift s) * a) := by
  obtain ⟨t, rfl⟩ := surjective_finiteIdeleArtinMap E σ
  rw [← map_mul, galoisConj_finiteIdeleArtinMap, galoisConj_finiteIdeleArtinMap, map_mul, map_mul,
    mul_assoc]

/-- The map from the torus carries the action of `G_E^ab` to conjugation of special points. -/
theorem torusMap_torusGaloisAction_mk (σ : Field.absoluteGaloisGroupAbelianization E)
    (a : D.FiniteAdelicPoints) (x : P.datum.Point) (t : P.datum.FiniteAdelicPoints) :
    P.torusMap K a (torusGaloisAction (P.isOpen_torusLevel hK a) σ (.mk _ x t)) =
      P.galoisConj hK σ (P.inclusion.mapFiniteAdelicPoints t * a) := by
  obtain ⟨s, rfl⟩ := surjective_finiteIdeleArtinMap E σ
  simp [mul_assoc]

/-- Conjugation of special points commutes with change of level. -/
theorem levelMap_galoisConj (hK' : IsOpen (K' : Set D.FiniteAdelicPoints)) (hKK' : K' ≤ K)
    (σ : Field.absoluteGaloisGroupAbelianization E) (a : D.FiniteAdelicPoints) :
    LocallySymmetricSpace.levelMap hKK' (P.galoisConj hK' σ a) = P.galoisConj hK σ a := by
  obtain ⟨s, rfl⟩ := surjective_finiteIdeleArtinMap E σ
  simp

/-- Conjugation of special points commutes with right translation by `G(𝔸_f)`. -/
theorem rightTranslation_galoisConj (hK' : IsOpen (K' : Set D.FiniteAdelicPoints))
    {g : D.FiniteAdelicPoints} (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ K')
    (σ : Field.absoluteGaloisGroupAbelianization E) (a : D.FiniteAdelicPoints) :
    LocallySymmetricSpace.rightTranslation g hg (P.galoisConj hK σ a) =
      P.galoisConj hK' σ (a * g) := by
  obtain ⟨s, rfl⟩ := surjective_finiteIdeleArtinMap E σ
  simp [mul_assoc]

/-- The conjugate `σ[h, a]_K` is locally constant in `σ`. -/
theorem isLocallyConstant_galoisConj (a : D.FiniteAdelicPoints) :
    IsLocallyConstant fun σ ↦ P.galoisConj hK σ a :=
  (isLocallyConstant_torusGaloisAction (P.isOpen_torusLevel hK a)).comp
    fun π ↦ P.torusMap K a (π (.mk _ default 1))

end

end TauCeti.Shimura.PureDatum.SpecialPair
