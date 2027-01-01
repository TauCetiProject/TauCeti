/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.BaseChange
public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Glue
public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.JMap
public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.KatzMazurQuotient
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Representability
public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.GammaOne
public import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.LevelBaseChange
import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.StandardLevel
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.BaseChange
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Normal
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Normal
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Reduced

/-!
# The modular curves `Y_H` between `Y₁(N)` and `Y₀(N)`

Let `N ≥ 4` be invertible on a scheme `B`, so that `[Γ₁(N)]` has a fine moduli scheme `Y₁(N)` over
`B`. The group `(ℤ/Nℤ)ˣ` acts on `Y₁(N)` by the diamond operators `⟨a⟩ : (E, P) ↦ (E, aP)`. For a
subgroup `H` of `(ℤ/Nℤ)ˣ`, this file constructs the modular curve `Y_H = Y₁(N)/H` and proves that it
is a smooth affine relative curve over `B`, when `B` is locally Noetherian with regular local rings.
An example is `B = Spec ℤ[1/N]`. The order of `H` need not be invertible on `B`.

The scheme `Y_H` is the coarse moduli scheme of the moduli problem `[Γ₁(N)]/H` of
`TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneQuotient`. Two pairs `(E, P)` and `(E', P')` over a
field have the same image in `Y_H` exactly when `(E, P)` is isomorphic to `(E', aP')` for some
`a ∈ H`. For `H = 1` the curve `Y_H` is `Y₁(N)`, and for `H = (ℤ/Nℤ)ˣ` it is the coarse moduli
scheme `Y₀(N)` of `[Γ₀(N)]`.

The operator `⟨-1⟩` is trivial on the scheme `Y₁(N)`, since negation is an isomorphism from `(E, P)`
to `(E, -P)`. So the action factors through `(ℤ/Nℤ)ˣ/{±1}`, and the quotients of `Y₁(N)` by the
subgroups of `(ℤ/Nℤ)ˣ/{±1}` are the curves `Y_H` for `H` containing `-1`.

## Main definitions

* `TauCeti.AlgebraicGeometry.yOneDiamond`: the action of `(ℤ/Nℤ)ˣ` on `Y₁(N)` by diamond operators,
  and `TauCeti.AlgebraicGeometry.yOneDiamondModNeg`: the induced action of `(ℤ/Nℤ)ˣ/{±1}`.
* `TauCeti.AlgebraicGeometry.yOneQuotient`: the modular curve `Y_H`, with its structure morphism
  `TauCeti.AlgebraicGeometry.yOneQuotientToBase` and the projection
  `TauCeti.AlgebraicGeometry.yOneQuotientπ` from `Y₁(N)`.
* `TauCeti.AlgebraicGeometry.yOneQuotientMap`: the projection `Y_H ⟶ Y_K` for `H ≤ K`.
* `TauCeti.AlgebraicGeometry.yOneQuotientCoarseModuliData`: `Y_H` as the coarse moduli scheme of
  `[Γ₁(N)]/H`.
* `TauCeti.AlgebraicGeometry.yOneQuotientTopCoarseModuliData`: `Y₁(N)/(ℤ/Nℤ)ˣ` as the coarse moduli
  scheme of `[Γ₀(N)]`.
* `TauCeti.AlgebraicGeometry.yOneQuotientTopIso`: the isomorphism from `Y₁(N)/(ℤ/Nℤ)ˣ` to any coarse
  moduli scheme `Y₀(N)` of `[Γ₀(N)]`.
* `TauCeti.AlgebraicGeometry.yOneQuotientToJLine`: the `j`-map of `Y_H`.
* `TauCeti.AlgebraicGeometry.yOneQuotientBaseChangeMap`: the morphism from `Y_H` over `B'` to `Y_H`
  over `B` above `p : B' ⟶ B`.

## Main results

* `TauCeti.AlgebraicGeometry.yOneDiamond_neg_one`: `⟨-1⟩` is trivial on `Y₁(N)`.
* `TauCeti.AlgebraicGeometry.isCategoricalQuotient_yOneQuotientπ` and
  `TauCeti.AlgebraicGeometry.isCategoricalQuotient_yOneQuotientπ_comap`: the projection to `Y_H` is
  the categorical quotient by `H`, for subgroups of `(ℤ/Nℤ)ˣ` and of `(ℤ/Nℤ)ˣ/{±1}`.
* `TauCeti.AlgebraicGeometry.isAffineHom_yOneQuotientToBase`,
  `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_one_yOneQuotientToBase` and
  `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_one_yOneQuotientToBase_away`: `Y_H` is a
  smooth affine relative curve over `B`, in particular over `ℤ[1/N]`.
* `TauCeti.AlgebraicGeometry.homEquiv_symm_base_comp_yOneQuotientπ_eq_iff`: when two points
  of `Y₁(N)` over a field have the same image in `Y_H`. For an elliptic curve with `j ≠ 0, 1728`
  this is so when they differ by `±H`
  (`TauCeti.AlgebraicGeometry.homEquiv_symm_base_comp_yOneQuotientπ_eq_iff_of_j_ne`).
* `TauCeti.AlgebraicGeometry.isPullback_yOneQuotientBaseChangeMap` and
  `TauCeti.AlgebraicGeometry.isPullback_yOneQuotientToJLine`: the formation of `Y_H` and of its
  `j`-map commutes with every base change.
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_one_structureMap_gammaZero`: every coarse
  moduli scheme of `[Γ₀(N)]` is a smooth relative curve, over a locally Noetherian base with regular
  local rings.
* `TauCeti.AlgebraicGeometry.isFinite_yOneQuotientToJLine`: the `j`-map of `Y_H` is finite,
  over every ring in which `N` is invertible.
* `TauCeti.AlgebraicGeometry.flat_yOneQuotientToJLine`: the `j`-map of `Y_H` is flat, over every
  ring in which `N` is invertible.
* `TauCeti.AlgebraicGeometry.isFinite_toJLine_gammaZero` and
  `TauCeti.AlgebraicGeometry.flat_toJLine_gammaZero`: the same for the `j`-map of `Y₀(N)`.
* `TauCeti.AlgebraicGeometry.isReduced_yOneQuotient`: `Y_H` is reduced if `B` is.
* `TauCeti.AlgebraicGeometry.isNormalScheme_yOneQuotient`: `Y_H` is normal if `B` is.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 7.4.2, 8.1.5, 8.2.2, and Notes Added in Proof,
  pp. 508–509.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Polynomial

universe u

namespace TauCeti.AlgebraicGeometry

open ModuliProblem CoarseModuliData

section Scheme

variable {B : Scheme.{u}} {N : ℕ} [NeZero N] (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
  (h4 : 4 ≤ N)

/-! ### The diamond operators on `Y₁(N)` -/

/-- The fine moduli scheme `Y₁(N)`, for `N ≥ 4` invertible on `B`, as a coarse moduli scheme of
`[Γ₁(N)]`. -/
noncomputable abbrev yOneCoarseModuliData : CoarseModuliData (gammaOne B N) :=
  .ofRepresentableBy (gammaOneRepresentableBy (hN := hN) h4)

/-- The fine moduli scheme `Y₁(N)` is affine over `B`. -/
instance isAffineHom_yOneCoarseModuliData_structureMap :
    IsAffineHom (yOneCoarseModuliData hN h4).structureMap := by
  rw [ofRepresentableBy_structureMap]
  exact EllObj.isAffineHom_yOne_structureMap B N

/-- The **diamond operators on `Y₁(N)`**: the action of `(ℤ/Nℤ)ˣ` on the scheme `Y₁(N)` under which
`a` sends the point classifying `(E, P)` to the point classifying `(E, aP)`
(`homEquiv_symm_base_comp_yOneDiamond`). -/
noncomputable def yOneDiamond : (ZMod N)ˣ →* Aut (EllObj.yOne B N).base :=
  (yOneCoarseModuliData hN h4).mapAut.comp (gammaOneDiamond B N)

/-- The diamond operator `⟨a⟩` on `Y₁(N)` is induced by the one on `[Γ₁(N)]`. -/
theorem yOneDiamond_asIso_hom (a : (ZMod N)ˣ) : (yOneDiamond hN h4 a).asIso.hom =
    (yOneCoarseModuliData hN h4).map (yOneCoarseModuliData hN h4) (gammaOneDiamondHom a) := by
  have h := congrArg Iso.hom
    ((yOneCoarseModuliData hN h4).mapAut_apply_asIso (gammaOneDiamond B N a))
  rwa [mapIso_hom, gammaOneDiamond_asIso_hom] at h

/-- The diamond operator `⟨a⟩` on `Y₁(N)` sends the point classifying `(E, P)` to the point
classifying `(E, aP)`. -/
@[reassoc (attr := simp)]
theorem homEquiv_symm_base_comp_yOneDiamond (a : (ZMod N)ˣ) (X : EllObj B)
    (α : (gammaOne B N).obj (op X)) :
    ((gammaOneRepresentableBy (hN := hN) h4).homEquiv.symm α).base ≫
        (yOneDiamond hN h4 a).asIso.hom =
      ((gammaOneRepresentableBy (hN := hN) h4).homEquiv.symm
        ((gammaOneDiamondHom a).app _ α)).base := by
  rw [yOneDiamond_asIso_hom, ← ofRepresentableBy_classify, ← ofRepresentableBy_classify]
  exact classify_map _ _ _ X α

-- not a `simp` lemma: `EllObj.yOne_structureMap` rewrites the structure morphism of `Y₁(N)`
/-- The diamond operators on `Y₁(N)` are automorphisms over `B`. -/
@[reassoc]
theorem yOneDiamond_asIso_hom_comp_structureMap (a : (ZMod N)ˣ) :
    (yOneDiamond hN h4 a).asIso.hom ≫ (EllObj.yOne B N).structureMap =
      (EllObj.yOne B N).structureMap := by
  rw [yOneDiamond_asIso_hom, ← ofRepresentableBy_structureMap (gammaOneRepresentableBy h4)]
  exact map_structureMap _ _ _

/-- **The diamond operator `⟨-1⟩` is trivial on `Y₁(N)`**: the negation of `E` is an isomorphism
from `(E, P)` to `(E, -P)`. -/
theorem yOneDiamond_neg_one : yOneDiamond hN h4 (-1) = 1 := by
  ext1
  ext1
  rw [yOneDiamond_asIso_hom, Aut.one_asIso, Iso.refl_hom]
  exact (map_eq_map_of_forall_exists _ _ fun X α ↦
    ⟨X.negIso.hom, X.negIso_hom_base, gammaOne_map_negIso_hom X α⟩).symm.trans (map_id _)

/-- The diamond operators `⟨a⟩` and `⟨-a⟩` agree on `Y₁(N)`. -/
@[simp]
theorem yOneDiamond_neg (a : (ZMod N)ˣ) : yOneDiamond hN h4 (-a) = yOneDiamond hN h4 a := by
  rw [← neg_one_mul, map_mul, yOneDiamond_neg_one, one_mul]

/-- The action of `(ℤ/Nℤ)ˣ/{±1}` on `Y₁(N)` by diamond operators. -/
noncomputable def yOneDiamondModNeg :
    (ZMod N)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod N)ˣ) →* Aut (EllObj.yOne B N).base :=
  QuotientGroup.lift _ (yOneDiamond hN h4) <| by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker, yOneDiamond_neg_one]

/-- The class of `a` in `(ℤ/Nℤ)ˣ/{±1}` acts on `Y₁(N)` by `⟨a⟩`. -/
@[simp]
theorem yOneDiamondModNeg_mk (a : (ZMod N)ˣ) :
    yOneDiamondModNeg hN h4 (QuotientGroup.mk a) = yOneDiamond hN h4 a :=
  QuotientGroup.lift_mk' _ _ a

/-! ### The quotients of `Y₁(N)` -/

private theorem hasInvariantAffineCover_yOneDiamond (H : Subgroup (ZMod N)ˣ) :
    InvariantQuotient.HasInvariantAffineCover ((yOneDiamond hN h4).comp H.subtype) :=
  have := EllObj.isAffineHom_yOne_structureMap B N
  InvariantQuotient.hasInvariantAffineCover_of_isAffineHom _ fun a ↦
    yOneDiamond_asIso_hom_comp_structureMap hN h4 a

variable (H : Subgroup (ZMod N)ˣ)

/-- The **modular curve `Y_H = Y₁(N)/H`** over `B`, for `N ≥ 4` invertible on `B` and a subgroup `H`
of `(ℤ/Nℤ)ˣ`: the quotient of the scheme `Y₁(N)` by the diamond operators in `H`. -/
noncomputable def yOneQuotient : Scheme.{u} :=
  InvariantQuotient.quotient ((yOneDiamond hN h4).comp H.subtype)

/-- The structure morphism `Y_H ⟶ B`. -/
noncomputable def yOneQuotientToBase : yOneQuotient hN h4 H ⟶ B :=
  InvariantQuotient.desc _ (EllObj.yOne B N).structureMap fun a ↦
    yOneDiamond_asIso_hom_comp_structureMap hN h4 a

/-- The projection `Y₁(N) ⟶ Y_H`. -/
noncomputable def yOneQuotientπ : (EllObj.yOne B N).base ⟶ yOneQuotient hN h4 H :=
  InvariantQuotient.projection _ (hasInvariantAffineCover_yOneDiamond hN h4 H)

/-- The projection `Y₁(N) ⟶ Y_H` is a morphism over `B`. -/
@[reassoc (attr := simp)]
theorem yOneQuotientπ_comp_yOneQuotientToBase :
    yOneQuotientπ hN h4 H ≫ yOneQuotientToBase hN h4 H = (EllObj.yOne B N).structureMap :=
  InvariantQuotient.projection_desc _ _ _

/-- **`Y_H` is the categorical quotient of `Y₁(N)` by `H`** in schemes. -/
theorem isCategoricalQuotient_yOneQuotientπ :
    CategoryTheory.IsCategoricalQuotient ((yOneDiamond hN h4).comp H.subtype)
      (yOneQuotientπ hN h4 H) :=
  InvariantQuotient.isCategoricalQuotient_projection _

/-- **Quotients by subgroups of `(ℤ/Nℤ)ˣ/{±1}`.** For a subgroup `H` of `(ℤ/Nℤ)ˣ/{±1}`, the
categorical quotient of `Y₁(N)` by `H` is `Y_{H'}`, where `H'` is the preimage of `H` in
`(ℤ/Nℤ)ˣ`. -/
theorem isCategoricalQuotient_yOneQuotientπ_comap
    (H : Subgroup ((ZMod N)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod N)ˣ))) :
    CategoryTheory.IsCategoricalQuotient ((yOneDiamondModNeg hN h4).comp H.subtype)
      (yOneQuotientπ hN h4 (H.comap (QuotientGroup.mk' _))) := by
  have e : ((yOneDiamondModNeg hN h4).comp H.subtype).comp ((QuotientGroup.mk' _).subgroupComap H) =
      (yOneDiamond hN h4).comp (H.comap (QuotientGroup.mk' _)).subtype :=
    MonoidHom.ext fun a ↦ yOneDiamondModNeg_mk hN h4 a
  rw [← CategoryTheory.IsCategoricalQuotient.comp_iff_of_surjective
    ((QuotientGroup.mk' _).subgroupComap_surjective H (QuotientGroup.mk'_surjective _)), e]
  exact isCategoricalQuotient_yOneQuotientπ hN h4 _

/-- The projection `Y₁(N) ⟶ Y_H` is invariant under the diamond operators in `H`. -/
@[reassoc (attr := simp)]
theorem yOneDiamond_asIso_hom_comp_yOneQuotientπ {a : (ZMod N)ˣ} (ha : a ∈ H) :
    (yOneDiamond hN h4 a).asIso.hom ≫ yOneQuotientπ hN h4 H = yOneQuotientπ hN h4 H :=
  (isCategoricalQuotient_yOneQuotientπ hN h4 H).asIso_hom_comp ⟨a, ha⟩

/-- Morphisms out of `Y_H` are determined by their composites with the projection from `Y₁(N)`. -/
instance epi_yOneQuotientπ : Epi (yOneQuotientπ hN h4 H) :=
  ⟨fun _ _ ↦ (isCategoricalQuotient_yOneQuotientπ hN h4 H).hom_ext⟩

/-- The projection `Y₁(N) ⟶ Y_H` is surjective. -/
instance surjective_yOneQuotientπ : Surjective (yOneQuotientπ hN h4 H) :=
  inferInstanceAs (Surjective (InvariantQuotient.projection _ _))

/-- The projection `Y₁(N) ⟶ Y_H` is finite. -/
instance isFinite_yOneQuotientπ : IsFinite (yOneQuotientπ hN h4 H) :=
  have := EllObj.smooth_yOne_structureMap B N hN h4
  InvariantQuotient.isFinite_projection_of_locallyOfFiniteType _ (EllObj.yOne B N).structureMap
    fun a ↦ yOneDiamond_asIso_hom_comp_structureMap hN h4 a

/-- The modular curve `Y_H` is affine over `B`. -/
instance isAffineHom_yOneQuotientToBase : IsAffineHom (yOneQuotientToBase hN h4 H) :=
  have := EllObj.isAffineHom_yOne_structureMap B N
  InvariantQuotient.isAffineHom_desc _ _

/-- The modular curve `Y_H` is locally of finite type over a locally Noetherian base. -/
instance locallyOfFiniteType_yOneQuotientToBase [IsLocallyNoetherian B] :
    LocallyOfFiniteType (yOneQuotientToBase hN h4 H) :=
  have := EllObj.smooth_yOne_structureMap B N hN h4
  InvariantQuotient.locallyOfFiniteType_desc _ _

/-- **The modular curve `Y_H` is a smooth relative curve** over a locally Noetherian scheme `B` with
regular local rings on which `N ≥ 4` is invertible. The order of `H` need not be invertible on
`B`. -/
instance smoothOfRelativeDimension_one_yOneQuotientToBase [IsLocallyNoetherian B]
    [∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)] :
    SmoothOfRelativeDimension 1 (yOneQuotientToBase hN h4 H) :=
  have := EllObj.smoothOfRelativeDimension_one_yOne_structureMap B N hN h4
  InvariantQuotient.smoothOfRelativeDimension_one_desc _ _

/-- The modular curve `Y_H` is reduced over a reduced scheme. -/
instance isReduced_yOneQuotient [IsReduced B] : IsReduced (yOneQuotient hN h4 H) :=
  have := EllObj.smooth_yOne_structureMap B N hN h4
  have : IsReduced (EllObj.yOne B N).base := (EllObj.yOne B N).structureMap.isReduced_of_smooth
  InvariantQuotient.isReduced_quotient _

/-- The modular curve `Y_H` is a normal scheme if `B` is. -/
instance isNormalScheme_yOneQuotient [IsNormalScheme B] : IsNormalScheme (yOneQuotient hN h4 H) :=
  have := EllObj.smooth_yOne_structureMap B N hN h4
  have : IsNormalScheme (EllObj.yOne B N).base := .of_smooth (EllObj.yOne B N).structureMap
  InvariantQuotient.isNormalScheme_quotient _

/-- For the trivial subgroup, the projection `Y₁(N) ⟶ Y_H` is an isomorphism. -/
instance isIso_yOneQuotientπ_bot : IsIso (yOneQuotientπ hN h4 ⊥) :=
  (isCategoricalQuotient_yOneQuotientπ hN h4 ⊥).isIso_of_forall_eq_one fun a ↦ by
    rw [Subsingleton.elim a 1, map_one]

/-! ### Change of the subgroup -/

section Map

variable {H} {K L : Subgroup (ZMod N)ˣ}

/-- For `H ≤ K`, the projection `Y_H ⟶ Y_K` of quotients of `Y₁(N)`. -/
noncomputable def yOneQuotientMap (h : H ≤ K) : yOneQuotient hN h4 H ⟶ yOneQuotient hN h4 K :=
  (isCategoricalQuotient_yOneQuotientπ hN h4 H).desc (yOneQuotientπ hN h4 K) fun a ↦
    yOneDiamond_asIso_hom_comp_yOneQuotientπ hN h4 K (h a.property)

/-- The projection `Y_H ⟶ Y_K` is compatible with the projections from `Y₁(N)`. -/
@[reassoc (attr := simp)]
theorem yOneQuotientπ_comp_yOneQuotientMap (h : H ≤ K) :
    yOneQuotientπ hN h4 H ≫ yOneQuotientMap hN h4 h = yOneQuotientπ hN h4 K :=
  (isCategoricalQuotient_yOneQuotientπ hN h4 H).comp_desc _ _

/-- The projection `Y_H ⟶ Y_K` is a morphism over `B`. -/
@[reassoc (attr := simp)]
theorem yOneQuotientMap_comp_yOneQuotientToBase (h : H ≤ K) :
    yOneQuotientMap hN h4 h ≫ yOneQuotientToBase hN h4 K = yOneQuotientToBase hN h4 H := by
  simp [← cancel_epi (yOneQuotientπ hN h4 H)]

@[simp]
theorem yOneQuotientMap_refl : yOneQuotientMap hN h4 (le_refl H) = 𝟙 _ := by
  simp [← cancel_epi (yOneQuotientπ hN h4 H)]

@[reassoc (attr := simp)]
theorem yOneQuotientMap_comp_yOneQuotientMap (h : H ≤ K) (h' : K ≤ L) :
    yOneQuotientMap hN h4 h ≫ yOneQuotientMap hN h4 h' = yOneQuotientMap hN h4 (h.trans h') := by
  simp [← cancel_epi (yOneQuotientπ hN h4 H)]

/-- The projection `Y_H ⟶ Y_K` is surjective. -/
instance surjective_yOneQuotientMap (h : H ≤ K) : Surjective (yOneQuotientMap hN h4 h) :=
  have : Surjective (yOneQuotientπ hN h4 H ≫ yOneQuotientMap hN h4 h) := by
    rw [yOneQuotientπ_comp_yOneQuotientMap]
    infer_instance
  .of_comp (yOneQuotientπ hN h4 H) _

/-- The projection `Y_H ⟶ Y_K` is finite over a locally Noetherian base. -/
instance isFinite_yOneQuotientMap [IsLocallyNoetherian B] (h : H ≤ K) :
    IsFinite (yOneQuotientMap hN h4 h) := by
  have : IsFinite (yOneQuotientπ hN h4 H ≫ yOneQuotientMap hN h4 h) := by
    rw [yOneQuotientπ_comp_yOneQuotientMap]
    infer_instance
  have : LocallyOfFiniteType (yOneQuotientMap hN h4 h ≫ yOneQuotientToBase hN h4 K) := by
    rw [yOneQuotientMap_comp_yOneQuotientToBase]
    infer_instance
  have : IsSeparated (yOneQuotientMap hN h4 h ≫ yOneQuotientToBase hN h4 K) := by
    rw [yOneQuotientMap_comp_yOneQuotientToBase]
    infer_instance
  have := locallyOfFiniteType_of_comp (yOneQuotientMap hN h4 h) (yOneQuotientToBase hN h4 K)
  have := IsSeparated.of_comp (yOneQuotientMap hN h4 h) (yOneQuotientToBase hN h4 K)
  exact .of_surjective_of_isIntegralHom_comp (yOneQuotientπ hN h4 H) _

end Map

/-! ### `Y_H` as a coarse moduli scheme -/

private theorem isCategoricalQuotient_mapAut_comp_act :
    CategoryTheory.IsCategoricalQuotient
      ((yOneCoarseModuliData hN h4).mapAut.comp (gammaOneKatzMazurQuotientData hN H).act)
      (yOneQuotientπ hN h4 H) := by
  rw [katzMazurQuotientDataOfFree_act]
  -- both actions send `a ∈ H` to the automorphism of `Y₁(N)` induced by `⟨a⟩`, by definition
  exact isCategoricalQuotient_yOneQuotientπ hN h4 H

private theorem isCategoricalQuotient_mapAut_comp_gammaZero :
    CategoryTheory.IsCategoricalQuotient
      ((yOneCoarseModuliData hN h4).mapAut.comp (gammaZeroKatzMazurQuotientData B N hN).act)
      (yOneQuotientπ hN h4 ⊤) := by
  rw [gammaZeroKatzMazurQuotientData_act]
  -- the action on the left is `yOneDiamond`, by definition
  exact (CategoryTheory.IsCategoricalQuotient.comp_iff_of_surjective
    (f := (⊤ : Subgroup (ZMod N)ˣ).subtype) fun a ↦ ⟨⟨a, Subgroup.mem_top a⟩, rfl⟩).mp
    (isCategoricalQuotient_yOneQuotientπ hN h4 ⊤)

/-- **`Y_H` is the coarse moduli scheme of `[Γ₁(N)]/H`** (Katz–Mazur 8.1.5). A pair `(E, P)` over a
`B`-scheme `S` defines an `[Γ₁(N)]/H`-structure on `E`, whose classifying morphism `S ⟶ Y_H` is that
of `(E, P)` followed by the projection `Y₁(N) ⟶ Y_H`
(`yOneQuotientCoarseModuliData_classify_gammaOneQuotientπ`). -/
@[expose]
noncomputable def yOneQuotientCoarseModuliData : CoarseModuliData (gammaOneQuotient hN H) :=
  (gammaOneKatzMazurQuotientData hN H).coarseModuliDataOfIsCategoricalQuotient
    (yOneCoarseModuliData hN h4)
    (exists_coarseModuliData (gammaOneQuotientRelRepData hN H)
      (hasProperty_isAffineHom_freeQuotientRelRepData _ _)).choose
    (q := yOneQuotientπ hN h4 H) (by exact isCategoricalQuotient_mapAut_comp_act hN h4 H)

/-- The scheme underlying the coarse moduli data `yOneQuotientCoarseModuliData` is `Y_H`. -/
theorem yOneQuotientCoarseModuliData_M :
    (yOneQuotientCoarseModuliData hN h4 H).M = yOneQuotient hN h4 H :=
  rfl

/-- The morphism of coarse moduli schemes induced by `[Γ₁(N)] ⟶ [Γ₁(N)]/H` is the projection
`Y₁(N) ⟶ Y_H`. -/
@[simp]
theorem map_yOneQuotientCoarseModuliData :
    (yOneCoarseModuliData hN h4).map (yOneQuotientCoarseModuliData hN h4 H)
      (gammaOneQuotientπ hN H) = yOneQuotientπ hN h4 H := by
  have h := (gammaOneKatzMazurQuotientData hN H).map_coarseModuliDataOfIsCategoricalQuotient
    (yOneCoarseModuliData hN h4)
    (exists_coarseModuliData (gammaOneQuotientRelRepData hN H)
      (hasProperty_isAffineHom_freeQuotientRelRepData _ _)).choose
    (isCategoricalQuotient_mapAut_comp_act hN h4 H)
  rwa [katzMazurQuotientDataOfFree_q] at h

/-- The structure morphism of the coarse moduli scheme `Y_H` is `yOneQuotientToBase`. -/
@[simp]
theorem yOneQuotientCoarseModuliData_structureMap :
    (yOneQuotientCoarseModuliData hN h4 H).structureMap = yOneQuotientToBase hN h4 H :=
  (cancel_epi (yOneQuotientπ hN h4 H)).mp <|
    (KatzMazurQuotientData.comp_coarseModuliDataOfIsCategoricalQuotient_structureMap _ _ _ _).trans
      (yOneQuotientπ_comp_yOneQuotientToBase hN h4 H).symm

/-- The coarse moduli scheme `Y_H` of `[Γ₁(N)]/H` is affine over `B`. -/
instance isAffineHom_yOneQuotientCoarseModuliData_structureMap :
    IsAffineHom (yOneQuotientCoarseModuliData hN h4 H).structureMap := by
  rw [yOneQuotientCoarseModuliData_structureMap]
  exact isAffineHom_yOneQuotientToBase hN h4 H

/-- The point of `Y_H` classifying the `[Γ₁(N)]/H`-structure of `(E, P)` is the image of the point
of `Y₁(N)` classifying `(E, P)`. -/
@[simp]
theorem yOneQuotientCoarseModuliData_classify_gammaOneQuotientπ (X : EllObj B)
    (α : (gammaOne B N).obj (op X)) :
    (yOneQuotientCoarseModuliData hN h4 H).classify X ((gammaOneQuotientπ hN H).app _ α) =
      ((gammaOneRepresentableBy (hN := hN) h4).homEquiv.symm α).base ≫ yOneQuotientπ hN h4 H := by
  rw [← ofRepresentableBy_classify, ← map_yOneQuotientCoarseModuliData]
  exact (classify_map _ _ _ X α).symm

/-- **Points of `Y_H` over a field.** Let `k` be a field over `B`. Two points `P` and `P'` of exact
order `N` on elliptic curves `E` and `E'` over `k` have the same image in `Y_H(k)` if and only if
there are `a ∈ H` and an isomorphism `E ≅ E'` which takes `P` to `aP'`. -/
theorem homEquiv_symm_base_comp_yOneQuotientπ_eq_iff {k : Type u} [Field k]
    (s : Spec (.of k) ⟶ B) (E E' : EllipticCurveGeom (Spec (.of k)))
    (α : (gammaOne B N).obj (op ⟨_, s, E⟩)) (α' : (gammaOne B N).obj (op ⟨_, s, E'⟩)) :
    ((gammaOneRepresentableBy (hN := hN) h4).homEquiv.symm α).base ≫ yOneQuotientπ hN h4 H =
        ((gammaOneRepresentableBy (hN := hN) h4).homEquiv.symm α').base ≫ yOneQuotientπ hN h4 H ↔
      ∃ a ∈ H, ∃ σ : (⟨_, s, E⟩ : EllObj B) ≅ ⟨_, s, E'⟩, σ.hom.base = 𝟙 _ ∧
        (gammaOne B N).map σ.hom.op ((gammaOneDiamondHom a).app _ α') = α := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := InvariantQuotient.exists_comp_eq_of_comp_projection_eq _ h.symm
    refine ⟨a, a.property,
      (homEquiv_symm_base_eq_iff (gammaOneRepresentableBy (hN := hN) h4) s E E' α _).mp ?_⟩
    exact ha.symm.trans (homEquiv_symm_base_comp_yOneDiamond hN h4 a _ α')
  · rintro ⟨a, ha, h⟩
    rw [(homEquiv_symm_base_eq_iff _ s E E' α _).mpr h, ← homEquiv_symm_base_comp_yOneDiamond,
      Category.assoc, yOneDiamond_asIso_hom_comp_yOneQuotientπ hN h4 H ha]

/-- **Points of `Y_H` over a field, away from `j = 0` and `j = 1728`.** If `E` is an elliptic curve
with `j ≠ 0, 1728` over a field, then two points `P` and `P'` of exact order `N` on `E` have the
same image in `Y_H` if and only if `P = aP'` for some `a` in the subgroup generated by `H` and
`-1`. -/
theorem homEquiv_symm_base_comp_yOneQuotientπ_eq_iff_of_j_ne {k : Type u} [Field k]
    (s : Spec (.of k) ⟶ B) {E : EllipticCurveGeom (Spec (.of k))} (h0 : E.j ≠ 0) (h1 : E.j ≠ 1728)
    (α α' : (gammaOne B N).obj (op ⟨_, s, E⟩)) :
    ((gammaOneRepresentableBy (hN := hN) h4).homEquiv.symm α).base ≫ yOneQuotientπ hN h4 H =
        ((gammaOneRepresentableBy (hN := hN) h4).homEquiv.symm α').base ≫ yOneQuotientπ hN h4 H ↔
      ∃ a ∈ H ⊔ Subgroup.zpowers (-1), (gammaOneDiamondHom a).app _ α' = α := by
  refine (homEquiv_symm_base_comp_yOneQuotientπ_eq_iff hN h4 H s E E α α').trans ⟨?_, ?_⟩
  · rintro ⟨a, ha, σ, hσ, h⟩
    obtain hσ | hσ := EllObj.hom_eq_id_or_eq_negIso_hom h0 h1 σ.hom hσ
    · exact ⟨a, Subgroup.mem_sup_left ha, by rwa [hσ, op_id, Functor.map_id_apply] at h⟩
    · refine ⟨a * -1, Subgroup.mul_mem_sup ha (Subgroup.mem_zpowers _), ?_⟩
      rwa [hσ, gammaOne_map_negIso_hom, gammaOneDiamondHom_app_gammaOneDiamondHom_app_apply,
        mul_comm] at h
  · rintro ⟨_, hg, h⟩
    obtain ⟨a, ha, z, hz, rfl⟩ := Subgroup.mem_sup.mp hg
    obtain rfl | rfl := Subgroup.mem_zpowers_neg_one_iff.mp hz
    · exact ⟨a, ha, Iso.refl _, rfl, by
        rwa [Iso.refl_hom, op_id, Functor.map_id_apply, ← mul_one a]⟩
    · refine ⟨a, ha, EllObj.negIso _, EllObj.negIso_hom_base _, ?_⟩
      rwa [gammaOne_map_negIso_hom, gammaOneDiamondHom_app_gammaOneDiamondHom_app_apply, mul_comm]

/-! ### Base change -/

section BaseChange

variable {B' : Scheme.{u}} (hN' : ∀ b : B', (N : B'.residueField b) ≠ 0) (p : B' ⟶ B)

/-- The morphism from `Y_H` over `B'` to `Y_H` over `B` above `p : B' ⟶ B`. It sends the point
classifying `(E, P)` over a `B'`-scheme `S` to the point classifying `(E, P)` over `S`, as a
`B`-scheme through `p`. -/
noncomputable def yOneQuotientBaseChangeMap : yOneQuotient hN' h4 H ⟶ yOneQuotient hN h4 H :=
  (yOneQuotientCoarseModuliData hN' h4 H).baseChangeMap (yOneQuotientCoarseModuliData hN h4 H)
    (gammaOneQuotientRestrictIso hN H hN' p).inv

/-- The base change map of `Y_H` is that of the coarse moduli schemes of `[Γ₁(N)]/H`. -/
@[simp]
theorem baseChangeMap_gammaOneQuotientRestrictIso_inv :
    (yOneQuotientCoarseModuliData hN' h4 H).baseChangeMap (yOneQuotientCoarseModuliData hN h4 H)
      (gammaOneQuotientRestrictIso hN H hN' p).inv = yOneQuotientBaseChangeMap hN h4 H hN' p :=
  (rfl)

/-- The defining property of `yOneQuotientBaseChangeMap`: it sends the point classifying an
`[Γ₁(N)]/H`-structure over a `B'`-scheme to the point classifying the same structure over a
`B`-scheme. -/
@[simp]
theorem classify_comp_yOneQuotientBaseChangeMap (X : EllObj B')
    (α : (gammaOneQuotient hN' H).obj (op X)) :
    (yOneQuotientCoarseModuliData hN' h4 H).classify X α ≫ yOneQuotientBaseChangeMap hN h4 H hN' p =
      (yOneQuotientCoarseModuliData hN h4 H).classify ((EllObj.map p).obj X)
        ((gammaOneQuotientRestrictIso hN H hN' p).inv.app (op X) α) := by
  rw [← baseChangeMap_gammaOneQuotientRestrictIso_inv]
  exact classify_baseChangeMap _ _ _ X α

/-- The reassociated form of `classify_comp_yOneQuotientBaseChangeMap`. It is stated by hand, since
`reassoc` does not move the parentheses: the coarse moduli schemes are `Y_H` only by
`yOneQuotientCoarseModuliData_M`. -/
@[simp]
theorem classify_comp_yOneQuotientBaseChangeMap_assoc (X : EllObj B')
    (α : (gammaOneQuotient hN' H).obj (op X)) {Z : Scheme.{u}} (f : yOneQuotient hN h4 H ⟶ Z) :
    (yOneQuotientCoarseModuliData hN' h4 H).classify X α ≫
        yOneQuotientBaseChangeMap hN h4 H hN' p ≫ f =
      (yOneQuotientCoarseModuliData hN h4 H).classify ((EllObj.map p).obj X)
        ((gammaOneQuotientRestrictIso hN H hN' p).inv.app (op X) α) ≫ f :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ f) (classify_comp_yOneQuotientBaseChangeMap hN h4 H hN' p X α))

/-- The projections `Y₁(N) ⟶ Y_H` over `B'` and over `B` are compatible with the base change
maps. -/
@[reassoc (attr := simp)]
theorem yOneQuotientπ_comp_yOneQuotientBaseChangeMap :
    yOneQuotientπ hN' h4 H ≫ yOneQuotientBaseChangeMap hN h4 H hN' p =
      (yOneCoarseModuliData hN' h4).baseChangeMap (yOneCoarseModuliData hN h4)
        (gammaOneRestrictIso p).inv ≫ yOneQuotientπ hN h4 H := by
  have h : (yOneCoarseModuliData hN' h4).map (yOneQuotientCoarseModuliData hN' h4 H)
        (gammaOneQuotientπ hN' H) ≫ (yOneQuotientCoarseModuliData hN' h4 H).baseChangeMap
          (yOneQuotientCoarseModuliData hN h4 H) (gammaOneQuotientRestrictIso hN H hN' p).inv =
      (yOneCoarseModuliData hN' h4).baseChangeMap (yOneCoarseModuliData hN h4)
        (gammaOneRestrictIso p).inv ≫ (yOneCoarseModuliData hN h4).map
          (yOneQuotientCoarseModuliData hN h4 H) (gammaOneQuotientπ hN H) := by
    rw [map_comp_baseChangeMap, baseChangeMap_comp_map,
      gammaOneQuotientπ_comp_gammaOneQuotientRestrictIso_inv]
  rw [map_yOneQuotientCoarseModuliData, map_yOneQuotientCoarseModuliData,
    baseChangeMap_gammaOneQuotientRestrictIso_inv] at h
  -- the coarse moduli schemes are the base of `EllObj.yOne` and `Y_H`, by `ofRepresentableBy_M` and
  -- `yOneQuotientCoarseModuliData_M`
  exact h

/-- The base change maps of the curves `Y_H` are natural in `H`: for `H ≤ K` they are compatible with
the projections `Y_H ⟶ Y_K` over `B'` and over `B`. -/
@[reassoc (attr := simp)]
theorem yOneQuotientMap_comp_yOneQuotientBaseChangeMap {H K : Subgroup (ZMod N)ˣ} (h : H ≤ K) :
    yOneQuotientMap hN' h4 h ≫ yOneQuotientBaseChangeMap hN h4 K hN' p =
      yOneQuotientBaseChangeMap hN h4 H hN' p ≫ yOneQuotientMap hN h4 h := by
  rw [← cancel_epi (yOneQuotientπ hN' h4 H), yOneQuotientπ_comp_yOneQuotientMap_assoc,
    yOneQuotientπ_comp_yOneQuotientBaseChangeMap,
    yOneQuotientπ_comp_yOneQuotientBaseChangeMap_assoc]
  -- the coarse moduli scheme of `[Γ₁(N)]` is the base of `EllObj.yOne`, by `ofRepresentableBy_M`
  exact ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (yOneQuotientπ_comp_yOneQuotientMap hN h4 h))).symm

/-- **The formation of `Y_H` commutes with every base change** `p : B' ⟶ B`, also when the order of
`H` is not invertible. -/
theorem isPullback_yOneQuotientBaseChangeMap :
    IsPullback (yOneQuotientBaseChangeMap hN h4 H hN' p) (yOneQuotientToBase hN' h4 H)
      (yOneQuotientToBase hN h4 H) p := by
  have h := isPullback_baseChangeMap_of_isFppfQuotient
    (isFppfQuotient_comp_gammaOneQuotientπ hN H) hN (by omega)
    (yOneQuotientCoarseModuliData hN' h4 H) (yOneQuotientCoarseModuliData hN h4 H)
    (gammaOneQuotientRestrictIso hN H hN' p).symm
  rw [yOneQuotientCoarseModuliData_structureMap, yOneQuotientCoarseModuliData_structureMap] at h
  -- the coarse moduli schemes are `Y_H`, by `yOneQuotientCoarseModuliData_M`
  exact h

/-- The base change map of `Y_H` lies over `p`. -/
@[reassoc (attr := simp)]
theorem yOneQuotientBaseChangeMap_comp_yOneQuotientToBase :
    yOneQuotientBaseChangeMap hN h4 H hN' p ≫ yOneQuotientToBase hN h4 H =
      yOneQuotientToBase hN' h4 H ≫ p :=
  (isPullback_yOneQuotientBaseChangeMap hN h4 H hN' p).w

end BaseChange

/-! ### The quotient by all diamond operators -/

/-- **`Y₁(N)/(ℤ/Nℤ)ˣ` is the coarse moduli scheme of `[Γ₀(N)]`**: the quotient of `Y₁(N)` by all
diamond operators, with the classifying morphisms for `[Γ₀(N)]`-structures. -/
@[expose]
noncomputable def yOneQuotientTopCoarseModuliData : CoarseModuliData (gammaZero B N) :=
  (gammaZeroKatzMazurQuotientData B N hN).coarseModuliDataOfIsCategoricalQuotient
    (yOneCoarseModuliData hN h4)
    (exists_coarseModuliData (gammaZeroRelRepData B N hN)
      (hasProperty_isAffineHom_gammaZeroRelRepData B N hN)).choose
    (q := yOneQuotientπ hN h4 ⊤) (by exact isCategoricalQuotient_mapAut_comp_gammaZero hN h4)

/-- The scheme underlying the coarse moduli data `yOneQuotientTopCoarseModuliData` is
`Y₁(N)/(ℤ/Nℤ)ˣ`. -/
theorem yOneQuotientTopCoarseModuliData_M :
    (yOneQuotientTopCoarseModuliData hN h4).M = yOneQuotient hN h4 ⊤ :=
  rfl

/-- The morphism of coarse moduli schemes induced by `[Γ₁(N)] ⟶ [Γ₀(N)]`, `(E, P) ↦ (E, ⟨P⟩)`, is
the projection from `Y₁(N)` to its quotient by all diamond operators. -/
@[simp]
theorem map_yOneQuotientTopCoarseModuliData :
    (yOneCoarseModuliData hN h4).map (yOneQuotientTopCoarseModuliData hN h4)
      (gammaOneToGammaZero B N) = yOneQuotientπ hN h4 ⊤ := by
  rw [← gammaZeroKatzMazurQuotientData_q hN]
  exact (gammaZeroKatzMazurQuotientData B N hN).map_coarseModuliDataOfIsCategoricalQuotient
    (yOneCoarseModuliData hN h4) _ (isCategoricalQuotient_mapAut_comp_gammaZero hN h4)

/-- The structure morphism of the coarse moduli scheme `Y₁(N)/(ℤ/Nℤ)ˣ` of `[Γ₀(N)]` is
`yOneQuotientToBase`. -/
@[simp]
theorem yOneQuotientTopCoarseModuliData_structureMap :
    (yOneQuotientTopCoarseModuliData hN h4).structureMap = yOneQuotientToBase hN h4 ⊤ :=
  (cancel_epi (yOneQuotientπ hN h4 ⊤)).mp <|
    (KatzMazurQuotientData.comp_coarseModuliDataOfIsCategoricalQuotient_structureMap _ _ _ _).trans
      (yOneQuotientπ_comp_yOneQuotientToBase hN h4 ⊤).symm

/-- The point of `Y₁(N)/(ℤ/Nℤ)ˣ` classifying the `[Γ₀(N)]`-structure `(E, ⟨P⟩)` is the image of the
point of `Y₁(N)` classifying `(E, P)`. -/
@[simp]
theorem yOneQuotientTopCoarseModuliData_classify_gammaOneToGammaZero (X : EllObj B)
    (α : (gammaOne B N).obj (op X)) :
    (yOneQuotientTopCoarseModuliData hN h4).classify X ((gammaOneToGammaZero B N).app _ α) =
      ((gammaOneRepresentableBy (hN := hN) h4).homEquiv.symm α).base ≫ yOneQuotientπ hN h4 ⊤ := by
  rw [← ofRepresentableBy_classify, ← map_yOneQuotientTopCoarseModuliData]
  exact (classify_map _ _ _ X α).symm

/-- The isomorphism from the quotient of `Y₁(N)` by all diamond operators to a coarse moduli scheme
of `[Γ₀(N)]`. -/
noncomputable def yOneQuotientTopIso (C : CoarseModuliData (gammaZero B N)) :
    yOneQuotient hN h4 ⊤ ≅ C.M :=
  -- the source is `Y₁(N)/(ℤ/Nℤ)ˣ` by `yOneQuotientTopCoarseModuliData_M`, which holds by definition
  (yOneQuotientTopCoarseModuliData hN h4).mapIso C (Iso.refl _)

/-- The identification of `Y₁(N)/(ℤ/Nℤ)ˣ` with `Y₀(N)` sends the class of the point classifying
`(E, P)` to the point classifying `E` with the cyclic subgroup generated by `P`. -/
@[reassoc (attr := simp)]
theorem yOneQuotientπ_comp_yOneQuotientTopIso_hom (C : CoarseModuliData (gammaZero B N)) :
    yOneQuotientπ hN h4 ⊤ ≫ (yOneQuotientTopIso hN h4 C).hom =
      (yOneCoarseModuliData hN h4).map C (gammaOneToGammaZero B N) := by
  rw [← map_yOneQuotientTopCoarseModuliData, yOneQuotientTopIso, mapIso_hom, Iso.refl_hom]
  exact (map_comp_map _ _ _ _ _).trans (by rw [Category.comp_id])

omit [NeZero N] in
include hN h4 in
/-- **The coarse moduli scheme `Y₀(N)` of `[Γ₀(N)]` is a smooth relative curve** over a locally
Noetherian scheme `B` with regular local rings on which `N ≥ 4` is invertible. The bound on `N` is
used to write it as a quotient of the fine moduli scheme `Y₁(N)`. -/
theorem smoothOfRelativeDimension_one_structureMap_gammaZero [IsLocallyNoetherian B]
    [∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)] (C : CoarseModuliData (gammaZero B N)) :
    SmoothOfRelativeDimension 1 C.structureMap := by
  have : NeZero N := ⟨by lia⟩
  have : SmoothOfRelativeDimension 1 (yOneCoarseModuliData hN h4).structureMap := by
    rw [ofRepresentableBy_structureMap]
    exact EllObj.smoothOfRelativeDimension_one_yOne_structureMap B N hN h4
  exact (gammaZeroKatzMazurQuotientData B N hN).smoothOfRelativeDimension_one_structureMap
    (yOneCoarseModuliData hN h4) C
    (hasInvariantAffineCover _ _ _ (hasProperty_isAffineHom_gammaOneRelRepData B N))

end Scheme

/-! ### The `j`-map -/

section JLine

variable {R : Type u} [CommRing R] {N : ℕ} [NeZero N]
  (hN : ∀ b : Spec (.of R), (N : (Spec (.of R)).residueField b) ≠ 0) (h4 : 4 ≤ N)
  (H : Subgroup (ZMod N)ˣ)

/-- The **`j`-map of `Y_H`** over a ring `R` in which `N` is invertible: the morphism `Y_H ⟶ 𝔸¹_R`
through which the `j`-invariant of the universal elliptic curve over `Y₁(N)` factors. -/
noncomputable def yOneQuotientToJLine : yOneQuotient hN h4 H ⟶ Spec (.of R[X]) :=
  (yOneQuotientCoarseModuliData hN h4 H).toJLine

/-- The `j`-map of `Y_H` is that of the coarse moduli scheme of `[Γ₁(N)]/H`. -/
@[simp]
theorem yOneQuotientCoarseModuliData_toJLine :
    (yOneQuotientCoarseModuliData hN h4 H).toJLine = yOneQuotientToJLine hN h4 H :=
  (rfl)

/-- The composite `Y₁(N) ⟶ Y_H ⟶ 𝔸¹_R` is the `j`-invariant of the universal elliptic curve. -/
@[reassoc (attr := simp)]
theorem yOneQuotientπ_comp_yOneQuotientToJLine :
    yOneQuotientπ hN h4 H ≫ yOneQuotientToJLine hN h4 H =
      (EllObj.yOne (Spec (.of R)) N).curve.toJLine (EllObj.yOne (Spec (.of R)) N).structureMap := by
  rw [← ofRepresentableBy_toJLine (gammaOneRepresentableBy (hN := hN) h4),
    ← map_yOneQuotientCoarseModuliData]
  exact map_toJLine _ _ _

/-- The `j`-map of `Y₁(N)/(ℤ/Nℤ)ˣ` is that of the coarse moduli scheme of `[Γ₀(N)]`. -/
@[simp]
theorem yOneQuotientTopCoarseModuliData_toJLine :
    (yOneQuotientTopCoarseModuliData hN h4).toJLine = yOneQuotientToJLine hN h4 ⊤ := by
  refine (cancel_epi (yOneQuotientπ hN h4 ⊤)).mp ?_
  rw [yOneQuotientπ_comp_yOneQuotientToJLine, ← map_yOneQuotientTopCoarseModuliData,
    ← ofRepresentableBy_toJLine (gammaOneRepresentableBy (hN := hN) h4)]
  exact map_toJLine _ _ _

/-- The identification of `Y₁(N)/(ℤ/Nℤ)ˣ` with `Y₀(N)` is compatible with the `j`-maps. -/
@[reassoc (attr := simp)]
theorem yOneQuotientTopIso_hom_comp_toJLine
    (C : CoarseModuliData (gammaZero (Spec (.of R)) N)) :
    (yOneQuotientTopIso hN h4 C).hom ≫ C.toJLine = yOneQuotientToJLine hN h4 ⊤ := by
  rw [← yOneQuotientTopCoarseModuliData_toJLine, yOneQuotientTopIso, mapIso_hom]
  exact map_toJLine _ _ _

/-- The `j`-map of `Y_H` is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem yOneQuotientToJLine_comp_SpecMap_C :
    yOneQuotientToJLine hN h4 H ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])) =
      yOneQuotientToBase hN h4 H :=
  (toJLine_comp_SpecMap_C _).trans (yOneQuotientCoarseModuliData_structureMap hN h4 H)

/-- The projections `Y_H ⟶ Y_K` are compatible with the `j`-maps. -/
@[reassoc (attr := simp)]
theorem yOneQuotientMap_comp_yOneQuotientToJLine {H K : Subgroup (ZMod N)ˣ} (h : H ≤ K) :
    yOneQuotientMap hN h4 h ≫ yOneQuotientToJLine hN h4 K = yOneQuotientToJLine hN h4 H := by
  simp [← cancel_epi (yOneQuotientπ hN h4 H)]

/-- **The formation of the `j`-map of `Y_H` commutes with every change of the base ring**
`φ : R →+* R'`. -/
theorem isPullback_yOneQuotientToJLine {R' : Type u} [CommRing R']
    (hN' : ∀ b : Spec (.of R'), (N : (Spec (.of R')).residueField b) ≠ 0) (φ : R →+* R') :
    IsPullback (yOneQuotientBaseChangeMap hN h4 H hN' (Spec.map (CommRingCat.ofHom φ)))
      (yOneQuotientToJLine hN' h4 H) (yOneQuotientToJLine hN h4 H)
      (Spec.map (CommRingCat.ofHom (mapRingHom φ))) := by
  let C := yOneQuotientCoarseModuliData hN h4 H
  let C' := yOneQuotientCoarseModuliData hN' h4 H
  let e := (gammaOneQuotientRestrictIso hN H hN' (Spec.map (CommRingCat.ofHom φ))).symm
  have h := C.isPullback_toJLine φ C' e.hom
    (isPullback_baseChangeMap_of_isFppfQuotient (isFppfQuotient_comp_gammaOneQuotientπ hN H) hN
      (by omega) C' C e)
    (C'.classify_baseChangeMap C e.hom)
  rw [yOneQuotientCoarseModuliData_toJLine, yOneQuotientCoarseModuliData_toJLine, Iso.symm_hom,
    baseChangeMap_gammaOneQuotientRestrictIso_inv] at h
  -- the coarse moduli schemes are `Y_H`, by `yOneQuotientCoarseModuliData_M`
  exact h

/-- The base change maps of `Y_H` are compatible with the `j`-maps. -/
@[reassoc (attr := simp)]
theorem yOneQuotientBaseChangeMap_comp_yOneQuotientToJLine {R' : Type u} [CommRing R']
    (hN' : ∀ b : Spec (.of R'), (N : (Spec (.of R')).residueField b) ≠ 0) (φ : R →+* R') :
    yOneQuotientBaseChangeMap hN h4 H hN' (Spec.map (CommRingCat.ofHom φ)) ≫
        yOneQuotientToJLine hN h4 H =
      yOneQuotientToJLine hN' h4 H ≫ Spec.map (CommRingCat.ofHom (mapRingHom φ)) :=
  (isPullback_yOneQuotientToJLine hN h4 H hN' φ).w

/-- The `j`-map of the coarse moduli scheme `Y_H` is finite, over every ring in which `N` is
invertible: the problem `[Γ₁(N)]/H` is a quotient of `[Γ(N)]`
(`ModuliProblem.isFppfQuotient_comp_gammaOneQuotientπ`). -/
instance isFinite_toJLine_yOneQuotientCoarseModuliData :
    IsFinite (yOneQuotientCoarseModuliData hN h4 H).toJLine :=
  (isFinite_and_flat_toJLine_of_isFppfQuotient (isFppfQuotient_comp_gammaOneQuotientπ hN H) hN
    (by omega) _).1

/-- **The `j`-map of `Y_H` is finite**, over every ring in which `N` is invertible. -/
instance isFinite_yOneQuotientToJLine : IsFinite (yOneQuotientToJLine hN h4 H) := by
  rw [← yOneQuotientCoarseModuliData_toJLine]
  exact isFinite_toJLine_yOneQuotientCoarseModuliData hN h4 H

/-- **The `j`-map of the coarse moduli scheme `Y_H` is flat**, over every ring in which `N` is
invertible: the problem `[Γ₁(N)]/H` is a quotient of `[Γ(N)]`
(`ModuliProblem.isFppfQuotient_comp_gammaOneQuotientπ`). -/
instance flat_toJLine_yOneQuotientCoarseModuliData :
    Flat (yOneQuotientCoarseModuliData hN h4 H).toJLine :=
  (isFinite_and_flat_toJLine_of_isFppfQuotient (isFppfQuotient_comp_gammaOneQuotientπ hN H) hN
    (by omega) _).2

/-- **The `j`-map of `Y_H` is flat**, over every ring in which `N` is invertible. -/
instance flat_yOneQuotientToJLine : Flat (yOneQuotientToJLine hN h4 H) := by
  rw [← yOneQuotientCoarseModuliData_toJLine]
  exact flat_toJLine_yOneQuotientCoarseModuliData hN h4 H

omit [NeZero N] in
include hN in
/-- **The `j`-map of `Y₀(N)`**, the coarse moduli scheme of `[Γ₀(N)]`, **is finite**, over every
ring in which `N ≥ 3` is invertible. -/
theorem isFinite_toJLine_gammaZero (h3 : 3 ≤ N)
    (C : CoarseModuliData (gammaZero (Spec (.of R)) N)) : IsFinite C.toJLine :=
  have : NeZero N := ⟨by lia⟩
  (isFinite_and_flat_toJLine_of_isFppfQuotient (isFppfQuotient_comp_gammaOneToGammaZero hN) hN
    h3 C).1

omit [NeZero N] in
include hN in
/-- **The `j`-map of `Y₀(N)`**, the coarse moduli scheme of `[Γ₀(N)]`, **is flat**, over every ring
in which `N ≥ 3` is invertible. -/
theorem flat_toJLine_gammaZero (h3 : 3 ≤ N)
    (C : CoarseModuliData (gammaZero (Spec (.of R)) N)) : Flat C.toJLine :=
  have : NeZero N := ⟨by lia⟩
  (isFinite_and_flat_toJLine_of_isFppfQuotient (isFppfQuotient_comp_gammaOneToGammaZero hN) hN
    h3 C).2

end JLine

/-! ### The curves `Y_H` over `ℤ[1/N]` -/

/-- **The modular curve `Y_H` over `ℤ[1/N]` is a smooth relative curve**, for every `N ≥ 4` and
every subgroup `H` of `(ℤ/Nℤ)ˣ`. It is also affine over `ℤ[1/N]`, by
`isAffineHom_yOneQuotientToBase`. -/
theorem smoothOfRelativeDimension_one_yOneQuotientToBase_away {N : ℕ} [NeZero N] (h4 : 4 ≤ N)
    (H : Subgroup (ZMod N)ˣ) :
    SmoothOfRelativeDimension 1 (yOneQuotientToBase
      (Scheme.natCast_residueField_Spec_localizationAway_ne_zero (R := ℤ) (n := N)) h4 H) :=
  have : IsNoetherianRing (Localization.Away (N : ℤ)) :=
    IsLocalization.isNoetherianRing (.powers (N : ℤ)) _ inferInstance
  inferInstance

end TauCeti.AlgebraicGeometry
