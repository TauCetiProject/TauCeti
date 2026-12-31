/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Abelian.Maximal
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.FieldArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Restriction
public import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.NormSubgroup
import TauCeti.Algebra.Algebra.Units.Action
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgebraicClosure
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.Transfer.Basic
import TauCeti.RingTheory.Norm.Equiv

/-!
# The absolute local Artin map

Let `K` be a nonarchimedean local field. The local class formation
`TauCeti.ClassFieldTheory.localClassFormation K` lives on the formation of `(Kˢ)ˣ` over the
absolute Galois group `G_K = Gal(Kˢ/K)`. Its ground level is `Kˣ`. Its absolute Artin map
`ClassFormation.absoluteArtinMap` is the inverse limit of the finite Artin maps. Reading it
through these identifications gives the **absolute local Artin map**

```text
artinMap K : Kˣ →* G_K^ab,
```

normalized, like the finite local Artin maps, by arithmetic Frobenius. Its target is
`Field.absoluteGaloisGroupAbelianization K`, the topological abelianization of Mathlib's
absolute Galois group `Gal(AlgebraicClosure K/K)`, taken at the algebraic closure. The comparison
between the two closures is `TauCeti.absoluteGaloisGroupRestrictEquiv`, restriction to the
separable closure.

The finite restrictions of `artinMap K` are the finite local Artin maps (`artinMap_restrict`): if
`σ ∈ Gal(AlgebraicClosure K/K)` represents the absolute Artin symbol of `x ∈ Kˣ`, then for every
finite Galois extension `L/K` embedded in `Kˢ` by `ι`, the Artin symbol of `x` in `Gal(L/K)^ab` is
the class of the restriction of `σ` to `L`. The image of `artinMap K` is dense
(`denseRange_artinMap`), but it is not all of `G_K^ab`, so no statement about `G_K^ab` follows from
one about the image alone.

The norm subgroups of `Kˣ` are the preimages of the open subgroups of `G_K^ab`: every open
subgroup of `G_K^ab` is cut out by some finite Galois extension `L/K`, and its preimage under
`artinMap K` is the norm group `N_{L/K}(Lˣ)` (`exists_artinMap_mem_iff`), the kernel of the finite
local Artin map. Conversely every norm subgroup is such a preimage
(`exists_openSubgroup_artinMap_mem_iff`). Since norm groups of finite separable extensions are
open, `artinMap K` is continuous (`continuous_artinMap`), and its kernel is the intersection of
all norm subgroups (`ker_artinMap_eq_iInf`).

The absolute Artin map is functorial for the norm (`artinMap_norm`). For a finite extension `L/K`
embedded in `Kˢ` by `iota`, `TauCeti.absoluteGaloisGroupExtend K L iota` embeds `G_L` in `G_K` as
`Gal(Kˢ/iota(L))`, and it carries the Artin symbol of `x ∈ Lˣ` to that of `N_{L/K} x`. The proof
compares the two local class formations on corresponding layers
(`TauCeti.ClassFieldTheory.artinMap_localFormationLayerEquiv`) and then uses the Artin–Tate
diagram for the norm inside the formation of `K`
(`TauCeti.ClassFieldTheory.ClassFormation.artinMap_groundNorm`). On ground levels, that norm is
the field norm `N_{L/K}` (`TauCeti.ClassFieldTheory.groundNorm_layerRestriction_localFormationMap`).

The absolute Artin map is also functorial for the inclusion `Kˣ → Lˣ`, which corresponds to the
transfer `G_K → G_L^ab` (`transfer_eq_artinMap_unitsMap`). The proof is parallel, with the
Artin–Tate diagram for the inclusion of levels
(`TauCeti.ClassFieldTheory.ClassFormation.artinMap_groundInclusion`).

The absolute Artin map is natural in the local field (`artinMap_congr`). A ring isomorphism
`e : K ≃+* K'`, extended to the algebraic closures by `e'`, carries `Art_K(x)` to `Art_{K'}(e x)`.
Conjugation by `e'` is determined only up to an inner automorphism of `G_{K'}`, which is
invisible in `G_{K'}^ab`. This transports Artin symbols across identifications of local fields,
for instance from a completion of a number field to a concrete model such as `ℚ_[p]`.

## Main definitions

* `TauCeti.ClassFieldTheory.artinMap K`: the absolute local Artin map `Kˣ →* G_K^ab`.

## Main results

* `TauCeti.ClassFieldTheory.artinMap_apply`: `artinMap K` is the absolute Artin map of the local
  class formation, read through the identification of its ground level with `Kˣ` and the
  comparison of absolute Galois groups.
* `TauCeti.ClassFieldTheory.artinMap_restrict`: the finite restrictions of the absolute local
  Artin map are the finite local Artin maps.
* `TauCeti.ClassFieldTheory.abelianization_of_restrictNormalHom_maximalAbelianExtension_artinMap`:
  restricting `artinMap K x` from `K^{ab}` to a finite subextension `M` computes
  `normResidue K M x`.
* `TauCeti.ClassFieldTheory.mem_normGroup_of_mk_eq_artinMap_of_restrictNormalHom_eq_one`,
  `TauCeti.ClassFieldTheory.mem_normGroup_iff_restrictNormalHom_eq_one_of_mk_eq_artinMap`,
  `TauCeti.ClassFieldTheory.mem_normGroup_of_mk_eq_artinMap_of_fixes`: an element whose Artin
  symbol restricts trivially to (or fixes) a finite Galois extension `M/K` is a norm from `M`, and
  conversely when `M/K` is abelian.
* `TauCeti.ClassFieldTheory.mem_normGroup_iff_mem_fixingSubgroup_of_mk_eq_artinMap`: for a finite
  abelian extension `M` of `K` inside the algebraic closure, `x` is a norm from `M` exactly when a
  lift of `artinMap K x` lies in `M.fixingSubgroup`.
* `TauCeti.ClassFieldTheory.mem_normGroup_fixedField_iff`: for a finite abelian extension `M/K`,
  an element is a norm from the fixed field of `H ≤ Gal(M/K)` exactly when its norm residue
  symbol lies in `H`.
* `TauCeti.ClassFieldTheory.denseRange_artinMap`: the absolute local Artin map has dense image.
* `TauCeti.ClassFieldTheory.exists_artinMap_mem_iff`: the preimage of an open subgroup of
  `G_K^ab` is a norm subgroup.
* `TauCeti.ClassFieldTheory.exists_openSubgroup_artinMap_mem_iff`: every norm subgroup is the
  preimage of an open subgroup of `G_K^ab`.
* `TauCeti.ClassFieldTheory.continuous_artinMap`: the absolute local Artin map is continuous.
* `TauCeti.ClassFieldTheory.ker_artinMap_eq_iInf`: its kernel is the intersection of all norm
  subgroups.
* `TauCeti.ClassFieldTheory.artinMap_norm`: the absolute local Artin map is functorial for the
  norm of a finite extension.
* `TauCeti.ClassFieldTheory.transfer_eq_artinMap_unitsMap`: for a finite extension `L/K`, the
  transfer `G_K → G_L^ab` corresponds to the inclusion `Kˣ → Lˣ`.
* `TauCeti.ClassFieldTheory.artinMap_congr`: the absolute local Artin map is natural for
  isomorphisms of local fields.
* `TauCeti.ClassFieldTheory.mk_eq_artinMap_smul`: for `L/K` normal, conjugation by `g ∈ G_K` on
  `G_L^ab` corresponds to the action of the image of `g` in `Gal(L/K)` on `Lˣ`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter V, §1.
* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VI, §2.
* J.-P. Serre, *Local Fields*, Chapter XI, §3 (functoriality of the reciprocity map).
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open NormalLayer

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The **absolute local Artin map** `Kˣ →* G_K^ab` of a nonarchimedean local field `K`, into the
topological abelianization of the absolute Galois group `Gal(AlgebraicClosure K/K)`. It is the
map `ClassFormation.fieldArtinMap` of the local class formation, that is, its absolute Artin map
(`artinMap_apply`), the inverse limit of the finite local Artin maps (`artinMap_restrict`). It has
dense image (`denseRange_artinMap`). -/
def artinMap : Kˣ →* Field.absoluteGaloisGroupAbelianization K :=
  (localClassFormation K).fieldArtinMap

/-- **The absolute local Artin map is the absolute Artin map of the local class formation**: the
absolute Artin symbol of `x ∈ Kˣ`, regarded as an element of the ground level `((Kˢ)ˣ)^{G_K}`,
carried from `Gal(Kˢ/K)^ab` to `Gal(AlgebraicClosure K/K)^ab`. -/
theorem artinMap_apply (x : Kˣ) :
    artinMap K x = (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
      ((localClassFormation K).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_toSubgroup_top_eq_fieldRange K)
          (Additive.ofMul x))).toMul :=
  (localClassFormation K).fieldArtinMap_apply x

/-- **The finite restrictions of the absolute local Artin map are the finite local Artin maps.**
If `σ ∈ Gal(AlgebraicClosure K/K)` represents the absolute Artin symbol of `x ∈ Kˣ`, then for
every finite Galois extension `L/K` embedded in the separable closure by `ι`, the Artin symbol of
`x` in `Gal(L/K)^ab` is the class of the restriction of `σ` to `L`. -/
theorem artinMap_restrict (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) (x : Kˣ) (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x) :
    localArtinMap K L ι (Additive.ofMul x) =
      Additive.ofMul
        (Group.Abelianization.of (ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ))) := by
  set V := fixingOpenNormalSubgroup K L
  set a := unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
    (fixedField_toSubgroup_top_eq_fieldRange K)
    (Additive.ofMul x)
  -- The absolute Artin symbol of `x` for the local class formation is the class of the
  -- restriction of `σ` to the separable closure.
  have habs : (localClassFormation K).absoluteArtinMap a =
      Additive.ofMul ((absoluteGaloisGroupRestrictEquiv K σ : AbsoluteGaloisGroup K) :
        TopologicalAbelianization (AbsoluteGaloisGroup K)) :=
    (localClassFormation K).absoluteArtinMap_eq_of_mk_eq_fieldArtinMap x σ hσ
  have hground : groundEquivOfOpenNormal (unitsFormation K) V a =
      unitsLevelEquiv (Algebra.ofId K (SeparableClosure K)) (fixedField_ground_ofOpenNormal K V)
        (Additive.ofMul x) :=
    Subtype.ext (by simp [a])
  have hmem : (absoluteGaloisGroupRestrictEquiv K σ : AbsoluteGaloisGroup K) ∈
      (ofOpenNormal V).ground := by
    simp
  rw [localArtinMap_apply, localArtinEquiv_mk, ← hground,
    ← (localClassFormation K).abelianizationRestrict_absoluteArtinMap, habs,
    abelianizationRestrict_mk V ⟨_, hmem⟩, MulEquiv.toAdditive_apply_apply, toMul_ofMul,
    Group.abelianizationCongr_of, layerGalEquiv_mk]

/-- **Finite restrictions of `artinMap K` on `K^{ab}/K`.** Let `M` be a finite intermediate field
of `maximalAbelianExtension K (AlgebraicClosure K) / K`. Reading `artinMap K x` as an automorphism
of `K^{ab}` via `topologicalAbelianizationEquivMaximalAbelianExtension` and restricting to `M`
computes `normResidue K M x`. -/
theorem abelianization_of_restrictNormalHom_maximalAbelianExtension_artinMap
    (M : IntermediateField K (maximalAbelianExtension K (AlgebraicClosure K)))
    [FiniteDimensional K M] (x : Kˣ) :
    Group.Abelianization.of
        (AlgEquiv.restrictNormalHom M
          (topologicalAbelianizationEquivMaximalAbelianExtension K (AlgebraicClosure K)
            (artinMap K x))) =
      normResidue K M (x : Kˣ ⧸ normGroup K M) := by
  let Kab := maximalAbelianExtension K (AlgebraicClosure K)
  let ιSep : Kab →ₐ[K] SeparableClosure K :=
    IntermediateField.inclusion
      (maximalAbelianExtension_le_separableClosure K (AlgebraicClosure K))
  let ι : M →ₐ[K] SeparableClosure K := ιSep.comp M.val
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (artinMap K x)
  let σ₀ : Gal(AlgebraicClosure K/K) := σ
  have hmk :
      topologicalAbelianizationEquivMaximalAbelianExtension K (AlgebraicClosure K)
          (artinMap K x) =
        AlgEquiv.restrictNormalHom Kab σ₀ := by
    rw [← hσ]
    exact AlgEquiv.topologicalAbelianizationEquivMaximalAbelianExtension_mk σ₀
  have hcomp : Kab.val.comp M.val = (separableClosure K (AlgebraicClosure K)).val.comp ι :=
    AlgHom.ext fun _ ↦ rfl
  have hres :
      AlgEquiv.restrictNormalHom M
          (topologicalAbelianizationEquivMaximalAbelianExtension K (AlgebraicClosure K)
            (artinMap K x)) =
        ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ) := by
    rw [hmk, absoluteGaloisGroupRestrictEquiv_apply K σ₀,
      ← IntermediateField.restrictNormalHom_val M, ← IntermediateField.restrictNormalHom_val Kab,
      ← IntermediateField.restrictNormalHom_val (separableClosure K (AlgebraicClosure K)),
      AlgHom.restrictNormalHom_restrictNormalHom, AlgHom.restrictNormalHom_restrictNormalHom,
      hcomp]
  rw [hres, normResidue_mk K M ι x, artinMap_restrict K M ι x σ hσ, toMul_ofMul]

/-- If a representative `σ ∈ Gal(AlgebraicClosure K/K)` of the absolute Artin symbol of `x ∈ Kˣ`
restricts trivially to a finite Galois extension `L/K` along `ι : L →ₐ[K] SeparableClosure K`, then
`x` is a norm from `L`. -/
theorem mem_normGroup_of_mk_eq_artinMap_of_restrictNormalHom_eq_one (L : Type*) [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K)
    {x : Kˣ} (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x)
    (h : ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ) = 1) :
    x ∈ normGroup K L := by
  rw [← localArtinMap_eq_zero_iff K L ι, artinMap_restrict K L ι x σ hσ, h, map_one, ofMul_one]

open scoped IsMulCommutative in
/-- **Abelian Artin-restriction norm criterion.** For a finite abelian Galois extension `L/K`
embedded in `SeparableClosure K` by `ι`, an element `x ∈ Kˣ` is a norm from `L` if and only if any
representative `σ ∈ Gal(AlgebraicClosure K/K)` of `artinMap K x` restricts to `1` on `L`. -/
theorem mem_normGroup_iff_restrictNormalHom_eq_one_of_mk_eq_artinMap (L : Type*) [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [IsMulCommutative Gal(L/K)]
    (ι : L →ₐ[K] SeparableClosure K) {x : Kˣ} (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x) :
    x ∈ normGroup K L ↔ ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ) = 1 := by
  rw [← localArtinMap_eq_zero_iff K L ι, artinMap_restrict K L ι x σ hσ, ofMul_eq_zero,
    ← map_one Group.Abelianization.of, Group.Abelianization.of_injective.eq_iff]

/-- **An Artin symbol that fixes a finite Galois extension comes from a norm.** If
`σ ∈ Gal(AlgebraicClosure K/K)` represents the absolute Artin symbol of `x ∈ Kˣ` and fixes
pointwise a finite Galois extension `M` of `K` inside the algebraic closure, then `x` is a norm
from `M`. This is `artinMap_restrict` combined with the kernel of the finite local Artin map
(`localArtinMap_eq_zero_iff`). -/
theorem mem_normGroup_of_mk_eq_artinMap_of_fixes {x : Kˣ} (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x)
    (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [IsGalois K M]
    (hσM : ∀ z : M, DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ (z : AlgebraicClosure K) = z) :
    x ∈ normGroup K M := by
  refine mem_normGroup_of_mk_eq_artinMap_of_restrictNormalHom_eq_one K M
    (IntermediateField.inclusion (le_separableClosure K (AlgebraicClosure K) M)) σ hσ ?_
  rw [restrictNormalHom_inclusion_absoluteGaloisGroupRestrictEquiv K M σ]
  exact AlgEquiv.ext fun z ↦ Subtype.ext <|
    (AlgEquiv.restrictNormalHom_apply M σ z).trans (hσM z)

/-- **The abelian norm criterion inside the algebraic closure.** Let `M` be a finite abelian
extension of `K` inside `AlgebraicClosure K`, and let `σ` represent the absolute Artin symbol of
`x ∈ Kˣ`. Then `x` is a norm from `M` exactly when `σ` fixes `M` pointwise. -/
theorem mem_normGroup_iff_mem_fixingSubgroup_of_mk_eq_artinMap {x : Kˣ}
    (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x)
    (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M]
    [IsAbelianGalois K M] :
    x ∈ normGroup K M ↔ σ ∈ M.fixingSubgroup := by
  -- `Field.absoluteGaloisGroup K` is defined as `Gal(AlgebraicClosure K/K)`, so `σ` is an element
  -- of the domain of `AlgEquiv.restrictNormalHom M`.
  have h := MonoidHom.mem_ker (f := AlgEquiv.restrictNormalHom M) (x := σ)
  rw [IntermediateField.restrictNormalHom_ker] at h
  rw [mem_normGroup_iff_restrictNormalHom_eq_one_of_mk_eq_artinMap K M _ σ hσ,
    restrictNormalHom_inclusion_absoluteGaloisGroupRestrictEquiv K M σ]
  exact h.symm

variable {K} {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M] [IsAbelianGalois K M] in
/-- **Norms from a subextension of an abelian extension.** Let `M/K` be a finite abelian extension
and `H` a subgroup of `Gal(M/K)`. If `σ ∈ Gal(M/K)` is the norm residue symbol of `u ∈ Kˣ`, then
`u` is a norm from the fixed field of `H` exactly when `σ ∈ H`. -/
theorem mem_normGroup_fixedField_iff (H : Subgroup Gal(M/K)) {u : Kˣ} {σ : Gal(M/K)}
    (hσ : Group.Abelianization.of σ = normResidue K M u) :
    u ∈ normGroup K (IntermediateField.fixedField H) ↔ σ ∈ H := by
  have := IsAbelianGalois.tower_bot K (IntermediateField.fixedField H) M
  let ι : M →ₐ[K] SeparableClosure K := IsSepClosed.lift
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (artinMap K u)
  -- `σ` is the restriction of a representative `τ` of the absolute Artin symbol of `u`, and the
  -- Artin symbol of `u` for the fixed field is the restriction of `σ`.
  have hστ : σ = ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K τ) := by
    refine Group.Abelianization.of_injective ?_
    rw [hσ, normResidue_mk K M ι, artinMap_restrict K M ι u τ hτ, toMul_ofMul]
  rw [← localArtinMap_eq_zero_iff K _ (ι.comp (IntermediateField.fixedField H).val),
    artinMap_restrict K _ _ u τ hτ, ← AlgHom.restrictNormalHom_restrictNormalHom, ← hστ,
    IntermediateField.restrictNormalHom_val, ofMul_eq_zero,
    Subgroup.abelianization_of_restrictNormalHom_fixedField_eq_one_iff]

/-- **The absolute local Artin map has dense image**: it reaches every finite quotient of
`G_K^ab`, because every finite local Artin map is surjective. -/
theorem denseRange_artinMap : DenseRange (artinMap K) := by
  have hfun : ⇑(artinMap K) =
      ⇑(absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr ∘
      (fun a ↦ ((localClassFormation K).absoluteArtinMap a).toMul) ∘
      ⇑(unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
        (fixedField_toSubgroup_top_eq_fieldRange K)) ∘
      Additive.ofMul :=
    funext (artinMap_apply K)
  rw [hfun, DenseRange, ← Function.comp_assoc,
    ((unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
      (fixedField_toSubgroup_top_eq_fieldRange K)).surjective.comp
        Additive.ofMul.surjective).range_comp]
  exact (ContinuousMulEquiv.surjective _).denseRange.comp
    (localClassFormation K).denseRange_absoluteArtinMap (map_continuous _)

/-- **The preimage of an open subgroup under the absolute local Artin map is a norm subgroup.**
For every open subgroup `U` of `G_K^ab` there is an open normal subgroup `V` of `G_K`, cutting out
the finite Galois extension `classField K V`, such that the Artin symbol of `x ∈ Kˣ` lies in `U`
exactly when `x` is a norm from `classField K V`. -/
theorem exists_artinMap_mem_iff
    (U : OpenSubgroup (Field.absoluteGaloisGroupAbelianization K)) :
    ∃ V : OpenNormalSubgroup (AbsoluteGaloisGroup K), ∀ x : Kˣ,
      artinMap K x ∈ U ↔ x ∈ localNormSubgroup K V := by
  set e := (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
  obtain ⟨V, hV⟩ := (localClassFormation K).exists_absoluteArtinMap_mem_iff
    (U.comap (e : TopologicalAbelianization (AbsoluteGaloisGroup K) →* _) (map_continuous e))
  refine ⟨V, fun x ↦ ?_⟩
  rw [← localGroundEquiv_mem_normSubgroup_iff, ← groundEquivOfOpenNormal_unitsLevelEquiv, ← hV,
    OpenSubgroup.mem_comap, MonoidHom.coe_ofClass, artinMap_apply]

/-- **Every local norm subgroup is the preimage of an open subgroup under the absolute local Artin
map.** For every open normal subgroup `V` of `G_K` there is an open subgroup `U` of `G_K^ab`, the
kernel of the projection `G_K^ab → Gal(classField K V/K)^ab`, such that the Artin symbol of
`x ∈ Kˣ` lies in `U` exactly when `x` is a norm from `classField K V`. This is the converse of
`exists_artinMap_mem_iff`. -/
theorem exists_openSubgroup_artinMap_mem_iff (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    ∃ U : OpenSubgroup (Field.absoluteGaloisGroupAbelianization K), ∀ x : Kˣ,
      artinMap K x ∈ U ↔ x ∈ localNormSubgroup K V := by
  set e := (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
  -- the kernel of the projection onto `(G_K/V)^ab` contains the open image of `V`
  let ρ := MonoidHom.toAdditive.symm (abelianizationRestrict V)
  have hmem (y : TopologicalAbelianization (AbsoluteGaloisGroup K)) :
      y ∈ ρ.ker ↔ abelianizationRestrict V (Additive.ofMul y) = 0 :=
    MonoidHom.mem_ker.trans toMul_eq_one
  have hρ : IsOpen (ρ.ker : Set (TopologicalAbelianization (AbsoluteGaloisGroup K))) := by
    refine Subgroup.isOpen_mono (H₁ := V.toSubgroup.map (QuotientGroup.mk' _)) ?_
      (QuotientGroup.isOpenMap_coe _ V.isOpen)
    rintro _ ⟨g, hgV, rfl⟩
    have hg : g ∈ (ofOpenNormal V).ground := by simp
    rw [QuotientGroup.mk'_apply, hmem, abelianizationRestrict_mk V ⟨g, hg⟩, ofMul_eq_zero,
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr (by simpa using hgV)),
      map_one]
  refine ⟨(⟨ρ.ker, hρ⟩ : OpenSubgroup _).comap (e.symm : _ →* _) (map_continuous e.symm),
    fun x ↦ ?_⟩
  rw [OpenSubgroup.mem_comap, ← OpenSubgroup.mem_toSubgroup, MonoidHom.coe_ofClass,
    artinMap_apply, ContinuousMulEquiv.symm_apply_apply, hmem, ofMul_toMul,
    (localClassFormation K).abelianizationRestrict_absoluteArtinMap_eq_zero_iff,
    groundEquivOfOpenNormal_unitsLevelEquiv, localGroundEquiv_mem_normSubgroup_iff]

/-- **The absolute local Artin map is continuous.** The preimage of an open subgroup of `G_K^ab`
is a norm subgroup (`exists_artinMap_mem_iff`), and norm subgroups of finite separable extensions
are open in `Kˣ`. -/
theorem continuous_artinMap : Continuous (artinMap K) := by
  refine continuous_of_continuousAt_one (artinMap K) fun N hN ↦ ?_
  rw [map_one] at hN
  obtain ⟨W, hWN, hWo, hW1⟩ := mem_nhds_iff.mp hN
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWo hW1
  obtain ⟨V, hV⟩ := exists_artinMap_mem_iff K U.toOpenSubgroup
  exact Filter.mem_map.mpr <| Filter.mem_of_superset
    ((isOpen_localNormSubgroup K V).mem_nhds (one_mem _)) fun x hx ↦ hWN (hU ((hV x).mpr hx))

/-- **The kernel of the absolute local Artin map is the intersection of all norm subgroups**: the
Artin symbol of `x ∈ Kˣ` is trivial exactly when `x` is a norm from every finite Galois extension
of `K`. This says nothing about whether that intersection is trivial. -/
theorem ker_artinMap_eq_iInf :
    (artinMap K).ker = ⨅ V : OpenNormalSubgroup (AbsoluteGaloisGroup K), localNormSubgroup K V := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_iInf, artinMap_apply,
    map_eq_one_iff _ (ContinuousMulEquiv.injective _), toMul_eq_one,
    ClassFormation.absoluteArtinMap_eq_zero_iff]
  refine forall_congr' fun V ↦ ?_
  rw [groundEquivOfOpenNormal_unitsLevelEquiv, localGroundEquiv_mem_normSubgroup_iff]

/-! ### Norm functoriality -/

variable {K} in
/-- If `σ` represents the absolute Artin symbol of `x ∈ Kˣ` for the local class formation of `K`,
then its class in `G_K ⧸ V` represents the Artin symbol of `x` in the layer `V ◁ G_K`. -/
private theorem artinMap_localGroundEquiv_of_absoluteArtinMap_eq
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) {x : Kˣ} (σ : (ofOpenNormal V).ground)
    (hσ : (localClassFormation K).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_toSubgroup_top_eq_fieldRange K)
          (Additive.ofMul x)) =
      Additive.ofMul ((σ : AbsoluteGaloisGroup K) :
        TopologicalAbelianization (AbsoluteGaloisGroup K))) :
    (localClassFormation K).artinMap (ofOpenNormal V) (localGroundEquiv K V (Additive.ofMul x)) =
      Additive.ofMul (Group.Abelianization.of (σ : (ofOpenNormal V).Gal)) := by
  rw [← groundEquivOfOpenNormal_unitsLevelEquiv,
    ← ClassFormation.abelianizationRestrict_absoluteArtinMap, hσ, abelianizationRestrict_mk]

section Norm

variable {K} (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  (iota : L →ₐ[K] SeparableClosure K) [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- The norm functoriality of the absolute Artin maps of the local class formations of `L` and
`K`, read in the finite quotient of `G_K^ab` cut out by an open normal subgroup
`V ≤ Gal(Kˢ/iota(L))`. -/
private theorem abelianizationRestrict_absoluteArtinMap_normUnits
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    (hV : V ≤ (galoisSubgroup K L iota).toSubgroup) (x : Lˣ) (τ : AbsoluteGaloisGroup L)
    (hτ : (localClassFormation L).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId L (SeparableClosure L))
          (fixedField_toSubgroup_top_eq_fieldRange L)
          (Additive.ofMul x)) =
      Additive.ofMul (τ : TopologicalAbelianization (AbsoluteGaloisGroup L))) :
    abelianizationRestrict V ((localClassFormation K).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_toSubgroup_top_eq_fieldRange K)
          (Additive.ofMul (Algebra.normUnits K x)))) =
      abelianizationRestrict V (Additive.ofMul ((localFormationHom K L iota τ :
        AbsoluteGaloisGroup K) : TopologicalAbelianization (AbsoluteGaloisGroup K))) := by
  let V' := V.comap (localFormationHom K L iota) (continuous_localFormationHom K L iota)
  have T := layerRestriction_localFormationMap K L iota V hV
  have hτs :
      localFormationHom K L iota τ ∈ ((ofOpenNormal V').localFormationMap K L iota).ground := by
    rw [← OpenSubgroup.mem_toSubgroup, localFormationMap_ofOpenNormal_ground_toSubgroup K L iota,
      ← range_localFormationHom]
    exact ⟨τ, rfl⟩
  have hτV' : τ ∈ (ofOpenNormal V').ground := by simp
  -- The steps below are written with `Eq.trans` and `congrArg`: rewriting in these goals is slow.
  -- In the layer `V ◁ G_K`, `N x` is the norm of `iota x` from the restricted layer
  -- `V ◁ Gal(Kˢ/iota(L))`, which corresponds to the layer `V' ◁ G_L` over `L`.
  have hNx : localGroundEquiv K V (Additive.ofMul (Algebra.normUnits K x)) =
      T.groundNorm (unitsFormation K)
        ((localFormationLayerEquiv K L iota (ofOpenNormal V')).groundEquiv
          (localGroundEquiv L V' (Additive.ofMul x))) :=
    (groundNorm_layerRestriction_localFormationMap K L iota V hV _).symm.trans
      (congrArg (T.groundNorm (unitsFormation K))
        (groundEquiv_localFormationLayerEquiv_localGroundEquiv K L iota V' _).symm)
  -- In the layer `V' ◁ G_L`, the finite Artin symbol of `x` is the class of `τ`.
  have hL := artinMap_localGroundEquiv_of_absoluteArtinMap_eq V' ⟨τ, hτV'⟩ hτ
  -- Pass to the layer `V ◁ G_K`, apply the Artin-Tate norm diagram to `hNx`, and compare the two
  -- local class formations to reach `hL`.
  refine ((localClassFormation K).abelianizationRestrict_absoluteArtinMap V _).trans ?_
  refine (congrArg ((localClassFormation K).artinMap (ofOpenNormal V))
    ((groundEquivOfOpenNormal_unitsLevelEquiv K V _).trans hNx)).trans ?_
  refine ((localClassFormation K).artinMap_groundNorm T _).trans ?_
  refine (congrArg T.inclusionHom ((artinMap_localFormationLayerEquiv K L iota _ _).trans
    (congrArg _ hL))).trans ?_
  refine Eq.trans ?_ (abelianizationRestrict_mk V ⟨localFormationHom K L iota τ, by simp⟩).symm
  rw [MulEquiv.toAdditive_apply_apply, toMul_ofMul, Group.abelianizationCongr_of,
    localFormationLayerEquiv_galEquiv_mk K L iota _ _ ⟨_, hτs⟩ rfl,
    LayerRestriction.inclusionHom_of, LayerRestriction.galHom_mk]
  exact congrArg (fun w ↦ Additive.ofMul (Group.Abelianization.of
    (QuotientGroup.mk w : (ofOpenNormal V).Gal))) (Subtype.ext (Subgroup.coe_inclusion _ _))

/-- **Norm functoriality of the absolute local Artin map.** Let `L/K` be a finite extension of
nonarchimedean local fields, embedded in `Kˢ` by `iota`. If `τ ∈ Gal(AlgebraicClosure L/L)`
represents the absolute Artin symbol of `x ∈ Lˣ`, then its image under the embedding
`absoluteGaloisGroupExtend K L iota : G_L → G_K` represents the absolute Artin symbol of the norm
`N_{L/K} x`: in `G_K^ab`,

```text
Art_K (N_{L/K} x) = absoluteGaloisGroupExtend K L iota (Art_L x).
```
-/
theorem artinMap_norm (x : Lˣ) (τ : Field.absoluteGaloisGroup L)
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization L) = artinMap L x) :
    (absoluteGaloisGroupExtend K L iota τ : Field.absoluteGaloisGroupAbelianization K) =
      artinMap K (Algebra.normUnits K x) := by
  -- On the separable closures the absolute Artin symbol of `x` is the class of the restriction
  -- `τ'` of `τ`, and `absoluteGaloisGroupExtend` is `localFormationHom`.
  set τ' := absoluteGaloisGroupRestrictEquiv L τ
  have habs := (localClassFormation L).absoluteArtinMap_eq_of_mk_eq_fieldArtinMap x τ hτ
  -- It suffices to compare the two symbols in the quotients cut out by the open normal subgroups
  -- of `G_K` contained in `Gal(Kˢ/iota(L))`.
  -- Instance search does not find zero-dimensionality within its default budget here, so
  -- assemble it from the Krull topology being Hausdorff, compact and totally disconnected.
  have : T2Space (AbsoluteGaloisGroup K) := krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (galoisSubgroup K L iota).isOpen (one_mem _)
  have key : (localClassFormation K).absoluteArtinMap
      (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
        (fixedField_toSubgroup_top_eq_fieldRange K)
        (Additive.ofMul (Algebra.normUnits K x))) =
      Additive.ofMul ((localFormationHom K L iota τ' : AbsoluteGaloisGroup K) :
        TopologicalAbelianization (AbsoluteGaloisGroup K)) :=
    eq_of_forall_le_abelianizationRestrict_eq N fun V hV ↦
      abelianizationRestrict_absoluteArtinMap_normUnits L iota V
        ((OpenNormalSubgroup.toSubgroup_le.mpr hV).trans hN) x τ' habs
  rw [artinMap_apply, key, toMul_ofMul, ContinuousMulEquiv.topologicalAbelianizationCongr_mk]
  congr 1
  rw [ContinuousMulEquiv.eq_symm_apply, absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend,
    localFormationHom_apply]

end Norm

/-! ### Functoriality for the transfer -/

section Transfer

variable {K} (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  (iota : L →ₐ[K] SeparableClosure K)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- For an open normal subgroup `V ≤ Gal(Kˢ/iota(L))` of `G_K`, the transfer from `G_K ⧸ V` to
`Gal(Kˢ/iota(L)) ⧸ V` is induced by the transfer from `G_K` to `G_L`: the transfer is natural along
the projection `G_K → G_K ⧸ V`. -/
private theorem transferHom_layerRestriction_localFormationMap
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    (hV : V ≤ (galoisSubgroup K L iota).toSubgroup) (σ : (ofOpenNormal V).ground) :
    (layerRestriction_localFormationMap K L iota V hV).transferHom
        (Additive.ofMul (Group.Abelianization.of (σ : (ofOpenNormal V).Gal))) =
      (localFormationLayerEquiv K L iota (ofOpenNormal (V.comap (localFormationHom K L iota)
        (continuous_localFormationHom K L iota)))).galEquiv.abelianizationCongr.toAdditive
        (abelianizationRestrict _ (Additive.ofMul (MonoidHom.transfer
          ((QuotientGroup.mk' (commutator (AbsoluteGaloisGroup L)).topologicalClosure).comp
            (MonoidHom.ofInjective (injective_localFormationHom K L iota)).symm.toMonoidHom)
          (σ : AbsoluteGaloisGroup K)))) := by
  let V' := V.comap (localFormationHom K L iota) (continuous_localFormationHom K L iota)
  have T := layerRestriction_localFormationMap K L iota V hV
  let E := (localFormationLayerEquiv K L iota (ofOpenNormal V')).galEquiv.abelianizationCongr
  let ρ : TopologicalAbelianization (AbsoluteGaloisGroup L) →* Group.Abelianization
      ((ofOpenNormal V').localFormationMap K L iota).Gal :=
    MonoidHom.toAdditive.symm ((E.toAdditive : _ →+ _).comp (abelianizationRestrict V'))
  have hρ_apply (τ : AbsoluteGaloisGroup L) : ρ (τ : TopologicalAbelianization _) =
      E (abelianizationRestrict V' (Additive.ofMul
        (τ : TopologicalAbelianization (AbsoluteGaloisGroup L)))).toMul := by
    simp [ρ]
  let f : AbsoluteGaloisGroup K →* (ofOpenNormal V).Gal :=
    (galOfOpenNormalEquiv V).symm.toMonoidHom.comp (QuotientGroup.mk' V.toSubgroup)
  have hf (g : (ofOpenNormal V).ground) : f g = (g : (ofOpenNormal V).Gal) :=
    (galOfOpenNormalEquiv V).symm_apply_eq.2 (galOfOpenNormalEquiv_mk V g).symm
  have hground (g : AbsoluteGaloisGroup K) : g ∈ (ofOpenNormal V).ground := by simp
  have hmem (g : AbsoluteGaloisGroup K) : g ∈ (localFormationHom K L iota).range ↔
      g ∈ ((ofOpenNormal V').localFormationMap K L iota).ground := by
    rw [← OpenSubgroup.mem_toSubgroup, localFormationMap_ofOpenNormal_ground_toSubgroup K L iota,
      ← range_localFormationHom]
  -- `ρ` is the restriction of `τ ∈ G_L` to the layer over `K` that corresponds to `V' ◁ G_L`.
  have hρ (τ : AbsoluteGaloisGroup L) (y : ((ofOpenNormal V').localFormationMap K L iota).Gal)
      (hy : f (localFormationHom K L iota τ) = T.galHom y) :
      Group.Abelianization.of y = ρ (τ : TopologicalAbelianization (AbsoluteGaloisGroup L)) := by
    have hτ := (hmem _).1 ⟨τ, rfl⟩
    obtain rfl : y = QuotientGroup.mk ⟨_, hτ⟩ := T.galHom_injective <| by
      rw [← hy, hf ⟨_, hground _⟩, LayerRestriction.galHom_mk]
      exact congrArg _ (Subtype.ext (Subgroup.coe_inclusion T.ground_toSubgroup_le ⟨_, hτ⟩).symm)
    rw [hρ_apply, abelianizationRestrict_mk V' ⟨τ, by simp⟩, toMul_ofMul,
      Group.abelianizationCongr_of,
      localFormationLayerEquiv_galEquiv_mk K L iota _ _ ⟨_, hτ⟩ rfl]
  rw [T.transferHom_of, ← hf, ← MonoidHom.transfer_comp_ofInjective_symm_apply
    (injective_localFormationHom K L iota) T.galHom_injective
    (fun q ↦ q.induction_on fun q ↦ q.induction_on fun g ↦ ⟨g, congrArg _ (hf g)⟩)
    (fun g ↦ by rw [hf ⟨g, hground g⟩, T.mk_mem_range_galHom_iff, hmem])
    (ϕ := ρ.comp (QuotientGroup.mk' (commutator (AbsoluteGaloisGroup L)).topologicalClosure))
    hρ, MonoidHom.comp_assoc, MonoidHom.transfer_comp]
  simp [ρ, E, V']

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- The transfer functoriality of the absolute Artin maps of the local class formations of `K` and
`L`, read in the finite quotient of `G_L^ab` cut out by the inverse image of an open normal subgroup
`V ≤ Gal(Kˢ/iota(L))` of `G_K`. -/
private theorem abelianizationRestrict_absoluteArtinMap_unitsMap
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    (hV : V ≤ (galoisSubgroup K L iota).toSubgroup) (x : Kˣ) (σ : AbsoluteGaloisGroup K)
    (hσ : (localClassFormation K).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_toSubgroup_top_eq_fieldRange K)
          (Additive.ofMul x)) =
      Additive.ofMul (σ : TopologicalAbelianization (AbsoluteGaloisGroup K))) :
    abelianizationRestrict (V.comap (localFormationHom K L iota)
          (continuous_localFormationHom K L iota)) ((localClassFormation L).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId L (SeparableClosure L))
          (fixedField_toSubgroup_top_eq_fieldRange L)
          (Additive.ofMul (Units.map (algebraMap K L : K →* L) x)))) =
      abelianizationRestrict (V.comap (localFormationHom K L iota)
          (continuous_localFormationHom K L iota)) (Additive.ofMul (MonoidHom.transfer
        ((QuotientGroup.mk' (commutator (AbsoluteGaloisGroup L)).topologicalClosure).comp
          (MonoidHom.ofInjective (injective_localFormationHom K L iota)).symm.toMonoidHom) σ)) := by
  let V' := V.comap (localFormationHom K L iota) (continuous_localFormationHom K L iota)
  have T := layerRestriction_localFormationMap K L iota V hV
  let e := localFormationLayerEquiv K L iota (ofOpenNormal V')
  have hσV : σ ∈ (ofOpenNormal V).ground := by simp
  -- In the ground level of the restricted layer, `x ∈ Kˣ` corresponds to its image in `Lˣ`.
  have hx : e.groundEquiv
      (localGroundEquiv L V' (Additive.ofMul (Units.map (algebraMap K L : K →* L) x))) =
        T.groundInclusion (unitsFormation K) (localGroundEquiv K V (Additive.ofMul x)) :=
    (groundEquiv_localFormationLayerEquiv_localGroundEquiv K L iota V' _).trans
      (groundInclusion_layerRestriction_localFormationMap K L iota V hV _).symm
  -- In the layer `V ◁ G_K`, the finite Artin symbol of `x` is the class of `σ`.
  have hK := artinMap_localGroundEquiv_of_absoluteArtinMap_eq V ⟨σ, hσV⟩ hσ
  -- Pass to the layer over `K` and apply the Artin-Tate diagram for the inclusion of levels.
  refine ((localClassFormation L).abelianizationRestrict_absoluteArtinMap V' _).trans
    ((congrArg ((localClassFormation L).artinMap (ofOpenNormal V'))
      (groundEquivOfOpenNormal_unitsLevelEquiv L V' _)).trans
        (e.galEquiv.abelianizationCongr.toAdditive.injective ?_))
  refine (artinMap_localFormationLayerEquiv K L iota _ _).symm.trans ((congrArg _ hx).trans ?_)
  exact ((localClassFormation K).artinMap_groundInclusion T _).trans ((congrArg _ hK).trans
    (transferHom_layerRestriction_localFormationMap L iota V hV ⟨σ, hσV⟩))

/-- The transfer functoriality of the absolute Artin maps of the local class formations of `K` and
`L`: the case of `transfer_eq_artinMap_unitsMap` in which `G_K` and `G_L` are the Galois groups of
the separable closures. -/
private theorem absoluteArtinMap_unitsMap (x : Kˣ) (σ : AbsoluteGaloisGroup K)
    (hσ : (localClassFormation K).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_toSubgroup_top_eq_fieldRange K)
          (Additive.ofMul x)) =
      Additive.ofMul (σ : TopologicalAbelianization (AbsoluteGaloisGroup K))) :
    (localClassFormation L).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId L (SeparableClosure L))
          (fixedField_toSubgroup_top_eq_fieldRange L)
          (Additive.ofMul (Units.map (algebraMap K L : K →* L) x))) =
      Additive.ofMul (MonoidHom.transfer
        ((QuotientGroup.mk' (commutator (AbsoluteGaloisGroup L)).topologicalClosure).comp
          (MonoidHom.ofInjective (injective_localFormationHom K L iota)).symm.toMonoidHom) σ) := by
  refine eq_of_forall_abelianizationRestrict_eq fun W ↦ ?_
  -- As in `artinMap_norm`, instance search needs help with the zero-dimensionality of `G_K`.
  have : T2Space (AbsoluteGaloisGroup K) := krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  -- The image of `W` in `G_K` is open, so it contains an open normal subgroup `V` of `G_K`.
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpenMap_localFormationHom K L iota _ W.isOpen) ⟨1, one_mem _, map_one _⟩
  have hVW : V.comap (localFormationHom K L iota) (continuous_localFormationHom K L iota) ≤ W := by
    intro τ hτ
    obtain ⟨τ', hτ', h⟩ := hV hτ
    exact injective_localFormationHom K L iota h ▸ hτ'
  have T := LayerRefinement.ofOpenNormal hVW
  rw [← T.quotientHom_abelianizationRestrict, ← T.quotientHom_abelianizationRestrict,
    abelianizationRestrict_absoluteArtinMap_unitsMap L iota V (fun g hg ↦ ?_) x σ hσ]
  obtain ⟨τ, -, rfl⟩ := hV hg
  exact range_localFormationHom K L iota ▸ ⟨τ, rfl⟩

/-- **Transfer functoriality of the absolute local Artin map.** Let `L/K` be a finite extension of
nonarchimedean local fields, embedded in `Kˢ` by `iota`. The embedding
`absoluteGaloisGroupExtend K L iota : G_L → G_K` has an image of finite index, so there is a
transfer `G_K → G_L^ab`. If `σ ∈ G_K` represents the absolute Artin symbol of `x ∈ Kˣ`, then the
transfer of `σ` is the absolute Artin symbol of `x` as an element of `Lˣ`. -/
theorem transfer_eq_artinMap_unitsMap (x : Kˣ) (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x) :
    MonoidHom.transfer
        ((QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup L)).topologicalClosure).comp
          (MonoidHom.ofInjective (injective_absoluteGaloisGroupExtend K L iota)).symm.toMonoidHom)
        σ =
      artinMap L (Units.map (algebraMap K L : K →* L) x) := by
  -- On the separable closures the absolute Artin symbol of `x` is the restriction of `σ`.
  rw [artinMap_apply, absoluteArtinMap_unitsMap L iota x _
    ((localClassFormation K).absoluteArtinMap_eq_of_mk_eq_fieldArtinMap x σ hσ), toMul_ofMul]
  -- Transport the transfer along the comparison of the two closures of `K`.
  have h (τ : Field.absoluteGaloisGroup L) :
      absoluteGaloisGroupRestrictEquiv K (absoluteGaloisGroupExtend K L iota τ) =
        localFormationHom K L iota (absoluteGaloisGroupRestrictEquiv L τ) :=
    (absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend K L iota τ).trans
      (localFormationHom_apply K L iota _).symm
  refine (MonoidHom.transfer_comp_ofInjective_symm_apply
    (injective_absoluteGaloisGroupExtend K L iota) (injective_localFormationHom K L iota)
    (f := (absoluteGaloisGroupRestrictEquiv K).toMulEquiv.toMonoidHom)
    (ϕ' := ((absoluteGaloisGroupRestrictEquiv L).symm.topologicalAbelianizationCongr :
      _ →* _).comp (QuotientGroup.mk' (commutator (AbsoluteGaloisGroup L)).topologicalClosure))
    ?_ ?_ ?_ σ).trans ?_
  · exact QuotientGroup.mk_surjective.comp (absoluteGaloisGroupRestrictEquiv K).surjective
  · refine fun g ↦ ⟨fun ⟨τ', hτ'⟩ ↦ ⟨(absoluteGaloisGroupRestrictEquiv L).symm τ',
      (absoluteGaloisGroupRestrictEquiv K).injective ?_⟩, fun ⟨τ, hτ⟩ ↦ ⟨_, hτ ▸ (h τ).symm⟩⟩
    exact ((h _).trans (congrArg _ (ContinuousMulEquiv.apply_symm_apply _ _))).trans hτ'
  · intro τ τ' hτ
    obtain rfl := injective_localFormationHom K L iota ((h τ).symm.trans hτ)
    refine (ContinuousMulEquiv.topologicalAbelianizationCongr_mk _ _).trans ?_
    rw [ContinuousMulEquiv.symm_apply_apply, QuotientGroup.mk'_apply]
  · rw [MonoidHom.comp_assoc, MonoidHom.transfer_comp, MonoidHom.comp_apply,
      MonoidHom.coe_ofClass]
    simp

end Transfer

/-! ### Naturality in the local field -/

section Congr

variable {K} {K' : Type} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K']

/-- **The absolute local Artin map is natural in the local field.** Let `e : K ≃+* K'` be a
ring isomorphism of nonarchimedean local fields and `e'` an extension of `e` to the algebraic
closures. If `σ ∈ G_K` represents the absolute Artin symbol of `x ∈ Kˣ`, then its conjugate
`σ' = e' ∘ σ ∘ e'⁻¹ ∈ G_{K'}` represents the absolute Artin symbol of `e x`:

```text
Art_{K'} (e x) = e' ∘ Art_K (x) ∘ e'⁻¹.
```

Two extensions of `e` differ by an element of `G_{K'}`, and conjugation by it is invisible in
`G_{K'}^ab`, so every extension `e'` is allowed. Continuity of `e` is not assumed: it is automatic,
as `e` is compatible with the valuations (`ValuativeExtension.of_isNonarchimedeanLocalField`). -/
theorem artinMap_congr (e : K ≃+* K')
    (e' : AlgebraicClosure K ≃+* AlgebraicClosure K')
    (he' : ∀ c : K, e' (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K' (AlgebraicClosure K') (e c))
    (x : Kˣ) (σ : Field.absoluteGaloisGroup K) (σ' : Field.absoluteGaloisGroup K')
    (hσσ' : ∀ y : AlgebraicClosure K, e' (σ.toRingEquiv y) = σ'.toRingEquiv (e' y))
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x) :
    (σ' : Field.absoluteGaloisGroupAbelianization K') =
      artinMap K' (Units.map e.toMonoidHom x) := by
  -- Regard `K` as an extension of degree one of `K'` along `e⁻¹`.
  let _ : Algebra K' K := e.symm.toRingHom.toAlgebra
  let eA : K' ≃ₐ[K'] K := AlgEquiv.ofCommutes (e := e.symm) fun _ ↦ rfl
  have : FiniteDimensional K' K := eA.toLinearEquiv.finiteDimensional
  let iota : K →ₐ[K'] SeparableClosure K' := (Algebra.ofId K' (SeparableClosure K')).comp eA.symm
  -- Along `iota`, `absoluteGaloisGroupExtend` is conjugation by `e'` up to an inner automorphism,
  -- and the norm of `K/K'` is `e`, so `artinMap_norm` gives the claim.
  obtain ⟨γ, -, hγ⟩ := exists_absoluteGaloisGroupExtend_eq_conj K' K iota e' he'
  -- `eA⁻¹` is `e` as a function.
  have hnorm : Algebra.normUnits K' x = Units.map e.toMonoidHom x :=
    eA.symm.normUnits_eq_map x
  rw [← hnorm, ← artinMap_norm K iota x σ hσ, hγ σ σ' hσσ', QuotientGroup.mk_mul,
    QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_cancel_comm]

/-- **The absolute local Artin map is equivariant.** Let `L` be a nonarchimedean local field, finite
and normal over a field `K` and embedded in `Kˢ` by `ι`. If `τ ∈ G_L` represents the absolute Artin
symbol of `x ∈ Lˣ`, then the conjugate of `τ` by `g ∈ G_K` represents the absolute Artin symbol of
`h x`, for `h` the image of `g` in `Gal(L/K)`. -/
theorem mk_eq_artinMap_smul {K L : Type} [Field K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [FiniteDimensional K L] [Normal K L]
    (ι : L →ₐ[K] SeparableClosure K) (g : Field.absoluteGaloisGroup K)
    {τ τ' : Field.absoluteGaloisGroup L} {x : Lˣ}
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization L) = artinMap L x)
    (hτ' : absoluteGaloisGroupExtend K L ι τ' = g * absoluteGaloisGroupExtend K L ι τ * g⁻¹) :
    (τ' : Field.absoluteGaloisGroupAbelianization L) =
      artinMap L (ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K g) • x) := by
  -- `G_K` acts on the algebraic closure of `L` through its identification `ψ` with that of `K`.
  let ψ := algebraicClosureRingEquiv K L ι
  let a := Field.absoluteGaloisGroup.toAlgEquiv g
  rw [← AlgEquiv.unitsMap_toRingEquiv]
  refine artinMap_congr _ ((ψ.trans a.toRingEquiv).trans ψ.symm) (fun c ↦ ?_) x τ τ' (fun y ↦ ?_) hτ
  · apply ψ.injective
    simp only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply, AlgEquiv.coe_toRingEquiv, ψ, a]
    rw [algebraicClosureRingEquiv_algebraMap, algebraicClosureRingEquiv_algebraMap,
      ι.restrictNormalHom_commutes]
    -- `rw` does not reach this goal: `g` lies in `Field.absoluteGaloisGroup K`, which is
    -- `Gal(AlgebraicClosure K/K)` by definition only, and `toAlgEquiv g` is `g`.
    exact (coe_absoluteGaloisGroupRestrictEquiv_apply K _ (ι c)).symm
  · have h (z) : Field.absoluteGaloisGroup.toAlgEquiv (absoluteGaloisGroupExtend K L ι τ') (a z) =
        a (Field.absoluteGaloisGroup.toAlgEquiv (absoluteGaloisGroupExtend K L ι τ) z) := by
      simpa only [map_mul, AlgEquiv.mul_apply] using DFunLike.congr_fun
        (congrArg Field.absoluteGaloisGroup.toAlgEquiv (eq_mul_inv_iff_mul_eq.1 hτ')) z
    apply ψ.injective
    simp only [Field.absoluteGaloisGroup.toRingEquiv_apply, RingEquiv.trans_apply,
      AlgEquiv.coe_toRingEquiv, RingEquiv.apply_symm_apply]
    rw [← absoluteGaloisGroupExtend_apply_algebraicClosureRingEquiv,
      ← absoluteGaloisGroupExtend_apply_algebraicClosureRingEquiv, RingEquiv.apply_symm_apply, h]

end Congr

end TauCeti.ClassFieldTheory
