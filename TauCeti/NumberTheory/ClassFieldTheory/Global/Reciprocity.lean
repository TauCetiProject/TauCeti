/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Invariant
import Mathlib.GroupTheory.FiniteAbelian.Duality
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Open
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Finite global reciprocity

Let `K` be a number field and `L/K` a finite Galois extension, embedded in the separable closure
`Kˢ` by `ι : L →ₐ[K] Kˢ`. The global class formation `globalClassFormation K`, whose invariant is
the sum of the local invariants, has an abstract Artin reciprocity isomorphism
`ClassFormation.artinEquiv` on the layer `V ◁ G_K` of `L`, from the norm quotient of the layer to
the abelianized Galois group of the layer. Reading its two ends through

* the identification of the norm quotient of the layer with `C_K / N_{L/K}(C_L)`
  (`globalLayerNormQuotientEquiv`), and
* the identification of the Galois group of the layer with `Gal(L/K)`, by restriction along `ι`
  (`layerGalEquiv ι`),

gives **finite global reciprocity** `globalArtinEquiv K L ι : C_K / N_{L/K}(C_L) ≃ Gal(L/K)^ab`,
written additively, and the **global Artin map** `globalArtinMap K L ι : C_K → Gal(L/K)^ab`. They
are the abstract Artin equivalence and Artin map of the global class formation transported along
these identifications, and nothing else (`globalArtinEquiv_mk`). In particular the kernel of the
global Artin map is the idele-class norm group `N_{L/K}(C_L)` (`ker_globalArtinMap`), the map is
surjective, and, being defined on `C_K = 𝕀_K / Kˣ`, it kills the classes of principal ideles
(`globalArtinMap_principal`); this is immediate from the definition of `globalArtinMap` on the
quotient `C_K`, and the content of the idelic reciprocity law is carried by the class formation.
For an abelian extension, the norm index `[C_K : N_{L/K}(C_L)]` is the degree `[L : K]`
(`card_ideleClassNormQuotient`), and the global Artin map, read in `Gal(L/K)` itself, is
`ideleClassArtinMap K L : C_K →* Gal(L/K)`, surjective with kernel `N_{L/K}(C_L)`.

As in the local case, the layer of `L` does not depend on `ι`, and changing `ι` changes
`layerGalEquiv ι` only by an inner automorphism of `Gal(L/K)`, which is trivial on the
abelianization, so finite global reciprocity does not depend on the embedding
(`globalArtinEquiv_eq_of_iota`).

The global Artin maps of the different finite Galois extensions are compatible in towers. The
global class formation has an absolute Artin map `C_K → G_K^ab` whose finite restrictions are the
Artin maps of its layers (`ClassFormation.abelianizationRestrict_absoluteArtinMap`). So if
`g ∈ G_K` represents the absolute Artin symbol of `c ∈ C_K`, then the global Artin symbol of `c`
in `Gal(L/K)^ab` is the class of the restriction of `g` to `L`, for every `L`
(`globalArtinMap_eq_of_mk_eq_absoluteArtinMap`). In particular, for a `K`-embedding `M → L` of
finite Galois extensions, restricting the global Artin symbol from `L` to `M` gives the global
Artin symbol of `M/K` (`globalArtinMap_comp`).

## Main definitions

* `TauCeti.ClassFieldTheory.globalArtinEquiv K L ι`: finite global reciprocity
  `C_K / N_{L/K}(C_L) ≃ Gal(L/K)^ab`, written additively.
* `TauCeti.ClassFieldTheory.globalArtinMap K L ι`: the global Artin map `C_K → Gal(L/K)^ab`.
* `TauCeti.ClassFieldTheory.ideleClassArtinMap K L`: the global Artin map `C_K →* Gal(L/K)` of a
  finite abelian extension.

## Main results

* `TauCeti.ClassFieldTheory.globalArtinEquiv_mk`: finite global reciprocity is the Artin map of
  the global class formation, read through the identifications of the layer of `L`.
* `TauCeti.ClassFieldTheory.globalArtinEquiv_eq_of_iota`: finite global reciprocity does not
  depend on the embedding of `L` into `Kˢ`.
* `TauCeti.ClassFieldTheory.ker_globalArtinMap`,
  `TauCeti.ClassFieldTheory.globalArtinMap_eq_zero_iff`: the kernel of the global Artin map is the
  idele-class norm group `N_{L/K}(C_L)`.
* `TauCeti.ClassFieldTheory.surjective_globalArtinMap`: the global Artin map is surjective.
* `TauCeti.ClassFieldTheory.globalArtinMap_principal`: the global Artin map kills principal
  ideles.
* `TauCeti.ClassFieldTheory.globalArtinMap_eq_of_mk_eq_absoluteArtinMap`: the global Artin symbol
  in `Gal(L/K)^ab` is the restriction of any representative of the absolute Artin symbol.
* `TauCeti.ClassFieldTheory.globalArtinMap_comp`: the global Artin map is compatible with
  restriction to a Galois subextension.
* `TauCeti.ClassFieldTheory.globalArtinMap_of_ideleClassExtension_eq_sum`: the cocycle
  formula, which computes the global Artin symbol from a cocycle of the fundamental class.
* `TauCeti.ClassFieldTheory.card_ideleClassNormQuotient`: the norm index theorem
  `[C_K : N_{L/K}(C_L)] = [L : K]` for a finite abelian extension.
* `TauCeti.ClassFieldTheory.of_ideleClassArtinMap`,
  `TauCeti.ClassFieldTheory.globalArtinMap_eq_ofMul_ideleClassArtinMap`,
  `TauCeti.ClassFieldTheory.ker_ideleClassArtinMap`,
  `TauCeti.ClassFieldTheory.isOpen_ker_ideleClassArtinMap`,
  `TauCeti.ClassFieldTheory.ideleClassArtinMap_surjective`: the global Artin map of an abelian
  extension agrees with `globalArtinMap`, has kernel `N_{L/K}(C_L)`, which is open, and is
  surjective.
* `TauCeti.ClassFieldTheory.restrictNormalHom_comp_ideleClassArtinMap`,
  `TauCeti.ClassFieldTheory.restrictNormalHom_ideleClassArtinMap`,
  `TauCeti.ClassFieldTheory.algEquivRestrictNormalHom_comp_ideleClassArtinMap`,
  `TauCeti.ClassFieldTheory.algEquivRestrictNormalHom_ideleClassArtinMap`,
  `TauCeti.ClassFieldTheory.restrictNormal_ideleClassArtinMap`,
  `TauCeti.ClassFieldTheory.ideleClassArtinMap_intermediateField_eq_one_iff`,
  `TauCeti.ClassFieldTheory.ideleClassArtinMap_adjoin_simple_eq_one_iff`: compatibility of
  `ideleClassArtinMap` with restriction to abelian subextensions.
* `TauCeti.ClassFieldTheory.mem_range_ideleClassNormMap_fixedField_iff`: an idele class is a norm
  from the fixed field of a subgroup exactly when its Artin symbol belongs to that subgroup.
* `TauCeti.ClassFieldTheory.mem_range_ideleClassNormMap_iff_forall_fixedField_ker`: an idele class
  is a norm from an abelian extension if and only if it is a norm from each subextension cut out
  by a character `χ : Gal(L/K) →* Mˣ`, where `M` is a commutative monoid satisfying
  `HasEnoughRootsOfUnity M (Monoid.exponent Gal(L/K))`.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §§4–5.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §5 (including the compatibility of the
  norm residue symbol in towers).
* J. S. Milne, *Class Field Theory*, v4.03, Chapter VIII.
-/

public section

noncomputable section

open NumberField

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]

section Galois

variable [IsGalois K L]

/-! ### Finite global reciprocity -/

/-- **Finite global reciprocity** `C_K / N_{L/K}(C_L) ≃ Gal(L/K)^ab` for a finite Galois extension
`L/K` of number fields, embedded in the separable closure of `K` by `ι`: the abstract Artin
reciprocity isomorphism `ClassFormation.artinEquiv` of the global class formation on the layer of
`L`, read through `globalLayerNormQuotientEquiv K L` and `layerGalEquiv ι`. It does not depend on
`ι` (`globalArtinEquiv_eq_of_iota`). -/
def globalArtinEquiv (ι : L →ₐ[K] SeparableClosure K) :
    Additive (IdeleClassGroup (𝓞 K) K ⧸ (GlobalNumberFields.ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range) ≃+
      Additive (Group.Abelianization Gal(L/K)) :=
  (globalLayerNormQuotientEquiv K L).trans <|
    ((globalClassFormation K).artinEquiv
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L))).trans
      (MulEquiv.toAdditive (layerGalEquiv ι).abelianizationCongr)

/-- **Finite global reciprocity is the abstract Artin map**: the image of the class of
`c ∈ C_K` is the Artin symbol, for the global class formation, of `c` regarded as an element of
the ground level of the layer of `L`, carried to `Gal(L/K)^ab` by restriction along `ι`. -/
@[simp]
theorem globalArtinEquiv_mk (ι : L →ₐ[K] SeparableClosure K) (c : IdeleClassGroup (𝓞 K) K) :
    globalArtinEquiv K L ι (.ofMul (c : IdeleClassGroup (𝓞 K) K ⧸
        (GlobalNumberFields.ideleClassNormMap K L :
          IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range)) =
      MulEquiv.toAdditive (layerGalEquiv ι).abelianizationCongr
        ((globalClassFormation K).artinMap
          (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L))
          (NormalLayer.groundEquivOfOpenNormal (globalFormation K) (fixingOpenNormalSubgroup K L)
            (globalGroundEquiv K (.ofMul c)))) := by
  rw [ClassFormation.artinMap_apply, ← globalLayerNormQuotientEquiv_mk]
  rfl

/-- **Finite global reciprocity does not depend on the embedding** of `L` into the separable
closure: the layer of `L` is the same for every embedding, and two embeddings change the
identification of its Galois group with `Gal(L/K)` by an inner automorphism, which is trivial on
`Gal(L/K)^ab`. -/
theorem globalArtinEquiv_eq_of_iota (ι ι' : L →ₐ[K] SeparableClosure K) :
    globalArtinEquiv K L ι = globalArtinEquiv K L ι' := by
  rw [globalArtinEquiv, globalArtinEquiv, abelianizationCongr_layerGalEquiv ι ι']

/-! ### The global Artin map -/

/-- The **global Artin map** `C_K → Gal(L/K)^ab` of a finite Galois extension `L/K` of number
fields: the class modulo `N_{L/K}(C_L)` followed by finite global reciprocity
`globalArtinEquiv K L ι`. -/
def globalArtinMap (ι : L →ₐ[K] SeparableClosure K) :
    Additive (IdeleClassGroup (𝓞 K) K) →+ Additive (Group.Abelianization Gal(L/K)) :=
  (globalArtinEquiv K L ι).toAddMonoidHom.comp
    (MonoidHom.toAdditive (QuotientGroup.mk' (GlobalNumberFields.ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range))

/-- The global Artin map is finite global reciprocity applied to the class modulo norms. -/
theorem globalArtinMap_apply (ι : L →ₐ[K] SeparableClosure K) (c : IdeleClassGroup (𝓞 K) K) :
    globalArtinMap K L ι (.ofMul c) =
      globalArtinEquiv K L ι (.ofMul (c : IdeleClassGroup (𝓞 K) K ⧸
        (GlobalNumberFields.ideleClassNormMap K L :
          IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range)) :=
  (rfl)

/-- The global Artin map does not depend on the embedding of `L` into the separable closure. -/
theorem globalArtinMap_eq_of_iota (ι ι' : L →ₐ[K] SeparableClosure K) :
    globalArtinMap K L ι = globalArtinMap K L ι' := by
  rw [globalArtinMap, globalArtinMap, globalArtinEquiv_eq_of_iota K L ι ι']

/-- **The kernel of the global Artin map is the idele-class norm group**: the Artin symbol of
`c ∈ C_K` is trivial exactly when `c` is the norm of an idele class of `L`. -/
@[simp]
theorem globalArtinMap_eq_zero_iff (ι : L →ₐ[K] SeparableClosure K)
    (c : IdeleClassGroup (𝓞 K) K) :
    globalArtinMap K L ι (.ofMul c) = 0 ↔
      c ∈ (GlobalNumberFields.ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
  rw [globalArtinMap_apply, EmbeddingLike.map_eq_zero_iff, ofMul_eq_zero, QuotientGroup.eq_one_iff]

/-- **The kernel of the global Artin map is the idele-class norm group** `N_{L/K}(C_L)`, written
additively. -/
theorem ker_globalArtinMap (ι : L →ₐ[K] SeparableClosure K) :
    (globalArtinMap K L ι).ker =
      (GlobalNumberFields.ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range.toAddSubgroup := by
  ext c
  rw [AddMonoidHom.mem_ker, ← ofMul_toMul c, globalArtinMap_eq_zero_iff,
    Additive.mem_toAddSubgroup, toMul_ofMul]

/-- **The global Artin map is surjective.** -/
theorem surjective_globalArtinMap (ι : L →ₐ[K] SeparableClosure K) :
    Function.Surjective (globalArtinMap K L ι) :=
  (globalArtinEquiv K L ι).surjective.comp <| QuotientGroup.mk'_surjective
    (GlobalNumberFields.ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range

/-- **The global Artin map kills principal ideles**: the class in `C_K` of the principal idele of
`x ∈ Kˣ` is trivial, so its Artin symbol vanishes. This is immediate from `globalArtinMap` being
defined on the quotient `C_K = 𝕀_K / Kˣ`; the content of the idelic reciprocity law is in the
class formation that defines `globalArtinMap`, not in this lemma. -/
@[simp]
theorem globalArtinMap_principal (ι : L →ₐ[K] SeparableClosure K) (x : Kˣ) :
    globalArtinMap K L ι
        (.ofMul (IdeleGroup.unitEmbedding (𝓞 K) K x : IdeleClassGroup (𝓞 K) K)) = 0 := by
  rw [(QuotientGroup.eq_one_iff (N := IdeleGroup.principalSubgroup (𝓞 K) K) _).2 ⟨x, rfl⟩,
    ofMul_one, map_zero]

/-! ### Compatibility in towers -/

/-- **The global Artin map through a representative of the absolute Artin symbol.** If
`g ∈ G_K` represents the absolute Artin symbol of `c ∈ C_K` for the global class formation, then
for every finite Galois extension `L/K`, embedded in the separable closure by `ι`, the Artin
symbol of `c` in `Gal(L/K)^ab` is the class of the restriction of `g` along `ι`. -/
theorem globalArtinMap_eq_of_mk_eq_absoluteArtinMap (ι : L →ₐ[K] SeparableClosure K)
    {c : IdeleClassGroup (𝓞 K) K} (g : AbsoluteGaloisGroup K)
    (hg : Additive.ofMul (g : TopologicalAbelianization (AbsoluteGaloisGroup K)) =
      (globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c))) :
    globalArtinMap K L ι (.ofMul c) = .ofMul (Group.Abelianization.of (ι.restrictNormalHom g)) := by
  have hmem : g ∈ (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).ground := by simp
  -- The layer Artin map is the restriction of the absolute one, evaluated at the class of `g`.
  rw [globalArtinMap_apply, globalArtinEquiv_mk,
    ← (globalClassFormation K).abelianizationRestrict_absoluteArtinMap, ← hg,
    NormalLayer.abelianizationRestrict_mk _ ⟨g, hmem⟩]
  simp

/-- **The global Artin map is compatible in towers**: for a `K`-embedding `f : M → L` of a
finite Galois extension `M/K` into `L`, restricting the global Artin symbol in `Gal(L/K)^ab` to
`M` along `f` gives the global Artin symbol in `Gal(M/K)^ab`. -/
theorem globalArtinMap_comp {M : Type*} [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (f : M →ₐ[K] L) (ι : L →ₐ[K] SeparableClosure K) :
    (Group.Abelianization.map f.restrictNormalHom).toAdditive.comp (globalArtinMap K L ι) =
      globalArtinMap K M (ι.comp f) := by
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨c, rfl⟩ := Additive.ofMul.surjective c
  -- Represent the absolute Artin symbol of `c` by some `g ∈ G_K`; both symbols restrict `g`.
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
    ((globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c))).toMul
  have hg' := congrArg Additive.ofMul hg
  simp [globalArtinMap_eq_of_mk_eq_absoluteArtinMap K L ι g hg',
    globalArtinMap_eq_of_mk_eq_absoluteArtinMap K M (ι.comp f) g hg']

end Galois

/-! ### The cocycle formula -/

section Cocycle

open _root_.IntermediateField GlobalNumberFields _root_.groupCohomology TauCeti.groupCohomology

variable {K} {L : Type} [Field L] [NumberField L] [Algebra K L]

/-- The cocycle formula for the Artin map of the layer `V ◁ G_K` whose fixed field `E` is
identified with `L` by `φ`. -/
private theorem artinMap_groundEquivOfOpenNormal_of_eq_sum
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    {E : IntermediateField K (SeparableClosure K)} [NumberField E]
    (hE : fixedField (NormalLayer.ofOpenNormal V).top.toSubgroup = E)
    {e : (NormalLayer.ofOpenNormal V).Gal ≃* Gal(E/K)}
    (he : ∀ (u : (NormalLayer.ofOpenNormal V).ground) (x : E),
      ((e u x : E) : SeparableClosure K) = (u : AbsoluteGaloisGroup K) x)
    (φ : L ≃ₐ[K] E) {a : cocycles₂ (ideleClassRep K L)}
    (ha : ((NormalLayer.ofOpenNormal V).ideleClassCohomologyEquiv hE he 2).symm
      (ideleClassCohomologyCongr φ 2 (H2π _ a)) = (globalClassFormation K).fundamentalClass _)
    (g : Gal(L/K)) {c : IdeleClassGroup (𝓞 K) K}
    (hc : (.ofMul (ideleClassExtension K L c) : ideleClassRep K L) = ∑ h, a (h, g)) :
    (globalClassFormation K).artinMap (NormalLayer.ofOpenNormal V)
      (NormalLayer.groundEquivOfOpenNormal (globalFormation K) V (globalGroundEquiv K (.ofMul c))) =
      .ofMul (Group.Abelianization.of (e.symm (φ.autCongr g))) := by
  have := Fintype.ofFinite (NormalLayer.ofOpenNormal V).Gal
  rw [ideleClassCohomologyCongr_apply,
    NormalLayer.ideleClassCohomologyEquiv_symm_apply, mapIso_hom, mapIso_hom, H2π_comp_map_apply,
    H2π_comp_map_apply] at ha
  rw [← LinearEquiv.apply_symm_apply
    ((NormalLayer.ofOpenNormal V).groundLevelEquiv (globalFormation K))
    (NormalLayer.groundEquivOfOpenNormal _ _ _)]
  refine (globalClassFormation K).artinMap_groundLevelEquiv_of_eq_sum _ ha _ (Subtype.ext ?_)
  rw [NormalLayer.groundLevelEquiv_symm_apply_coe, NormalLayer.groundEquivOfOpenNormal_apply_coe,
    ← coe_ideleClassLevelEquiv_ideleClassExtension_eq_globalGroundEquiv hE]
  -- The extension of `c` to `E` is `∑ h, φ (a (h, g))`.
  -- The carrier of `ideleClassRep K L` is `Additive (IdeleClassGroup (𝓞 L) L)` by definition.
  have hc' : Additive.ofMul (ideleClassExtension K L c) =
      ∑ h, (a (h, g) : Additive (IdeleClassGroup (𝓞 L) L)) := hc
  have hφ := ideleClassEquiv_ideleClassExtension K L (e := RingEquiv.refl K) (f := (φ : L ≃+* E))
    (fun x ↦ φ.commutes x) c
  rw [ideleClassEquiv_refl, MulEquiv.refl_apply] at hφ
  have hsum : ideleClassLevelEquiv hE (.ofMul (ideleClassExtension K E c)) =
      ∑ h, ideleClassLevelEquiv hE (.ofMul (ideleClassEquiv (φ : L ≃+* E)
        (a (h, g) : Additive (IdeleClassGroup (𝓞 L) L)).toMul)) := by
    rw [← hφ, ← map_sum]
    exact congrArg (ideleClassLevelEquiv hE) <|
      (congrArg (ideleClassEquiv (φ : L ≃+* E)).toAdditive hc').trans (map_sum _ _ _)
  rw [hsum]
  -- Reindexing along `φ` and `e` gives the sum of the values of the transported cocycle.
  refine congrArg Subtype.val (Fintype.sum_equiv (φ.autCongr.trans e.symm).toEquiv _ _ fun h ↦ ?_)
  rw [mapCocycles₂_apply, mapCocycles₂_apply]
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulEquiv.trans_apply,
    MulEquiv.symm_symm, MonoidHom.coe_ofClass, MulEquiv.apply_symm_apply,
    MulEquiv.symm_apply_apply]
  -- What remains is the evaluation of the two coefficient maps, `Rep.ofHom` of additive
  -- equivalences, whose carriers `C_L` and `C_E` are written additively by definition.
  rfl

/-- **The cocycle formula for the global Artin map.** Let `a` be a `2`-cocycle of `Gal(L/K)` with
values in `C_L` that represents the fundamental class, and let `g ∈ Gal(L/K)`. If the idele class
`c` of `K` becomes `∑ h, a(h, g)` in `C_L`, written additively, then the global Artin symbol of `c`
is the class of `g` in `Gal(L/K)^ab`. -/
theorem globalArtinMap_of_ideleClassExtension_eq_sum [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K)
    {a : cocycles₂ (ideleClassRep K L)} (ha : H2π _ a = ideleClassFundamentalClass K L)
    (g : Gal(L/K)) {c : IdeleClassGroup (𝓞 K) K}
    (hc : (.ofMul (ideleClassExtension K L c) : ideleClassRep K L) = ∑ h, a (h, g)) :
    globalArtinMap K L ι (.ofMul c) = .ofMul (Group.Abelianization.of g) := by
  have := NumberField.of_ringEquiv _ _ ι.equivFieldRange.toRingEquiv
  have h := congrArg (globalLayerCohomologyEquiv ι 2).symm ha
  rw [← AlgHom.globalLayerCohomologyEquiv_fundamentalClass ι, AddEquiv.symm_apply_apply,
    globalLayerCohomologyEquiv_symm_apply] at h
  rw [globalArtinMap_apply, globalArtinEquiv_mk,
    artinMap_groundEquivOfOpenNormal_of_eq_sum _ _ _ ι.equivFieldRange h g hc]
  refine (MulEquiv.toAdditive_apply_apply _ _).trans (congrArg Additive.ofMul ?_)
  rw [toMul_ofMul, Group.abelianizationCongr_of]
  refine congrArg _ (ι.equivFieldRange.autCongr.injective ?_)
  exact ((layerGalEquiv ι).trans ι.equivFieldRange.autCongr).apply_symm_apply _

end Cocycle

/-! ### The norm index of an abelian extension -/

open scoped IsMulCommutative in
/-- **The norm index theorem**: for a finite abelian extension `L/K` of number fields,
`[C_K : N_{L/K}(C_L)] = [L : K]`, since finite global reciprocity identifies the norm quotient with
`Gal(L/K)^ab`, which is `Gal(L/K)` itself. -/
theorem card_ideleClassNormQuotient [IsAbelianGalois K L] :
    Nat.card (IdeleClassGroup (𝓞 K) K ⧸ (GlobalNumberFields.ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range) = Module.finrank K L := by
  rw [Nat.card_congr (MulEquiv.toAdditive.symm (globalArtinEquiv K L IsSepClosed.lift)).toEquiv,
    ← Nat.card_congr (Group.Abelianization.equivOfComm (H := Gal(L/K))).toEquiv,
    IsGalois.card_aut_eq_finrank]

/-! ### The global Artin map of an abelian extension -/

section Abelian

open scoped IsMulCommutative

variable [IsAbelianGalois K L]

/-- The **global Artin map** `C_K →* Gal(L/K)` of a finite abelian extension `L/K` of number
fields: the global Artin map `globalArtinMap`, read in `Gal(L/K)` itself, which is its own
abelianization. It is characterized by `of_ideleClassArtinMap`, for every embedding of `L` into
the separable closure. -/
def ideleClassArtinMap : IdeleClassGroup (𝓞 K) K →* Gal(L/K) :=
  Group.Abelianization.equivOfComm.symm.toMonoidHom.comp
    (MonoidHom.toAdditive.symm (globalArtinMap K L IsSepClosed.lift))

/-- **The global Artin map of an abelian extension is `globalArtinMap`**: the class in
`Gal(L/K)^ab` of the Artin symbol of `c ∈ C_K` is the global Artin symbol of `c`, for every
embedding `ι` of `L` into the separable closure. -/
theorem of_ideleClassArtinMap (ι : L →ₐ[K] SeparableClosure K) (c : IdeleClassGroup (𝓞 K) K) :
    Group.Abelianization.of (ideleClassArtinMap K L c) = (globalArtinMap K L ι (.ofMul
        c)).toMul := by
  rw [globalArtinMap_eq_of_iota K L ι IsSepClosed.lift]
  exact Group.Abelianization.equivOfComm.apply_symm_apply _

/-- Rewrites `globalArtinMap` of a finite abelian extension in terms of `ideleClassArtinMap`. -/
theorem globalArtinMap_eq_ofMul_ideleClassArtinMap (ι : L →ₐ[K] SeparableClosure K)
    (c : IdeleClassGroup (𝓞 K) K) :
    globalArtinMap K L ι (.ofMul c) =
      .ofMul (Group.Abelianization.of (ideleClassArtinMap K L c)) := by
  simpa only [ofMul_toMul] using congrArg Additive.ofMul (of_ideleClassArtinMap K L ι c).symm

/-- **The kernel of the global Artin map of an abelian extension** is the idele-class norm group
`N_{L/K}(C_L)`. -/
theorem ker_ideleClassArtinMap :
    (ideleClassArtinMap K L).ker =
      (GlobalNumberFields.ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
  ext c
  -- The Artin symbol of `c` is trivial exactly when its class in `Gal(L/K)^ab` is.
  have hc : ideleClassArtinMap K L c = 1 ↔ globalArtinMap K L IsSepClosed.lift (.ofMul c) = 0 := by
    rw [← Group.Abelianization.of_injective.eq_iff, of_ideleClassArtinMap K L IsSepClosed.lift,
        map_one,
      toMul_eq_one]
  rw [MonoidHom.mem_ker, hc, globalArtinMap_eq_zero_iff]

/-- **The global Artin map of an abelian extension has open kernel**, so every homomorphism out of
`Gal(L/K)` pulls back to a continuous character of `C_K`. -/
theorem isOpen_ker_ideleClassArtinMap :
    IsOpen ((ideleClassArtinMap K L).ker : Set (IdeleClassGroup (𝓞 K) K)) := by
  rw [ker_ideleClassArtinMap]
  exact GlobalNumberFields.isOpen_range_ideleClassNormMap K L

/-- **The global Artin map of an abelian extension is surjective.** -/
theorem ideleClassArtinMap_surjective : Function.Surjective (ideleClassArtinMap K L) := by
  intro σ
  obtain ⟨c, hc⟩ := surjective_globalArtinMap K L IsSepClosed.lift (.ofMul (Group.Abelianization.of
      σ))
  refine ⟨c.toMul, Group.Abelianization.of_injective ?_⟩
  rw [of_ideleClassArtinMap K L IsSepClosed.lift, ofMul_toMul, hc, toMul_ofMul]

open _root_.IntermediateField GlobalNumberFields in
/-- An idele class is a norm from the fixed field of a subgroup of the Galois group of a finite
abelian extension exactly when its Artin symbol belongs to that subgroup. -/
theorem mem_range_ideleClassNormMap_fixedField_iff (H : Subgroup Gal(L/K))
    (c : IdeleClassGroup (𝓞 K) K) :
    c ∈ (ideleClassNormMap K (fixedField H) :
      IdeleClassGroup (𝓞 (fixedField H)) (fixedField H) →*
        IdeleClassGroup (𝓞 K) K).range ↔ ideleClassArtinMap K L c ∈ H := by
  have := IsAbelianGalois.tower_bot K (fixedField H) L
  rw [← globalArtinMap_eq_zero_iff K _ (IsSepClosed.lift.comp (fixedField H).val)]
  have h := DFunLike.congr_fun
    (globalArtinMap_comp K L (fixedField H).val IsSepClosed.lift) (Additive.ofMul c)
  rw [← h, AddMonoidHom.comp_apply, ← ofMul_toMul (globalArtinMap K L _ _),
    ← of_ideleClassArtinMap K L IsSepClosed.lift c]
  simp only [MonoidHom.coe_toAdditive, Function.comp_apply, toMul_ofMul,
    Group.Abelianization.map_of, ofMul_eq_zero,
    IntermediateField.restrictNormalHom_val,
    Subgroup.abelianization_of_restrictNormalHom_fixedField_eq_one_iff]

open _root_.IntermediateField GlobalNumberFields in
/-- An idele class is a norm from an abelian extension exactly when it is a norm from
the fixed field of the kernel of every character `χ : Gal(L/K) →* Mˣ`, for a commutative
monoid `M` satisfying `HasEnoughRootsOfUnity M (Monoid.exponent Gal(L/K))`. -/
theorem mem_range_ideleClassNormMap_iff_forall_fixedField_ker
    (M : Type*) [CommMonoid M] [HasEnoughRootsOfUnity M (Monoid.exponent Gal(L/K))]
    (c : IdeleClassGroup (𝓞 K) K) :
    c ∈ (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →*
      IdeleClassGroup (𝓞 K) K).range ↔
      ∀ χ : Gal(L/K) →* Mˣ,
        c ∈ (ideleClassNormMap K (fixedField χ.ker) :
          IdeleClassGroup (𝓞 (fixedField χ.ker)) (fixedField χ.ker) →*
            IdeleClassGroup (𝓞 K) K).range := by
  simp_rw [mem_range_ideleClassNormMap_fixedField_iff K L, MonoidHom.mem_ker]
  rw [← ker_ideleClassArtinMap, MonoidHom.mem_ker]
  simpa only [map_one] using
    (CommGroup.forall_apply_eq_apply_iff Gal(L/K) (M := M)
      (g := ideleClassArtinMap K L c) (g' := 1)).symm

variable {K L}

/-- **Restriction functoriality of `ideleClassArtinMap` along a `K`-embedding.** For a `K`-embedding
`f : M →ₐ[K] L` between finite abelian Galois extensions of `K`, restricting the Artin map of `L/K`
along `f` gives the Artin map of `M/K`. The instance `IsAbelianGalois K M` follows from
`IsAbelianGalois K L` (`IsAbelianGalois.of_algHom`). -/
theorem restrictNormalHom_comp_ideleClassArtinMap
    {M : Type*} [Field M] [NumberField M] [Algebra K M] [IsAbelianGalois K M]
    (f : M →ₐ[K] L) :
    f.restrictNormalHom.comp (ideleClassArtinMap K L) = ideleClassArtinMap K M := by
  refine MonoidHom.ext fun c ↦ Group.Abelianization.of_injective ?_
  rw [MonoidHom.comp_apply, ← Group.Abelianization.map_of,
    of_ideleClassArtinMap K L IsSepClosed.lift c,
    of_ideleClassArtinMap K M ((IsSepClosed.lift : L →ₐ[K] SeparableClosure K).comp f) c]
  have h := DFunLike.congr_fun (globalArtinMap_comp K L f IsSepClosed.lift) (.ofMul c)
  simpa only [AddMonoidHom.comp_apply, MonoidHom.coe_toAdditive, Function.comp_apply,
    toMul_ofMul] using congrArg Additive.toMul h

/-- Restricting the Artin symbol `ideleClassArtinMap K L c` along `f : M →ₐ[K] L` gives
`ideleClassArtinMap K M c`. -/
@[simp]
theorem restrictNormalHom_ideleClassArtinMap
    {M : Type*} [Field M] [NumberField M] [Algebra K M] [IsAbelianGalois K M]
    (f : M →ₐ[K] L) (c : IdeleClassGroup (𝓞 K) K) :
    f.restrictNormalHom (ideleClassArtinMap K L c) = ideleClassArtinMap K M c :=
  DFunLike.congr_fun (restrictNormalHom_comp_ideleClassArtinMap f) c

/-- **Restriction functoriality of `ideleClassArtinMap` in a scalar tower (homomorphism form).**
For `K ⊆ E ⊆ L` with `L/K` finite abelian Galois, composing `ideleClassArtinMap K L` with
`AlgEquiv.restrictNormalHom E` gives `ideleClassArtinMap K E`. The instance `IsAbelianGalois K E`
follows from `IsAbelianGalois K L` (`IsAbelianGalois.tower_bot`). -/
theorem algEquivRestrictNormalHom_comp_ideleClassArtinMap
    {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [IsAbelianGalois K E] :
    (AlgEquiv.restrictNormalHom E).comp (ideleClassArtinMap K L) = ideleClassArtinMap K E := by
  rw [← AlgHom.restrictNormalHom_toAlgHom (F := K) (M := E) (K := L),
    restrictNormalHom_comp_ideleClassArtinMap]

/-- Applying `AlgEquiv.restrictNormalHom E` to `ideleClassArtinMap K L c` gives
`ideleClassArtinMap K E c`. -/
@[simp]
theorem algEquivRestrictNormalHom_ideleClassArtinMap
    {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [IsAbelianGalois K E] (c : IdeleClassGroup (𝓞 K) K) :
    AlgEquiv.restrictNormalHom E (ideleClassArtinMap K L c) = ideleClassArtinMap K E c :=
  DFunLike.congr_fun algEquivRestrictNormalHom_comp_ideleClassArtinMap c

/-- **Restriction functoriality of `ideleClassArtinMap` in a scalar tower.** For `K ⊆ E ⊆ L` with
`L/K` finite abelian Galois, restricting `ideleClassArtinMap K L c` to `E` gives
`ideleClassArtinMap K E c`. The instance `IsAbelianGalois K E` follows from `IsAbelianGalois K L`
(`IsAbelianGalois.tower_bot`). -/
@[simp]
theorem restrictNormal_ideleClassArtinMap
    {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [IsAbelianGalois K E] (c : IdeleClassGroup (𝓞 K) K) :
    (ideleClassArtinMap K L c).restrictNormal E = ideleClassArtinMap K E c := by
  rw [← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K E L,
    algEquivRestrictNormalHom_ideleClassArtinMap]

/-- For an intermediate field `E` of a finite abelian extension `L/K`, the Artin symbol of
`c ∈ C_K` in `Gal(E/K)` is trivial if and only if `ideleClassArtinMap K L c` belongs to
`E.fixingSubgroup`. -/
theorem ideleClassArtinMap_intermediateField_eq_one_iff (E : _root_.IntermediateField K L)
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassArtinMap K E c = 1 ↔ ideleClassArtinMap K L c ∈ E.fixingSubgroup := by
  rw [← algEquivRestrictNormalHom_ideleClassArtinMap (L := L),
    ← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker]

open _root_.IntermediateField in
/-- For an element `α` of a finite abelian extension `L/K`, the Artin symbol of `c ∈ C_K` in
`Gal(K⟮α⟯/K)` is trivial if and only if `ideleClassArtinMap K L c` fixes `α`. -/
theorem ideleClassArtinMap_adjoin_simple_eq_one_iff {α : L}
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassArtinMap K K⟮α⟯ c = 1 ↔ ideleClassArtinMap K L c α = α := by
  rw [← algEquivRestrictNormalHom_ideleClassArtinMap (L := L),
    AlgEquiv.restrictNormalHom_adjoin_eq_one_iff]
  simp only [Set.mem_singleton_iff, forall_eq]

end Abelian

end TauCeti.ClassFieldTheory
