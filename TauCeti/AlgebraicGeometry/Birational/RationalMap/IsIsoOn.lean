/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.PartialIso
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Basic
import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Opens on which a rational map is an isomorphism

For `X` reduced and `Y` separated, a rational map `f : X ⤏ Y` is an isomorphism on an open
`U` if it is defined on `U` and induces an open immersion `U ⟶ Y`. The open need not be dense.
The morphism `h.hom` of `h : f.IsIsoOn U` has image `h.hom.opensRange`.

Suppose the morphism on the domain of definition is separated. For separated `X`, this follows
by applying `Scheme.IsSeparated.of_isSeparated` to `f.toPartialMap.domain.ι` and then using
typeclass inference.
Given a partial isomorphism `φ` representing `f`, one can prescribe such an open `U` and enlarge
the source of the representative to `U ⊔ φ.source`.
The target grows to the union of the original target and the image of `U`
(`PartialIso.existsUnique_partialIso_source_eq_sup`). Thus a factorization preserving the source
of the enlarged representative preserves the prescribed open at both ends.
The argument uses the iso locus of the morphism on the domain of definition of `f`, so it
works without irreducibility or Noetherian hypotheses.

## References

* D. Abramovich, K. Karu, K. Matsuki and J. Włodarczyk, *Torification and factorization
  of birational maps*, Theorem 0.3.1.
* D. Abramovich and M. Temkin, *Functorial factorization of birational maps for qe schemes
  in characteristic 0*, §1.6.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} [IsReduced X] [Y.IsSeparated] {U V : X.Opens}

namespace RationalMap

/-- A rational map is an isomorphism on `U` if it is defined there and maps `U`
isomorphically onto an open of the target. -/
@[mk_iff]
structure IsIsoOn (f : X ⤏ Y) (U : X.Opens) : Prop where
  /-- The map is defined on all of `U`. -/
  le_domain : U ≤ f.domain
  /-- Its restriction to `U` is an open immersion. -/
  isOpenImmersion : IsOpenImmersion
    (X.homOfLE (le_domain.trans_eq f.toPartialMap_domain.symm) ≫ f.toPartialMap.hom)

namespace IsIsoOn

variable {f : X ⤏ Y}

/-- The open immersion induced by a rational map on an open where it is an isomorphism. -/
noncomputable def hom (h : f.IsIsoOn U) : U.toScheme ⟶ Y :=
  X.homOfLE (h.le_domain.trans_eq f.toPartialMap_domain.symm) ≫ f.toPartialMap.hom

/-- The open immersion is the restriction of the morphism on the domain of definition. -/
theorem hom_def (h : f.IsIsoOn U) :
    h.hom = X.homOfLE (h.le_domain.trans_eq f.toPartialMap_domain.symm) ≫ f.toPartialMap.hom :=
  (rfl)

instance (h : f.IsIsoOn U) : IsOpenImmersion h.hom := h.isOpenImmersion

/-- Being an isomorphism on an open passes to smaller opens. -/
theorem mono (h : f.IsIsoOn V) (i : U ≤ V) : f.IsIsoOn U := by
  refine ⟨i.trans h.le_domain, ?_⟩
  have : IsOpenImmersion (X.homOfLE i ≫ h.hom) := inferInstance
  rwa [hom_def, homOfLE_homOfLE_assoc] at this

/-- The open immersions on nested opens agree on the smaller one. -/
@[reassoc (attr := simp)]
theorem homOfLE_hom (h : f.IsIsoOn V) (i : U ≤ V) :
    X.homOfLE i ≫ h.hom = (h.mono i).hom := by
  rw [hom_def, hom_def, homOfLE_homOfLE_assoc]

/-- The image of a union on which the map is an isomorphism is the union of the images. -/
theorem opensRange_hom_sup (h : f.IsIsoOn (U ⊔ V)) :
    h.hom.opensRange = (h.mono le_sup_left).hom.opensRange ⊔
      (h.mono le_sup_right).hom.opensRange := by
  have hcover := X.opensRange_homOfLE_sup_eq_top (le_sup_left : U ≤ U ⊔ V) le_sup_right le_rfl
  have he := congrArg (fun W ↦ h.hom ''ᵁ W) hcover.symm
  rw [Hom.image_top_eq_opensRange] at he
  have hres {W : X.Opens} (i : W ≤ U ⊔ V) :
      (h.mono i).hom.opensRange = h.hom ''ᵁ (X.homOfLE i).opensRange := by
    rw [← Hom.opensRange_comp]
    simp only [homOfLE_hom]
  rw [he, hres le_sup_left, hres le_sup_right]
  exact TopologicalSpace.Opens.ext (Set.image_union _ _ _)

/-- If `f` is an isomorphism on two opens, one dense, it is an isomorphism on their union
when the morphism on the domain of definition is separated. -/
theorem sup_of_dense [IsSeparated f.toPartialMap.hom] (h : f.IsIsoOn U) (h' : f.IsIsoOn V)
    (hd : Dense (V : Set X)) : f.IsIsoOn (U ⊔ V) := by
  let g := f.toPartialMap.hom
  have hi := Opens.isDominant_homOfLE hd (h'.le_domain.trans_eq f.toPartialMap_domain.symm)
  have := h'.isOpenImmersion
  have hd' := g.dense_preimage_isoLocus_of_isOpenImmersion_comp
    (X.homOfLE (h'.le_domain.trans_eq f.toPartialMap_domain.symm))
  have hiff {W : X.Opens} (i : W ≤ f.toPartialMap.domain) :
      IsOpenImmersion (X.homOfLE i ≫ g) ↔ f.toPartialMap.domain.ι ⁻¹ᵁ W ≤ g ⁻¹ᵁ g.isoLocus := by
    rw [g.isOpenImmersion_comp_iff_of_dense_preimage_isoLocus hd', opensRange_homOfLE]
  refine ⟨sup_le h.le_domain h'.le_domain, (hiff _).mpr ?_⟩
  rw [Hom.preimage_sup]
  exact sup_le ((hiff _).mp h.isOpenImmersion) ((hiff _).mp h'.isOpenImmersion)

end IsIsoOn

end RationalMap

/-- The rational map of a partial isomorphism is an isomorphism on its source. -/
theorem PartialIso.isIsoOn_source (φ : X.PartialIso Y) :
    φ.toRationalMap.IsIsoOn φ.source := by
  refine ⟨φ.toPartialMap.le_domain_toRationalMap, ?_⟩
  rw [← φ.toPartialMap.hom_eq_homOfLE_comp_toPartialMap rfl, PartialIso.toPartialMap_hom]
  infer_instance

/-- On the source, the open immersion recovers the original partial isomorphism. -/
@[simp]
theorem PartialIso.isIsoOn_source_hom (φ : X.PartialIso Y) :
    φ.isIsoOn_source.hom = φ.iso.hom ≫ φ.target.ι := by
  rw [RationalMap.IsIsoOn.hom_def, ← φ.toPartialMap.hom_eq_homOfLE_comp_toPartialMap rfl,
    PartialIso.toPartialMap_hom]

/-- The image of the source of a representative is its target. -/
@[simp↓]
theorem PartialIso.opensRange_isIsoOn_source_hom (φ : X.PartialIso Y) :
    φ.isIsoOn_source.hom.opensRange = φ.target := by
  simp only [PartialIso.isIsoOn_source_hom, Hom.opensRange_comp_of_isIso, Opens.opensRange_ι]

namespace RationalMap.IsIsoOn

variable {f : X ⤏ Y} [f.IsDominant]

/-- The immersion on a dense open where a dominant rational map is an isomorphism
has dense image. -/
theorem isDominant_hom (h : f.IsIsoOn U) (hd : Dense (U : Set X)) : IsDominant h.hom := by
  have : IsDominant f.toPartialMap.hom := by
    rwa [← PartialMap.isDominant_toRationalMap_iff, toRationalMap_toPartialMap]
  exact f.toPartialMap.isDominant_restrict_hom U hd
    (h.le_domain.trans_eq f.toPartialMap_domain.symm)

/-- A dominant rational map gives a partial isomorphism with any prescribed dense source
on which the map is an isomorphism. -/
noncomputable def partialIso (h : f.IsIsoOn U) (hd : Dense (U : Set X)) : X.PartialIso Y where
  source := U
  dense_source := hd
  target := h.hom.opensRange
  dense_target := have := h.isDominant_hom hd; h.hom.denseRange
  iso := h.hom.isoOpensRange

@[simp]
theorem partialIso_source (h : f.IsIsoOn U) (hd : Dense (U : Set X)) :
    (h.partialIso hd).source = U := (rfl)

@[simp]
theorem partialIso_target (h : f.IsIsoOn U) (hd : Dense (U : Set X)) :
    (h.partialIso hd).target = h.hom.opensRange := (rfl)

/-- The isomorphism is the one onto the open image, transported along the source
and target equalities. -/
theorem partialIso_iso (h : f.IsIsoOn U) (hd : Dense (U : Set X)) :
    (h.partialIso hd).iso = X.isoOfEq (h.partialIso_source hd) ≪≫ h.hom.isoOpensRange ≪≫
      Y.isoOfEq (h.partialIso_target hd).symm := by
  simp [partialIso]

/-- The underlying partial map is the restriction of the canonical representative. -/
theorem toPartialMap_partialIso (h : f.IsIsoOn U) (hd : Dense (U : Set X)) :
    (h.partialIso hd).toPartialMap =
      f.toPartialMap.restrict U hd (h.le_domain.trans_eq f.toPartialMap_domain.symm) := by
  apply PartialMap.ext _ _ (by simp)
  simp [partialIso, hom_def]

/-- The partial isomorphism with prescribed source represents the original rational map. -/
@[simp]
theorem toRationalMap_partialIso (h : f.IsIsoOn U) (hd : Dense (U : Set X)) :
    (h.partialIso hd).toRationalMap = f := by
  rw [PartialIso.toRationalMap, toPartialMap_partialIso, PartialMap.restrict_toRationalMap,
    toRationalMap_toPartialMap]

end RationalMap.IsIsoOn

namespace PartialIso

variable (φ : X.PartialIso Y) [IsSeparated φ.toRationalMap.toPartialMap.hom]

/-- **Enlarging a representative.** If the map is an isomorphism on `U`, there is a unique
representative on the union of `U` and the original source. Its target is the union of the
image of `U` and the original target. -/
theorem existsUnique_partialIso_source_eq_sup (h : φ.toRationalMap.IsIsoOn U) :
    ∃! ψ : X.PartialIso Y, ψ.source = U ⊔ φ.source ∧
      ψ.target = h.hom.opensRange ⊔ φ.target ∧ ψ.toRationalMap = φ.toRationalMap := by
  have hsup := h.sup_of_dense φ.isIsoOn_source φ.dense_source
  have hd : Dense ((U ⊔ φ.source : X.Opens) : Set X) := φ.dense_source.mono le_sup_right
  refine ⟨hsup.partialIso hd, ⟨hsup.partialIso_source hd, ?_, hsup.toRationalMap_partialIso hd⟩, ?_⟩
  · rw [hsup.partialIso_target, hsup.opensRange_hom_sup, φ.opensRange_isIsoOn_source_hom]
  rintro ψ ⟨hs, -, he⟩
  exact eq_of_source_eq_of_toRationalMap_eq (hs.trans (hsup.partialIso_source hd).symm)
    (he.trans (hsup.toRationalMap_partialIso hd).symm)

/-- **Representatives and opens.** A birational map is an isomorphism on an open exactly
when the open lies in the source of a partial isomorphism representing the map. -/
theorem isIsoOn_iff_exists_partialIso :
    φ.toRationalMap.IsIsoOn U ↔
      ∃ ψ : X.PartialIso Y, U ≤ ψ.source ∧ ψ.toRationalMap = φ.toRationalMap := by
  constructor
  · intro h
    obtain ⟨ψ, ⟨hs, -, he⟩, -⟩ := φ.existsUnique_partialIso_source_eq_sup h
    exact ⟨ψ, le_sup_left.trans_eq hs.symm, he⟩
  · rintro ⟨ψ, hs, he⟩
    rw [← he]
    exact ψ.isIsoOn_source.mono hs

end PartialIso

end AlgebraicGeometry.Scheme
