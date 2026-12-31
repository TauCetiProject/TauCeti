/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.Embedding.Extend

/-!
# Descending a map between extended complexes

Let `e : c.Embedding c'` be an embedding of complex shapes, such as `n ↦ -n` from the chain
complexes indexed by `ℕ` to the cochain complexes indexed by `ℤ`. Extension by zero along `e` is
fully faithful. So if a complex `A` of shape `c'` is identified with the extension of a complex `K`
of shape `c`, a map from `A` to the extension of `L` is the extension of a unique map `K ⟶ L`
(`HomologicalComplex.homOfExtendIso`), which is a quasi-isomorphism when the given map is
(`HomologicalComplex.quasiIso_homOfExtendIso`). This turns a map constructed between cochain
complexes indexed by `ℤ` into one between chain complexes indexed by `ℕ`.

## Main definitions

* `HomologicalComplex.homOfExtendIso`: the map `K ⟶ L` given by an isomorphism `A ≅ K.extend e` and
  a map `A ⟶ L.extend e`.

## Main results

* `HomologicalComplex.extendMap_homOfExtendIso`: its extension.
* `HomologicalComplex.eq_homOfExtendIso_iff`: it is the unique map with this extension.
* `HomologicalComplex.extendXIso_hom_comp_homOfExtendIso_f`: its components.
* `HomologicalComplex.quasiIso_homOfExtendIso`: it is a quasi-isomorphism when the given map is.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C : Type*} [Category* C] [HasZeroObject C] [HasZeroMorphisms C]
  {e : c.Embedding c'} {A : HomologicalComplex C c'} {K L : HomologicalComplex C c}
  (I : A ≅ K.extend e) (φ : A ⟶ L.extend e)

/-- The map `K ⟶ L` given by a map `φ` to the extension of `L`, read through an identification `I`
of the source of `φ` with the extension of `K`. -/
def homOfExtendIso : K ⟶ L :=
  (e.extendFunctor C).preimage (I.inv ≫ φ)

/-- The extension of `homOfExtendIso I φ` is `φ`, read through the identification `I`. -/
@[simp]
theorem extendMap_homOfExtendIso : extendMap (homOfExtendIso I φ) e = I.inv ≫ φ :=
  (e.extendFunctor C).map_preimage _

/-- **The universal property of `homOfExtendIso I φ`**: it is the unique map `K ⟶ L` whose
extension is `φ`, read through the identification `I`. -/
theorem eq_homOfExtendIso_iff {ψ : K ⟶ L} :
    ψ = homOfExtendIso I φ ↔ extendMap ψ e = I.inv ≫ φ :=
  ⟨fun h ↦ h ▸ extendMap_homOfExtendIso I φ, fun h ↦
    (e.extendFunctor C).map_injective (h.trans (extendMap_homOfExtendIso I φ).symm)⟩

/-- In a degree in the image of `e.f`, the component of `homOfExtendIso I φ` is that of `φ`, read
through the identifications of the extended complexes with the original ones. -/
@[reassoc, elementwise]
theorem extendXIso_hom_comp_homOfExtendIso_f {i : ι} {i' : ι'} (hi : e.f i = i') :
    I.hom.f i' ≫ (K.extendXIso e hi).hom ≫ (homOfExtendIso I φ).f i =
      φ.f i' ≫ (L.extendXIso e hi).hom := by
  rw [← extendMap_f_comp_extendXIso_hom, extendMap_homOfExtendIso, ← comp_f_assoc,
    Iso.hom_inv_id_assoc]

/-- The map `homOfExtendIso I φ` is a quasi-isomorphism when `φ` is. -/
theorem quasiIso_homOfExtendIso [∀ i, K.HasHomology i] [∀ i, L.HasHomology i]
    [∀ i, A.HasHomology i] [QuasiIso φ] : QuasiIso (homOfExtendIso I φ) := by
  rw [← quasiIso_extendMap_iff _ e, extendMap_homOfExtendIso]
  infer_instance

end HomologicalComplex
