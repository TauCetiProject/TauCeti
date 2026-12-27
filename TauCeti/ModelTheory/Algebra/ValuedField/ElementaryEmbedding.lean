/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Algebra.ValuedField.Embedding
public import TauCeti.ModelTheory.Algebra.ValuedField.ResidueField
public import TauCeti.ModelTheory.Algebra.ValuedField.ValueGroup
public import TauCeti.RingTheory.Valuation.ValuationSubring.ValueGroupMap
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Elementary embeddings of valued fields on residue fields and value groups

An embedding `e` of valued fields induces an embedding of residue fields and an embedding of value
groups. If `e` is elementary in the language `valLang` of valued fields, then the first is
elementary in the language of rings and the second in the language of ordered groups. This follows
from the interpretations of the residue field and of the value group in the valued field: a formula
about residues or values of elements of `K` is a formula about the elements themselves, which `e`
preserves.

## Main definitions

* `FirstOrder.Language.ElementaryEmbedding.residueField`: the elementary embedding of residue
  fields induced by an elementary embedding of valued fields.
* `FirstOrder.Language.ElementaryEmbedding.valueGroup`: the elementary embedding of value groups
  induced by an elementary embedding of valued fields.

## References

* L. van den Dries, *Lectures on the model theory of valued fields*, in *Model Theory in Algebra,
  Analysis and Arithmetic*, Lecture Notes in Math. 2111, Springer, 2014.
-/

public section

open FirstOrder FirstOrder.Language IsLocalRing TauCeti

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing orderedGroupStructure

namespace FirstOrder.Language.ElementaryEmbedding

variable {K L : Type*} [Field K] [Field L] {V : ValuationSubring K} {W : ValuationSubring L}
  (e : @ElementaryEmbedding valLang K L V.valStructure W.valStructure)

/-- An elementary embedding of valued fields preserves and reflects membership in the valuation
ring. -/
@[simp]
theorem apply_mem_iff (x : K) : e x ∈ W ↔ x ∈ V :=
  V.embedding_mem_iff W (@toEmbedding valLang K L V.valStructure W.valStructure e) x

/-- The homomorphism of fields underlying an elementary embedding of valued fields. -/
private def valRingHom : K →+* L :=
  (V.valEmbeddingEquiv W (@toEmbedding valLang K L V.valStructure W.valStructure e)).val

private theorem valRingHom_apply (x : K) : valRingHom e x = e x :=
  V.valEmbeddingEquiv_apply_val_apply W _ x

private theorem comap_valRingHom : W.comap (valRingHom e) = V :=
  V.comap_valEmbeddingEquiv W _

/-- The inclusion of valuation rings induced by an elementary embedding of valued fields. -/
private def restrictVal : V →+* W :=
  (valRingHom e).restrict V W fun _ hx ↦ ValuationSubring.mem_comap.mp ((comap_valRingHom e).ge hx)

private theorem coe_restrictVal (x : V) : (restrictVal e x : L) = e x :=
  (RingHom.coe_restrict_apply ..).trans (valRingHom_apply e x)

private instance isLocalHom_restrictVal : IsLocalHom (restrictVal e) :=
  W.isLocalHom_restrict (valRingHom e) (comap_valRingHom e).symm

/-- The map of residue fields induced by an elementary embedding `e` of valued fields is an
elementary embedding in the language of rings. It sends the residue of `x` to the residue of `e x`
(`FirstOrder.Language.ElementaryEmbedding.residueField_residue`). -/
noncomputable def residueField : ResidueField V ↪ₑ[Language.ring] ResidueField W where
  toFun := ResidueField.map (restrictVal e)
  map_formula' n φ x := by
    obtain ⟨y, rfl⟩ := residue_surjective.comp_left x
    have h₁ : ResidueField.map (restrictVal e) ∘ residue V ∘ y =
        residue W ∘ restrictVal e ∘ y := by
      ext i
      exact ResidueField.map_residue _ _
    have h₂ : Subtype.val ∘ restrictVal e ∘ y = e ∘ Subtype.val ∘ y := by
      ext i
      exact coe_restrictVal e _
    rw [h₁, ← Formula.realize_toResidue, ← Formula.realize_toResidue, h₂]
    exact @map_formula valLang K L V.valStructure W.valStructure e _ _ _

/-- The elementary embedding of residue fields induced by `e` sends the residue of `x` to the
residue of `e x`. -/
@[simp]
theorem residueField_residue (x : V) :
    residueField e (residue V x) =
      residue W ⟨e x, (apply_mem_iff e x).mpr x.property⟩ :=
  (ResidueField.map_residue (restrictVal e) x).trans
    (congrArg (residue W) (Subtype.ext (coe_restrictVal e x)))

/-- The map of value groups induced by an elementary embedding `e` of valued fields is an elementary
embedding in the language of ordered groups. It sends the value of `x` to the value of `e x`
(`FirstOrder.Language.ElementaryEmbedding.valueGroup_valuation`). -/
noncomputable def valueGroup : V.ValueGroupˣ ↪ₑ[orderedGroup] W.ValueGroupˣ where
  toFun := Units.map (V.mapValueGroup W (valRingHom e) (comap_valRingHom e).ge :
    V.ValueGroup →* W.ValueGroup)
  map_formula' n φ γ := by
    obtain ⟨x, rfl⟩ := V.unitsMap_valuation_surjective.comp_left γ
    have h₁ : Units.map (V.mapValueGroup W (valRingHom e) (comap_valRingHom e).ge :
          V.ValueGroup →* W.ValueGroup) ∘ Units.map (V.valuation : K →* V.ValueGroup) ∘ x =
        Units.map (W.valuation : L →* W.ValueGroup) ∘
          Units.map (valRingHom e : K →* L) ∘ x := by
      ext i
      simp
    have h₂ : Units.val ∘ Units.map (valRingHom e : K →* L) ∘ x = e ∘ Units.val ∘ x := by
      ext i
      simp [valRingHom_apply]
    rw [h₁, ← Formula.realize_toValueGroup, ← Formula.realize_toValueGroup, h₂]
    exact @map_formula valLang K L V.valStructure W.valStructure e _ _ _

/-- The elementary embedding of value groups induced by `e` sends the value of `x` to the value of
`e x`. -/
@[simp]
theorem valueGroup_valuation (x : Kˣ) :
    (valueGroup e (Units.map (V.valuation : K →* V.ValueGroup) x) : W.ValueGroup) =
      W.valuation (e x) :=
  (V.mapValueGroup_valuation W _ _ (x : K)).trans (congrArg W.valuation (valRingHom_apply e x))

end FirstOrder.Language.ElementaryEmbedding
