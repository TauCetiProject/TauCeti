/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Op

/-!
# Invariance of limits and colimits under equivalence

For cones equivalent on the entire cone shape, one is a limit cone exactly when the other
is, even when their base diagrams differ (`SSet.slice.isLimit_iff_of_isEquivalence`). Of two
equivalent diagrams, one therefore admits a limit exactly when the other does
(`SSet.slice.exists_isLimit_iff_of_isEquivalence`). Reversal gives the corresponding assertions
for colimits (`SSet.coslice.isColimit_iff_of_isEquivalence`,
`SSet.coslice.exists_isColimit_iff_of_isEquivalence`).

## References

* J. Lurie, *Higher Topos Theory*, §4.2.4 and Corollary 5.1.2.3.
-/

public section

universe u

open CategoryTheory MonoidalClosed Simplicial

namespace SSet

variable {C K : SSet.{u}} [Quasicategory C]

namespace slice

variable {p q : K ⟶ C} {c : (slice p) _⦋0⦌} {d : (slice q) _⦋0⦌}

/-- One direction of `SSet.slice.isLimit_iff_of_isEquivalence`. -/
private lemma IsLimit.of_isEquivalence (hd : IsLimit q d)
    (e : Edge ((ihomObj₀Equiv _ C).symm (objEquiv c).val)
      ((ihomObj₀Equiv _ C).symm (objEquiv d).val)) (he : e.IsEquivalence) :
    IsLimit p c := by
  rw [isLimit_iff, isTerminalVertex_iff_last_vertex]
  intro n σ hσ
  -- Change the boundary by an equivalence so that its last vertex is the given limit cone.
  let v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundary.vertex n (Fin.last (n + 1))
  let j := join.map (yonedaEquiv.symm v) (𝟙 K)
  have := stdSimplex.isTerminalObj₀.mono_from (yonedaEquiv.symm v)
  have hv : (objEquiv c).val = j ≫ (homEquiv σ).val := by
    rw [← hσ, objEquiv_app_coe]
  obtain ⟨g, τ, hτ, hg⟩ := exists_comp_eq_of_isEquivalence j (homEquiv σ).val
    (e.ofEq (congrArg _ hv) rfl) ((Edge.isEquivalence_ofEq_iff _ _).2 he)
  have hg' : join.inr _ _ ≫ g = q := by
    rw [← (objEquiv d).property, ← hg]
    simp [j]
  -- Fill the changed boundary in the slice over the second diagram.
  obtain ⟨δ, hδ⟩ := (isTerminalVertex_iff_last_vertex _).1 ((isLimit_iff _).1 hd)
    (n := n) (homEquiv.symm ⟨g, hg'⟩) (by
      apply objEquiv.injective
      apply Subtype.ext
      rw [objEquiv_app_coe, Equiv.apply_symm_apply]
      exact hg)
  have hδ' : g = join.map ∂Δ[n + 1].ι (𝟙 K) ≫ (homEquiv δ).val := by
    have := congr((homEquiv $hδ).val)
    rwa [homEquiv_comp_coe, Equiv.apply_symm_apply] at this
  -- Lift the inverse equivalence to a filler with exactly the original boundary.
  obtain ⟨φ, -, -, hφ⟩ := exists_comp_eq_of_isEquivalence (join.map ∂Δ[n + 1].ι (𝟙 K))
    (homEquiv δ).val (hτ.invStruct.inv.ofEq (congrArg _ hδ') rfl)
    ((Edge.isEquivalence_ofEq_iff _ _).2 hτ.invStruct.invStructInv.isEquivalence)
  have hφ' : join.inr _ _ ≫ φ = p := by
    rw [← (homEquiv σ).property, ← hφ, ← Category.assoc, join.inr_map, Category.id_comp]
  refine ⟨homEquiv.symm ⟨φ, hφ'⟩, hom_ext ?_⟩
  rw [homEquiv_comp_coe, Equiv.apply_symm_apply]
  exact hφ.symm

/-- **Limit cones are invariant under equivalence.** The equivalence is in the functor
quasicategory on the entire cone shape, so the two base diagrams may differ. -/
theorem isLimit_iff_of_isEquivalence (e : Edge ((ihomObj₀Equiv _ C).symm (objEquiv c).val)
    ((ihomObj₀Equiv _ C).symm (objEquiv d).val)) (he : e.IsEquivalence) :
    IsLimit p c ↔ IsLimit q d :=
  ⟨fun hc ↦ hc.of_isEquivalence he.invStruct.inv he.invStruct.invStructInv.isEquivalence,
    fun hd ↦ hd.of_isEquivalence e he⟩

/-- One direction of `SSet.slice.exists_isLimit_iff_of_isEquivalence`. -/
private lemma exists_isLimit_of_isEquivalence (e : Edge ((ihomObj₀Equiv K C).symm p)
    ((ihomObj₀Equiv K C).symm q)) (he : e.IsEquivalence) (h : ∃ c, IsLimit p c) :
    ∃ d, IsLimit q d := by
  obtain ⟨c, hc⟩ := h
  -- Lift the equivalence of diagrams to an equivalence of cones.
  obtain ⟨g, τ, hτ, hg⟩ := exists_comp_eq_of_isEquivalence (join.inr Δ[0] K) (objEquiv c).val
    (e.ofEq (congrArg _ (objEquiv c).property.symm) rfl) ((Edge.isEquivalence_ofEq_iff _ _).2 he)
  let d : (slice q) _⦋0⦌ := objEquiv.symm ⟨g, hg⟩
  have hd : g = (objEquiv d).val := by simp [d]
  exact ⟨d, hc.of_isEquivalence (hτ.invStruct.inv.ofEq (congrArg _ hd) rfl)
    ((Edge.isEquivalence_ofEq_iff _ _).2 hτ.invStruct.invStructInv.isEquivalence)⟩

/-- **Existence of limits is invariant under equivalence of diagrams**: of two equivalent
diagrams, one admits a limit exactly when the other does. -/
theorem exists_isLimit_iff_of_isEquivalence (e : Edge ((ihomObj₀Equiv K C).symm p)
    ((ihomObj₀Equiv K C).symm q)) (he : e.IsEquivalence) :
    (∃ c, IsLimit p c) ↔ ∃ d, IsLimit q d :=
  ⟨exists_isLimit_of_isEquivalence e he, exists_isLimit_of_isEquivalence he.invStruct.inv
    he.invStruct.invStructInv.isEquivalence⟩

end slice

namespace coslice

variable {p q : K ⟶ C} {c : (coslice p) _⦋0⦌} {d : (coslice q) _⦋0⦌}

/-- **Colimit cocones are invariant under equivalence.** The equivalence is in the functor
quasicategory on the entire cocone shape, so the two base diagrams may differ. -/
theorem isColimit_iff_of_isEquivalence (e : Edge ((ihomObj₀Equiv _ C).symm (objEquiv c).val)
    ((ihomObj₀Equiv _ C).symm (objEquiv d).val)) (he : e.IsEquivalence) :
    IsColimit p c ↔ IsColimit q d := by
  rw [isColimit_iff_isLimit_op, isColimit_iff_isLimit_op]
  let j := join.map (stdSimplex.opIso ⦋0⦌).inv (𝟙 K.op) ≫ (join.opIso K Δ[0]).inv
  let a := (ihomOpIso (join K Δ[0]) C).hom ≫ (pre j).app C.op
  have hv {r : K ⟶ C} (b : (coslice r) _⦋0⦌) :
      a.app _ (opObjEquiv.symm ((ihomObj₀Equiv _ C).symm (objEquiv b).val)) =
        (ihomObj₀Equiv _ C.op).symm (slice.objEquiv
          ((slice (opFunctor.map r)).opObjEquiv ((opSliceIso r).hom.app _ b))).val := by
    unfold a j
    rw [NatTrans.comp_app_apply, ihomOpIso_hom_app_ihomObj₀Equiv_symm,
      pre_app_app_ihomObj₀Equiv_symm, objEquiv_opSliceIso_hom_app_coe, Category.assoc]
  exact (slice.isLimit_iff_of_isEquivalence (((Edge.opEquiv e).map a).ofEq (hv d) (hv c))
    ((Edge.isEquivalence_ofEq_iff _ _).2 (((Edge.isEquivalence_opEquiv_iff e).2 he).map a))).symm

/-- **Existence of colimits is invariant under equivalence of diagrams**: of two equivalent
diagrams, one admits a colimit exactly when the other does. -/
theorem exists_isColimit_iff_of_isEquivalence (e : Edge ((ihomObj₀Equiv K C).symm p)
    ((ihomObj₀Equiv K C).symm q)) (he : e.IsEquivalence) :
    (∃ c, IsColimit p c) ↔ ∃ d, IsColimit q d := by
  rw [exists_isColimit_iff_exists_isLimit_op, exists_isColimit_iff_exists_isLimit_op]
  have hτ := ((Edge.isEquivalence_opEquiv_iff e).2 he).map (ihomOpIso K C).hom
  exact (slice.exists_isLimit_iff_of_isEquivalence (Edge.ofEq _
    (ihomOpIso_hom_app_ihomObj₀Equiv_symm q) (ihomOpIso_hom_app_ihomObj₀Equiv_symm p))
    ((Edge.isEquivalence_ofEq_iff _ _).2 hτ)).symm

end coslice

end SSet
