/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LineBundle
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Place.Hom
import TauCeti.AlgebraicGeometry.ValuativeCriterion
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
import TauCeti.FieldTheory.FunctionField.Automorphism.PointDifference

/-!
# Automorphisms with constant point displacement

Let `σ` be a `k`-automorphism of a regular proper curve over a field `k` of genus
`g ≥ 2`. If the line-bundle class of the displacement `σP - P` takes the same value at
`2g + 3` rational closed points `P` as at some closed point `P₀`, then `σ` is the identity.
Over an algebraically closed field, it suffices that this class is the same at all closed
points. Over a general field there may be too few rational points to apply the finite-set
criterion.

For the Abel–Jacobi map `φ` based at `P₀`, the condition is
`φ(σP) = φ(σP₀) + φ(P)`. This is the pointwise conclusion supplied by rigidity for
an algebraic family of automorphisms through the identity. The criterion here converts it
into equality of scheme morphisms. Genus one is excluded because translations satisfy
the same displacement condition.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, §2, proof of the Theorem, p. 4.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

namespace CategoryTheory.Iso

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X] [IsNoetherian X] [IsProper (X ↘ Spec (.of k))]
  [hX : Fact (∀ x : X, Order.coheight x ≤ 1)]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

/-- An automorphism of a regular proper curve of genus at least two is the identity if
its displacement class is constant at `2g + 3` rational closed points. The reference
point `P₀` need not belong to the testing set or be rational. -/
theorem hom_eq_id_of_forall_toLineBundleClass_pointDifference_eq
    (σ : X ≅ X) [σ.hom.IsOver (Spec (.of k))]
    (hg : 2 ≤ TauCeti.genus k X.functionField) (P₀ : CodimensionOnePoint X)
    (S : Finset (CodimensionOnePoint X))
    (hS : ∀ P ∈ S, (X ↘ Spec (.of k)).residueDegree P = 1 ∧
      SchemeWeilDivisor.toLineBundleClass hX.out
          (WeilDivisor.pointDifference (CodimensionOnePoint.isoCongr σ P) P) =
        SchemeWeilDivisor.toLineBundleClass hX.out
          (WeilDivisor.pointDifference (CodimensionOnePoint.isoCongr σ P₀) P₀))
    (hcard : 2 * TauCeti.genus k X.functionField + 3 ≤ S.card) : σ.hom = 𝟙 X := by
  classical
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have hex := UniversallyClosed.valuativeCriterion_existence (X ↘ Spec (.of k))
  have hdim := hX.out
  have hF := isFunctionField_functionField_of_forall_coheight_le_one_of_coheight_eq_one
    k hdim P₀.property
  let e := CodimensionOnePoint.equivPlace (k := k) hex hdim
  let τ := (σ.hom.functionFieldAlgEquiv k).symm
  have he (P : CodimensionOnePoint X) : e (CodimensionOnePoint.isoCongr σ P) = τ • e P := by
    have hlocal : IsDiscreteValuationRing
        (X.presheaf.stalk (CodimensionOnePoint.isoCongr σ P : X)) := inferInstance
    have : IsDiscreteValuationRing (X.presheaf.stalk (σ.hom P)) :=
      Eq.mp (congrArg (fun p : X ↦ IsDiscreteValuationRing (X.presheaf.stalk p))
        (CodimensionOnePoint.coe_isoCongr_apply σ P)) hlocal
    simpa only [e, τ, CodimensionOnePoint.equivPlace_apply,
      CodimensionOnePoint.coe_isoCongr_apply,
      TauCeti.Place.smul_eq_map_self] using σ.hom.toPlace_eq_map_functionFieldAlgEquiv P
  have hτ : τ = 1 := by
    apply TauCeti.eq_one_of_forall_divisorClass_pointDifference_smul_eq hF hg
      (P₀ := e P₀) (S := S.map e.toEmbedding) ?_ (by simpa using hcard)
    intro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_map.mp hQ
    refine ⟨?_, ?_⟩
    · simp only [Equiv.coe_toEmbedding]
      dsimp only [e]
      rw [CodimensionOnePoint.equivPlace_apply, X.toPlace_degree_eq_residueDegree,
        (hS P hP).1]
    · have hlin := (SchemeWeilDivisor.toLineBundleClass_eq_iff hdim).mp (hS P hP).2
      rw [(TauCeti.Place.orderSystem hF).divisorClass_eq_iff]
      have hlin' :=
        (SchemeWeilDivisor.linearlyEquivalent_equivFunctionFieldDivisor_iff hex hdim hF).2 hlin
      simpa only [WeilDivisor.pointDifference, map_sub,
        SchemeWeilDivisor.equivFunctionFieldDivisor_ofPoint,
        ← CodimensionOnePoint.equivPlace_apply hex hdim, ← he P, ← he P₀,
        Equiv.coe_toEmbedding] using hlin'
  have hmap : σ.hom.functionFieldMap = (𝟙 X : X ⟶ X).functionFieldMap := by
    ext a
    have ha := congrArg (fun t : X.functionField ≃ₐ[k] X.functionField ↦ t⁻¹ a) hτ
    simpa [τ, ← AlgEquiv.aut_inv] using ha
  exact Scheme.Hom.ext_of_functionFieldMap_eq (⊤_ Scheme) hmap

/-- Over algebraically closed constants, an automorphism of a regular proper curve of
genus at least two is the identity if all closed points have the same displacement
class. This is the line-bundle form of the Abel–Jacobi translation criterion. -/
theorem hom_eq_id_of_forall_toLineBundleClass_pointDifference_eq_of_isAlgClosed
    [IsAlgClosed k] (σ : X ≅ X) [σ.hom.IsOver (Spec (.of k))]
    (hg : 2 ≤ TauCeti.genus k X.functionField) (P₀ : CodimensionOnePoint X)
    (h : ∀ P : CodimensionOnePoint X,
      SchemeWeilDivisor.toLineBundleClass hX.out
          (WeilDivisor.pointDifference (CodimensionOnePoint.isoCongr σ P) P) =
        SchemeWeilDivisor.toLineBundleClass hX.out
          (WeilDivisor.pointDifference (CodimensionOnePoint.isoCongr σ P₀) P₀)) :
    σ.hom = 𝟙 X := by
  classical
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have hex := UniversallyClosed.valuativeCriterion_existence (X ↘ Spec (.of k))
  have hF := isFunctionField_functionField_of_forall_coheight_le_one_of_coheight_eq_one
    k hX.out P₀.property
  let e := CodimensionOnePoint.equivPlace (k := k) hex hX.out
  obtain ⟨S, hS, hcard⟩ := (TauCeti.Place.infinite_setOf_degree_eq_one hF).exists_subset_card_eq
    (2 * TauCeti.genus k X.functionField + 3)
  apply σ.hom_eq_id_of_forall_toLineBundleClass_pointDifference_eq hg P₀
    (S.map e.symm.toEmbedding) ?_ (by simpa using hcard.ge)
  intro P hP
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp hP
  refine ⟨?_, h _⟩
  have hd := congrArg TauCeti.Place.degree (e.apply_symm_apply Q)
  simp only [e, CodimensionOnePoint.equivPlace_apply,
    X.toPlace_degree_eq_residueDegree] at hd
  exact hd.trans (hS hQ)

end CategoryTheory.Iso
