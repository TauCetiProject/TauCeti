/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Acyclic

import TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Basic
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.Algebra.Category.ModuleCat.Telescope
import TauCeti.Algebra.Category.ModuleCat.Tower.Basic

/-!
# Sequential unions and limits of curved right modules

Let `Q` be an isomorphism-closed triangulated subcategory of the homotopy category of curved right
modules which contains the totalizations of short exact sequences. This file shows that `Q` passes
from the stages of a sequence of curved modules to its union or limit, as soon as it is closed
under countable coproducts or products:

* if `M` is the union of an increasing sequence `X₀ ⟶ X₁ ⟶ ⋯` of curved submodules, the telescope
  `0 ⟶ ⨁ₖ Xₖ ⟶ ⨁ₖ Xₖ ⟶ M ⟶ 0` (`CategoryTheory.Functor.telescopeShortComplex`) is short exact;
* if `M` is, degree by degree, the limit of a tower `⋯ ⟶ X₁ ⟶ X₀` with surjective transitions,
  the Milnor sequence `0 ⟶ M ⟶ ∏ₖ Xₖ ⟶ ∏ₖ Xₖ ⟶ 0` is short exact.

These apply to the coacyclic and to the contraacyclic modules respectively, and replace convergence
arguments for the homology of a filtered complex, which are not available for curved modules.

## Main results

* `TauCeti.CurvedDGRightModuleCat.prop_of_sequentialColimit`: passage to the union of a sequence.
* `TauCeti.CurvedDGRightModuleCat.prop_of_sequentialLimit`: passage to the limit of a tower with
  surjective transitions.

## References

* J. Milnor, *On axiomatic homology theory*, Pacific J. Math. **12** (1962), 337–341.
* L. Positselski, *Two kinds of derived categories, Koszul duality, and comodule-contramodule
  correspondence*, Mem. Amer. Math. Soc. **212** (2011), no. 996, Section 3.
-/

public section

open CategoryTheory CategoryTheory.Limits DirectSum

namespace TauCeti.CurvedDGRightModuleCat

universe u

-- The closed and homotopy categories keep the original curved module objects.
attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w} {X : ℕ → CurvedDGRightModuleCat.{u, u, u} h}
  {M : CurvedDGRightModuleCat.{u, u, u} h}

/-! ### Unions of sequences -/

section Colimit

variable {t : ∀ k, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (X k) ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (X (k + 1))}
  {i : ∀ k, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (X k) ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M}

/-- **Passage to the union of a sequence.** Let `Q` be an isomorphism-closed triangulated
subcategory of the curved homotopy category which contains the totalizations of short exact
sequences and is closed under countable coproducts. If a curved module `M` is the union of an
increasing sequence of curved submodules in `Q`, then `M` is in `Q`. -/
theorem prop_of_sequentialColimit
    (Q : ObjectProperty (DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)))
    [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    [Q.IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ))] (hQ : totalizations R h ≤ Q)
    (hti : ∀ k, t k ≫ i (k + 1) = i k) (hinj : ∀ k, Function.Injective (closedHom (i k)))
    (hsurj : ∀ x : M, ∃ k y, closedHom (i k) y = x)
    (hX : ∀ k, Q (DGHomotopyCategory.of R (X k))) : Q (DGHomotopyCategory.of R M) := by
  let D := Functor.ofSequence t
  let c : Cocone D := ⟨ForgetEnrichment.of _ M, NatTrans.ofSequence i fun k ↦ by
    rw [Functor.ofSequence_map_homOfLE_succ, hti]
    exact (Category.comp_id _).symm⟩
  -- The functor `E` to right modules is right exact and preserves countable coproducts, so it
  -- preserves sequential colimits; as it reflects isomorphisms, it reflects them too.
  let E : ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (CurvedDGRightModuleCat.{u, u, u} h) ⥤
    ModuleCat.{u} Aᵐᵒᵖ := forgetDifferential ⋙ GradedModuleCat.toModuleCat
  have := hasCoproducts_shrink.{0, u} (C := ForgetEnrichment (CochainComplex (ModuleCat R) ℤ)
    (CurvedDGRightModuleCat.{u, u, u} h))
  have (J : Type) : PreservesColimitsOfShape (Discrete J) E := by
    have := preservesColimitsOfShape_of_equiv
      (Discrete.equivalence (Equiv.ulift.{u} : ULift.{u} J ≃ J)) (forgetDifferential (h := h))
    have : PreservesColimitsOfShape (Discrete J) (GradedModuleCat.toModuleCat.{u}
        (𝒜 := (InternalGrading.ofDecomposition 𝒜).opposite.piece)) :=
      ⟨fun {K} ↦ preservesColimit_of_iso_diagram _ (Discrete.natIsoFunctor (F := K)).symm⟩
    infer_instance
  have : HasColimitsOfSize.{0, 0} (ForgetEnrichment (CochainComplex (ModuleCat R) ℤ)
    (CurvedDGRightModuleCat.{u, u, u} h)) := has_colimits_of_hasCoequalizers_and_coproducts
  have : PreservesColimitsOfShape ℕ E := preservesColimit_of_preservesCoequalizers_and_coproduct _
  have : ReflectsColimit D E := reflectsColimit_of_reflectsIsomorphisms _ _
  -- So `M` is the colimit of the sequence, as its underlying module is a union of submodules.
  have hc : IsColimit c := isColimitOfReflects E <|
    TauCeti.ModuleCat.isColimitOfJointlySurjectiveOfMapEqZero _ hsurj fun k x hx ↦ by
      obtain rfl : x = 0 := hinj k (hx.trans (map_zero _).symm)
      exact ⟨k, le_rfl, map_zero _⟩
  have hS : (D.telescopeShortComplex c).ShortExact :=
    ShortExact.reflects_shortExact_of_faithful E (D.shortExact_map_telescopeShortComplex hc E)
  have hT : Q ((dgClosedToHomotopy R).obj (∐ D.obj)) :=
    Q.prop_of_isColimit (isColimitOfPreserves (dgClosedToHomotopy R) <|
      Cofan.isColimitEquivOfEquiv (Equiv.ulift : ULift.{u} ℕ ≃ ℕ) _ (coproductIsCoproduct D.obj))
      fun k ↦ hX k.as.down
  have hM := prop_X₃_of_shortExact Q hQ hS (by rwa [D.telescopeShortComplex_X₁ c])
    (by rwa [D.telescopeShortComplex_X₂ c])
  rwa [D.telescopeShortComplex_X₃ c] at hM

end Colimit

/-! ### Limits of towers -/

section Limit

variable (t : ∀ k, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (X (k + 1)) ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (X k))
  (q : ∀ k, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (X k))

variable (X) in
/-- The product `∏ₖ Xₖ`, indexed in the universe of the modules. -/
private noncomputable abbrev milnorObj : CurvedDGRightModuleCat.{u, u, u} h :=
  product fun k : ULift.{u} ℕ ↦ X k.down

/-- Coordinate evaluation `∏ₖ Xₖ → Xₖ`, typed on the carrier of the curved module `Xₖ`. -/
private noncomputable def milnorEval (k : ℕ) (x : milnorObj X) : X k :=
  x.val ⟨k⟩

private theorem milnorEval_ext {x y : milnorObj X} (hxy : ∀ k, milnorEval k x = milnorEval k y) :
    x = y :=
  Subtype.ext (funext fun k ↦ hxy k.down)

private theorem milnorEval_mem {p : ℤ} {x : milnorObj X} (hx : x ∈ (milnorObj X).grading p)
    (k : ℕ) : milnorEval k x ∈ (X k).grading p :=
  (mem_product_grading_iff _ p x).1 hx ⟨k⟩

private theorem milnorEval_zero (k : ℕ) : milnorEval k (0 : milnorObj X) = 0 :=
  rfl

/-- The map `M ⟶ ∏ₖ Xₖ` with components `q`. -/
private noncomputable def milnorLift :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (milnorObj X) :=
  closedProductLift (fun k : ULift.{u} ℕ ↦ X k.down) fun k ↦ q k.down

/-- The difference map `(xₖ) ↦ (xₖ - tₖ xₖ₊₁)` of the Milnor sequence. -/
private noncomputable def milnorDiff :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (milnorObj X) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (milnorObj X) :=
  closedProductLift (fun k : ULift.{u} ℕ ↦ X k.down) fun k ↦
    closedProductπ (fun k : ULift.{u} ℕ ↦ X k.down) k -
      closedProductπ (fun k : ULift.{u} ℕ ↦ X k.down) ⟨k.down + 1⟩ ≫ t k.down

private theorem milnorEval_milnorLift (x : M) (k : ℕ) :
    milnorEval k (closedHom (milnorLift q) x) = closedHom (q k) x := by
  rw [milnorEval, milnorLift, closedHom_closedProductLift_apply]

private theorem milnorEval_milnorDiff (x : milnorObj X) (k : ℕ) :
    milnorEval k (closedHom (milnorDiff t) x) =
      milnorEval k x - closedHom (t k) (milnorEval (k + 1) x) := by
  simp [milnorEval, milnorDiff]

/-- The tower of `R`-modules formed by the pieces of degree `p` of the `Xₖ`. -/
private noncomputable def pieceTower (p : ℤ) : ModuleTower.{u} R :=
  Functor.ofOpSequence (X := fun k ↦ ModuleCat.of R ((X k).grading p))
    fun k ↦ ModuleCat.ofHom ((isHomogeneous_closedHom (t k)).restrict p)

private theorem coe_pieceTower_transition_apply (p : ℤ) (k : ℕ)
    (x : (pieceTower t p).obj (Opposite.op (k + 1))) :
    ((pieceTower t p).transition k x).val = closedHom (t k) x.val := by
  simp only [pieceTower, ModuleTower.transition_def, Functor.ofOpSequence_map_homOfLE_succ]
  -- `ModuleCat.hom_ofHom` does not fire under `simp` because the carrier is `ModuleCat.of R _`.
  exact (isHomogeneous_closedHom (t k)).coe_restrict_apply p x

/-- The shift map of `pieceTower` is the difference map in the modules `Xₖ`. -/
private theorem coe_shift_pieceTower_apply (p : ℤ) (x : (pieceTower t p).Product) (k : ℕ) :
    ((pieceTower t p).shift x k).val = (x k).val - closedHom (t k) (x (k + 1)).val := by
  rw [ModuleTower.shift_apply, ← coe_pieceTower_transition_apply]
  exact Submodule.coe_sub ((X k).grading p) (x k) _

variable {t q}

private theorem milnorDiff_surjective (ht : ∀ k, Function.Surjective (closedHom (t k))) :
    Function.Surjective (closedHom (milnorDiff t)) := by
  intro (b : milnorObj X)
  rw [← LinearMap.mem_range]
  induction b using DirectSum.Decomposition.inductionOn (milnorObj X).grading with
  | zero => exact Submodule.zero_mem _
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | @homogeneous p b =>
    -- In degree `p` the difference map is the shift map of the tower of pieces of degree `p`.
    have htp (k : ℕ) : Function.Surjective ((pieceTower t p).transition k) := fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := exists_mem_grading_closedHom_eq (ht k) y.property
      exact ⟨⟨x, hx⟩, Subtype.ext ((coe_pieceTower_transition_apply t p k _).trans hxy)⟩
    obtain ⟨x, hx⟩ := (pieceTower t p).shift_surjective htp fun k ↦
      ⟨milnorEval k b.val, milnorEval_mem b.property k⟩
    let a : milnorObj X := ⟨fun k ↦ (x k.down).val,
      InternalGrading.productPiece_le_productCarrier _ p
        ((InternalGrading.mem_productPiece_iff _ p _).mpr fun k ↦ by
          simpa only [toGradedModuleCat_piece] using (x k.down).property)⟩
    have ha (k : ℕ) : milnorEval k a = (x k).val := rfl
    exact ⟨a, milnorEval_ext fun k ↦ by
      rw [milnorEval_milnorDiff, ha, ha, ← coe_shift_pieceTower_apply, hx]⟩

/-- The Milnor sequence of a tower with surjective transitions, whose limit in each degree is `M`,
is short exact. -/
private theorem milnor_shortExact (hqt : ∀ k, q (k + 1) ≫ t k = q k)
    (ht : ∀ k, Function.Surjective (closedHom (t k)))
    (hinj : ∀ x : M, (∀ k, closedHom (q k) x = 0) → x = 0)
    (hlift : ∀ (p : ℤ) (x : ∀ k, X k), (∀ k, x k ∈ (X k).grading p) →
      (∀ k, closedHom (t k) (x (k + 1)) = x k) → ∃ y : M, ∀ k, closedHom (q k) y = x k) :
    ∃ hz : milnorLift q ≫ milnorDiff t = 0,
      (ShortComplex.mk (milnorLift q) (milnorDiff t) hz).ShortExact := by
  have hz : milnorLift q ≫ milnorDiff t = 0 := closedProduct_hom_ext _ fun k ↦ by
    simp only [milnorLift, milnorDiff, Category.assoc, closedProductLift_π, Preadditive.comp_sub,
      closedProductLift_π_assoc, hqt, sub_self, Limits.zero_comp]
  refine ⟨hz, shortExact_iff.2 ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ hinj x fun k ↦ ?_,
    milnorDiff_surjective ht,
    fun (x : milnorObj X) ↦ ⟨fun (hx : closedHom (milnorDiff t) x = 0) ↦ ?_, ?_⟩⟩⟩
  · exact (milnorEval_milnorLift q x k).symm.trans ((congrArg (milnorEval k) hx).trans
      (milnorEval_zero k))
  · -- The kernel is homogeneous, so it suffices to lift its homogeneous elements.
    classical
    rw [← sum_support_decompose (milnorObj X).grading x]
    refine Submodule.sum_mem (LinearMap.range (closedHom (milnorLift q))) fun p _ ↦ ?_
    obtain ⟨y, hy⟩ : ∃ y : milnorObj X, (decompose (milnorObj X).grading x p : milnorObj X) = y :=
      ⟨_, rfl⟩
    have hyp : y ∈ (milnorObj X).grading p := hy ▸ SetLike.coe_mem _
    rw [hy]
    have hy0 : closedHom (milnorDiff t) y = 0 := by
      rw [← hy, closedHom_decompose, hx]
      simp
    obtain ⟨z, hz⟩ := hlift p (fun k ↦ milnorEval k y) (milnorEval_mem hyp) fun k ↦ by
      have := milnorEval_milnorDiff t y k
      rw [hy0, milnorEval_zero] at this
      exact (sub_eq_zero.1 this.symm).symm
    exact ⟨z, milnorEval_ext fun k ↦ (milnorEval_milnorLift q z k).trans (hz k)⟩
  · rintro ⟨y, rfl⟩
    exact closedHom_apply_eq_zero_of_comp_eq_zero hz y

/-- **Passage to the limit of a tower.** Let `Q` be an isomorphism-closed triangulated
subcategory of the curved homotopy category which contains the totalizations of short exact
sequences and is closed under countable products. If a curved module `M` is in each degree the
limit of a tower of curved modules in `Q` with surjective transitions, then `M` is in `Q`. -/
theorem prop_of_sequentialLimit
    (Q : ObjectProperty (DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h)))
    [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    [Q.IsClosedUnderLimitsOfShape (Discrete (ULift.{u} ℕ))] (hQ : totalizations R h ≤ Q)
    (hqt : ∀ k, q (k + 1) ≫ t k = q k) (ht : ∀ k, Function.Surjective (closedHom (t k)))
    (hinj : ∀ x : M, (∀ k, closedHom (q k) x = 0) → x = 0)
    (hlift : ∀ (p : ℤ) (x : ∀ k, X k), (∀ k, x k ∈ (X k).grading p) →
      (∀ k, closedHom (t k) (x (k + 1)) = x k) → ∃ y : M, ∀ k, closedHom (q k) y = x k)
    (hX : ∀ k, Q (DGHomotopyCategory.of R (X k))) : Q (DGHomotopyCategory.of R M) := by
  have hP : Q (DGHomotopyCategory.of R (milnorObj X)) :=
    Q.prop_of_isLimit (homotopyProductFanIsLimit fun k : ULift.{u} ℕ ↦ X k.down)
      fun ⟨k⟩ ↦ hX k.down
  obtain ⟨_, hS⟩ := milnor_shortExact hqt ht hinj hlift
  exact prop_X₁_of_shortExact Q hQ hS hP hP

end Limit

end TauCeti.CurvedDGRightModuleCat
