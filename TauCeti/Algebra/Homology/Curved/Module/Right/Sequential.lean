/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Acyclic

import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Sequential unions and limits of curved right modules

Let `Q` be an isomorphism-closed triangulated subcategory of the homotopy category of curved right
modules which contains the totalizations of short exact sequences. This file shows that `Q` passes
from the stages of a sequence of curved modules to its union or limit, as soon as it is closed
under countable coproducts or products:

* if `M` is the union of an increasing sequence `X₀ ⟶ X₁ ⟶ ⋯` of curved submodules, the telescope
  `0 ⟶ ⨁ₖ Xₖ ⟶ ⨁ₖ Xₖ ⟶ M ⟶ 0` is short exact;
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

variable (t : ∀ k, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (X k) ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (X (k + 1)))
  (i : ∀ k, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (X k) ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M)

variable (X) in
/-- The direct sum `⨁ₖ Xₖ`, indexed in the universe of the modules. -/
private noncomputable abbrev telescopeObj : CurvedDGRightModuleCat.{u, u, u} h :=
  directSum fun k : ULift.{u} ℕ ↦ X k.down

variable (X) in
/-- The `k`-th summand inclusion `Xₖ →ₗ[Aᵐᵒᵖ] ⨁ₖ Xₖ`. -/
private noncomputable abbrev telescopeLof (k : ℕ) : X k →ₗ[Aᵐᵒᵖ] telescopeObj X :=
  lof Aᵐᵒᵖ (ULift.{u} ℕ) (fun k : ULift.{u} ℕ ↦ X k.down) ⟨k⟩

/-- The difference map `x ↦ x - tₖ x` of the telescope, for `x` in the `k`-th summand. -/
private noncomputable def telescopeDiff :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (telescopeObj X) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (telescopeObj X) :=
  closedDirectSumDesc fun k : ULift.{u} ℕ ↦
    closedDirectSumι (fun k : ULift.{u} ℕ ↦ X k.down) k -
      t k.down ≫ closedDirectSumι (fun k : ULift.{u} ℕ ↦ X k.down) ⟨k.down + 1⟩

/-- The sum map `⨁ₖ Xₖ ⟶ M`. -/
private noncomputable def telescopeSum :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (telescopeObj X) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M :=
  closedDirectSumDesc fun k : ULift.{u} ℕ ↦ i k.down

private theorem closedHom_telescopeDiff_lof (k : ℕ) (x : X k) :
    closedHom (telescopeDiff t) (telescopeLof X k x) =
      telescopeLof X k x - telescopeLof X (k + 1) (closedHom (t k) x) := by
  rw [telescopeDiff, closedHom_closedDirectSumDesc, toModule_lof, closedHom_sub,
    LinearMap.sub_apply, closedHom_comp, LinearMap.comp_apply, closedHom_closedDirectSumι,
    closedHom_closedDirectSumι]

private theorem closedHom_telescopeSum_lof (k : ℕ) (x : X k) :
    closedHom (telescopeSum i) (telescopeLof X k x) = closedHom (i k) x := by
  rw [telescopeSum, closedHom_closedDirectSumDesc, toModule_lof]

/-- The sequence `X₀ ⟶ X₁ ⟶ ⋯` as a sequence of `Aᵐᵒᵖ`-modules. -/
private noncomputable abbrev moduleSequence : ℕ ⥤ ModuleCat.{u} Aᵐᵒᵖ :=
  Functor.ofSequence (X := fun k ↦ ModuleCat.of Aᵐᵒᵖ (X k))
    fun k ↦ ModuleCat.ofHom (closedHom (t k))

/-- The reindexing `⨁_{k : ULift ℕ} Xₖ ≃ ⨁_{k : ℕ} Xₖ` of the telescope. -/
private noncomputable abbrev telescopeEquiv :
    telescopeObj X ≃ₗ[Aᵐᵒᵖ] ⨁ k, (moduleSequence t).obj k :=
  lequivCongrLeft Aᵐᵒᵖ Equiv.ulift

private theorem telescopeEquiv_lof (k : ℕ) (x : X k) :
    telescopeEquiv t (telescopeLof X k x) = lof Aᵐᵒᵖ ℕ (fun k ↦ (moduleSequence t).obj k) k x :=
  lequivCongrLeft_lof _ rfl _ _ rfl

/-- Under the reindexing, `telescopeDiff` is the telescope difference map of modules. -/
private theorem moduleTelescopeDiff_comp_telescopeEquiv :
    ModuleCat.telescopeDiff (moduleSequence t) ∘ₗ (telescopeEquiv t).toLinearMap =
      (telescopeEquiv t).toLinearMap ∘ₗ closedHom (telescopeDiff t) := by
  refine DirectSum.linearMap_ext _ fun ⟨k⟩ ↦ LinearMap.ext fun x ↦ ?_
  -- The summand inclusions of the direct sum are `telescopeLof`, up to the coercion of the
  -- summands.
  change ModuleCat.telescopeDiff _ (telescopeEquiv t (telescopeLof X k x)) =
    telescopeEquiv t (closedHom (telescopeDiff t) (telescopeLof X k x))
  rw [telescopeEquiv_lof, ModuleCat.telescopeDiff_lof, closedHom_telescopeDiff_lof, map_sub,
    telescopeEquiv_lof, telescopeEquiv_lof, Functor.ofSequence_map_homOfLE_succ,
    ModuleCat.ofHom_apply]

variable {t i}

/-- The cocone of `Aᵐᵒᵖ`-modules with legs `i`. -/
private noncomputable def moduleCocone (hti : ∀ k, t k ≫ i (k + 1) = i k) :
    Cocone (moduleSequence t) where
  pt := ModuleCat.of Aᵐᵒᵖ M
  ι := NatTrans.ofSequence (fun k ↦ ModuleCat.ofHom (closedHom (i k))) fun k ↦ by
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
    ext x
    exact (LinearMap.congr_fun (closedHom_comp (t k) (i (k + 1))) x).symm.trans (by rw [hti]; rfl)

/-- The legs of `moduleCocone` are the maps `i`. -/
private theorem moduleCocone_ι_app_hom_apply (hti : ∀ k, t k ≫ i (k + 1) = i k) (k : ℕ) (x : X k) :
    ((moduleCocone hti).ι.app k).hom x = closedHom (i k) x :=
  -- This holds by definition of `moduleCocone`: rewriting with `NatTrans.ofSequence_app` leaves
  -- the equality typed in the `(Functor.const ℕ).obj` view of the apex.
  rfl

/-- The telescope of an increasing sequence of curved submodules exhausting `M` is short exact:
up to reindexing, it is the telescope of the underlying sequence of modules. -/
private theorem telescope_shortExact (hti : ∀ k, t k ≫ i (k + 1) = i k)
    (hinj : ∀ k, Function.Injective (closedHom (i k)))
    (hsurj : ∀ x : M, ∃ k y, closedHom (i k) y = x) :
    ∃ hz : telescopeDiff t ≫ telescopeSum i = 0,
      (ShortComplex.mk (telescopeDiff t) (telescopeSum i) hz).ShortExact := by
  have hz : telescopeDiff t ≫ telescopeSum i = 0 := closedDirectSum_hom_ext _ fun k ↦ by
    rw [telescopeDiff, closedDirectSumι_desc_assoc, Preadditive.sub_comp, Category.assoc,
      telescopeSum, closedDirectSumι_desc, closedDirectSumι_desc, hti, sub_self, Limits.comp_zero]
  have hc : IsColimit (moduleCocone hti) :=
    TauCeti.ModuleCat.isColimitOfJointlySurjectiveOfMapEqZero _ hsurj fun k x hx ↦ by
      rw [moduleCocone_ι_app_hom_apply] at hx
      obtain rfl : x = 0 := hinj k (hx.trans (map_zero _).symm)
      exact ⟨k, le_rfl, map_zero _⟩
  have hsum : toModule Aᵐᵒᵖ ℕ (moduleCocone hti).pt (fun k ↦ ((moduleCocone hti).ι.app k).hom) ∘ₗ
      (telescopeEquiv t).toLinearMap =
        (LinearEquiv.refl Aᵐᵒᵖ M).toLinearMap ∘ₗ closedHom (telescopeSum i) := by
    refine DirectSum.linearMap_ext _ fun ⟨k⟩ ↦ LinearMap.ext fun x ↦ ?_
    -- The summand inclusions of the direct sum are `telescopeLof`, up to the coercion of the
    -- summands.
    change toModule Aᵐᵒᵖ ℕ (moduleCocone hti).pt (fun k ↦ ((moduleCocone hti).ι.app k).hom)
      (telescopeEquiv t (telescopeLof X k x)) = closedHom (telescopeSum i) (telescopeLof X k x)
    rw [telescopeEquiv_lof, toModule_lof, closedHom_telescopeSum_lof, moduleCocone_ι_app_hom_apply]
  refine ⟨hz, shortExact_iff.2 ⟨?_, fun x ↦ ?_, ?_⟩⟩
  · refine Function.Injective.of_comp (f := telescopeEquiv t) ?_
    rw [← LinearEquiv.coe_toLinearMap, ← LinearMap.coe_comp,
      ← moduleTelescopeDiff_comp_telescopeEquiv, LinearMap.coe_comp]
    exact (ModuleCat.telescopeDiff_injective _).comp (telescopeEquiv t).injective
  · obtain ⟨k, y, rfl⟩ := hsurj x
    exact ⟨telescopeLof X k y, closedHom_telescopeSum_lof i k y⟩
  · exact (Function.Exact.iff_of_ladder_linearEquiv (moduleTelescopeDiff_comp_telescopeEquiv t)
      hsum).1 (ModuleCat.exact_telescopeDiff _ hc)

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
  have hT : Q (DGHomotopyCategory.of R (telescopeObj X)) :=
    Q.prop_of_isColimit (homotopyDirectSumCofanIsColimit fun k : ULift.{u} ℕ ↦ X k.down)
      fun ⟨k⟩ ↦ hX k.down
  obtain ⟨_, hS⟩ := telescope_shortExact hti hinj hsurj
  exact prop_X₃_of_shortExact Q hQ hS hT hT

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

variable {t q}

private theorem milnorDiff_surjective (ht : ∀ k, Function.Surjective (closedHom (t k))) :
    Function.Surjective (closedHom (milnorDiff t)) := by
  intro (b : milnorObj X)
  rw [← LinearMap.mem_range]
  induction b using DirectSum.Decomposition.inductionOn (milnorObj X).grading with
  | zero => exact Submodule.zero_mem _
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | @homogeneous p b =>
    -- Solve `xₖ - tₖ xₖ₊₁ = bₖ` one stage at a time, in degree `p`.
    choose l hl using fun (k : ℕ) (y : (X k).grading p) ↦
      exists_mem_grading_closedHom_eq (ht k) y.property
    let x : ∀ k, (X k).grading p := fun k ↦ Nat.rec 0
      (fun k y ↦ ⟨l k (y - ⟨milnorEval k b.val, milnorEval_mem b.property k⟩), (hl k _).1⟩) k
    have hx (k : ℕ) : closedHom (t k) (x (k + 1)).val = (x k).val - milnorEval k b.val :=
      (hl k (x k - ⟨milnorEval k b.val, milnorEval_mem b.property k⟩)).2
    let a : milnorObj X := ⟨fun k ↦ (x k.down).val,
      InternalGrading.productPiece_le_productCarrier _ p
        ((InternalGrading.mem_productPiece_iff _ p _).mpr fun k ↦ by
          simpa only [toGradedModuleCat_piece] using (x k.down).property)⟩
    have ha (k : ℕ) : milnorEval k a = (x k).val := rfl
    exact ⟨a, milnorEval_ext fun k ↦ by rw [milnorEval_milnorDiff, ha, ha, hx, sub_sub_cancel]⟩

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
    milnorDiff_surjective ht, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩⟩
  · exact (milnorEval_milnorLift q x k).symm.trans ((congrArg (milnorEval k) hx).trans
      (milnorEval_zero k))
  · -- The kernel is homogeneous, so it suffices to lift its homogeneous elements.
    classical
    change milnorObj X at x
    rw [← sum_support_decompose (milnorObj X).grading x]
    refine Submodule.sum_mem (LinearMap.range (closedHom (milnorLift q))) fun p _ ↦ ?_
    obtain ⟨y, hy⟩ : ∃ y : milnorObj X, (decompose (milnorObj X).grading x p : milnorObj X) = y :=
      ⟨_, rfl⟩
    have hyp : y ∈ (milnorObj X).grading p := hy ▸ SetLike.coe_mem _
    rw [hy]
    have hy0 : closedHom (milnorDiff t) y = 0 := by
      have := (isHomogeneous_closedHom (milnorDiff t)).map_decompose p x
      rw [hy, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply] at this
      exact this.trans (by rw [show closedHom (milnorDiff t) x = 0 from hx, decompose_zero,
        DirectSum.zero_apply, ZeroMemClass.coe_zero])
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
