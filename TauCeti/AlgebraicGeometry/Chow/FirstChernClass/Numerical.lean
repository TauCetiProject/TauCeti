/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Total
public import TauCeti.AlgebraicGeometry.Chow.FundamentalClass
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
import TauCeti.AlgebraicGeometry.Birational.KrullDimension
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Cycle
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Chow.TopDimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.IdealSheaf.PushforwardSubscheme
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.CartierDivisor
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Component
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.ProjectionFormula
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Presentation
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Projective

/-!
# Numerical intersection numbers are degrees of products of first Chern classes

Let `X` be an integral scheme of dimension `r`, proper over a field `κ`, and let `L₁, …, L_r` be
line bundles on `X`. The numerical intersection number `(L₁ ⋯ L_r)_X`, defined by Euler
characteristics, is the degree of the zero-cycle class `c₁(L₁) ∩ ⋯ ∩ c₁(L_r) ∩ [X]`
(`TauCeti.AlgebraicGeometry.Chow.degree_c1Prod_fundamentalClass`). More generally, for an `r`-cycle
`α = ∑ᵥ nᵥ [closure {v}]` on a proper scheme `X`,

`deg(c₁(L₁) ∩ ⋯ ∩ c₁(L_r) ∩ α) = ∑ᵥ nᵥ (L₁ ⋯ L_r · closure {v})`

(`TauCeti.AlgebraicGeometry.Chow.degree_c1Prod_cycleClass`).

The proof is by induction on `r`. Both sides satisfy the projection formula, so by Chow's lemma `X`
may be taken projective. Both sides are additive in `L_r`, so `L_r` may be taken globally generated,
hence of the form `𝒪(D)` for an effective Cartier divisor `D`. Then both sides are the sum over the
components of `D` of the intersection numbers of `L₁, …, L_{r-1}` with the component, weighted by
the length of the local ring of `D` at its generic point.

## References

* [The Stacks Project, Lemma 42.41.4, Tag 0BFI](https://stacks.math.columbia.edu/tag/0BFI): the
  comparison theorem and its proof by induction on the dimension.
* [The Stacks Project, Section 33.45, Tag 0BEL](https://stacks.math.columbia.edu/tag/0BEL): the
  numerical intersection numbers.
* W. Fulton, *Intersection Theory*, 2nd ed., Theorem 1.4 (proper pushforward) and Proposition 2.5
  (the projection formula for first Chern classes).
-/

public section

open AlgebraicGeometry CategoryTheory DirectSum
open Scheme.IdealSheafData (vanishingIdeal)
open TauCeti.AlgebraicGeometry.LineBundleClass (eulerIntersectionNumber)

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (κ : Type u) [Field κ]

/-- The comparison of the two intersection numbers for integral proper schemes of dimension `r`, the
statement proved by induction on `r`. -/
private def Comparison (r : ℕ) : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] [X.Over (Spec (.of κ))]
    [IsProper (X ↘ Spec (.of κ))] {d : ℤ} (_ : d = r) (hX : genericPoint X ∈ pointsOfDimension X d)
    (a : Fin r → Additive (LineBundleClass X)),
    TotalChowGroup.degree κ X
        (TotalChowGroup.c1Prod κ r a (of (ChowGroup X) d (fundamentalClass hX))) =
      eulerIntersectionNumber κ fun i ↦ (a i).toMul

variable {κ} {X : Scheme.{u}} [IsLocallyNoetherian X] [X.Over (Spec (.of κ))]
  [IsProper (X ↘ Spec (.of κ))] {r : ℕ} {d : ℤ}

/-- The comparison for integral schemes gives the one for cycles. -/
private theorem Comparison.degree_c1Prod_cycleClass (h : Comparison κ r) (hd : d = r)
    (α : cyclesOfDimension X d) (a : Fin r → Additive (LineBundleClass X)) :
    TotalChowGroup.degree κ X (TotalChowGroup.c1Prod κ r a (of (ChowGroup X) d (cycleClass α))) =
      ∑ᶠ v ∈ pointsOfDimension X d, (α : AlgebraicCycle X ℤ) v *
        eulerIntersectionNumber κ fun i ↦ LineBundleClass.pullback
          (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι (a i).toMul := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of κ))
  let w (v : X) : ℤ := eulerIntersectionNumber κ fun i ↦ LineBundleClass.pullback
    (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι (a i).toMul
  -- Both sides are linear in the cycle, so they can be compared on the cycles of points.
  have hlin : TotalChowGroup.degree κ X ∘ₗ TotalChowGroup.c1Prod κ r a ∘ₗ
      lof ℤ ℤ (ChowGroup X) d ∘ₗ (cycleClass (X := X) (k := d)).toIntLinearMap =
        (cyclesOfDimensionBasis X d).constr ℤ fun v ↦ w v := by
    refine (cyclesOfDimensionBasis X d).ext fun v ↦ ?_
    let i := (vanishingIdeal ⟨closure {v.val}, isClosed_closure⟩).subschemeι
    have : IsLocallyNoetherian (vanishingIdeal ⟨closure {v.val}, isClosed_closure⟩).subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian i
    have hi : i (genericPoint _) = v.val :=
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton _
    have hZ := genericPoint_subscheme_vanishingIdeal_closure_mem_pointsOfDimension v.property
    have hi' : i (genericPoint _) ∈ pointsOfDimension X d := by
      rw [hi]
      exact v.property
    have hv : cycleClass (cyclesOfDimensionBasis X d v) =
        ChowGroup.properPushforward κ i (fundamentalClass hZ) := by
      rw [properPushforward_fundamentalClass_of_isClosedImmersion κ i hZ hi']
      refine congrArg cycleClass (Subtype.ext ?_)
      exact (coe_cyclesOfDimensionBasis X d v).trans
        (congrArg (Function.locallyFinsuppWithin.single · 1) hi.symm)
    simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, lof_eq_of,
      Module.Basis.constr_basis, hv]
    rw [← TotalChowGroup.properPushforward_of, ← TotalChowGroup.properPushforward_c1Prod,
      TotalChowGroup.degree_properPushforward, h _ hd]
    simp only [Scheme.Hom.toMul_picardPullbackLinearMap_apply, w, i]
  have hα := LinearMap.congr_fun hlin α
  simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, lof_eq_of,
    Module.Basis.constr_apply, smul_eq_mul] at hα
  rw [hα, ← finsum_set_coe_eq_finsum_mem (pointsOfDimension X d),
    finsum_eq_sum_of_support_subset (s := ((cyclesOfDimensionBasis X d).repr α).support)]
  · simp [Finsupp.sum, w]
  · intro v hv
    rw [Function.mem_support] at hv
    rw [Finset.mem_coe, Finsupp.mem_support_iff, cyclesOfDimensionBasis_repr_apply]
    exact left_ne_zero_of_mul hv

/-- The comparison in dimension `r` gives the one in dimension `r + 1` when the last line bundle is
`𝒪(D)` for an effective Cartier divisor `D`. -/
private theorem Comparison.degree_c1Prod_c1_of_isEffectiveCartier [IsIntegral X]
    (h : Comparison κ r) (hd : d = r) (hX : genericPoint X ∈ pointsOfDimension X (d + 1))
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (a : Fin r → Additive (LineBundleClass X)) :
    TotalChowGroup.degree κ X (TotalChowGroup.c1Prod κ r a (of (ChowGroup X) d
        (c1 κ d (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ (fundamentalClass hX)))) =
      eulerIntersectionNumber κ fun o : Option (Fin r) ↦
        o.elim (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ fun i ↦ (a i).toMul := by
  classical
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of κ))
  have hdim : topologicalKrullDim X = (r + 1 : ℕ) :=
    genericPoint_mem_pointsOfDimension_iff.mp (by rwa [hd] at hX)
  have hD : topologicalKrullDim I.subscheme ≤ r :=
    hI.topologicalKrullDim_subscheme_le hdim.le
  have hpts : {ξ : X | topologicalKrullDim (closure {ξ}) = Fintype.card (Fin r)} =
      pointsOfDimension X d := by
    ext ξ
    rw [Set.mem_ofPred_eq, ← height_eq_topologicalKrullDim_closure_singleton,
      mem_pointsOfDimension, Fintype.card_fin, hd]
    norm_cast
    simp
  rw [← hI.toLineBundleClass_toCartierDivisor,
    c1_toLineBundleClass_fundamentalClass κ hX, h.degree_c1Prod_cycleClass hd,
    hI.toLineBundleClass_toCartierDivisor,
    hI.eulerIntersectionNumber_option_eq_pullback κ (by simpa using hD),
    ← Scheme.Modules.eulerIntersectionNumber_pushforwardSubscheme,
    Scheme.Modules.eulerIntersectionNumber_eq_finsum κ _ ?_, hpts]
  · refine finsum_mem_congr rfl fun ξ hξ ↦ ?_
    have hξ' : ξ ∈ pointsOfDimension X ((r + 1 : ℕ) - 1) := by
      rwa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← hd]
    rw [hI.toAlgebraicCycle_toCartierDivisor_apply
      ((coheight_eq_one_iff_mem_pointsOfDimension κ hdim).mpr hξ'),
      I.length_stalk_pushforwardSubscheme]
  · have hs : {x : X | Nontrivial (I.pushforwardSubscheme.presheaf.stalk x)} = I.support :=
      Set.ext fun x ↦ I.nontrivial_stalk_pushforwardSubscheme_iff
    rw [hs, ← I.topologicalKrullDim_subscheme, Fintype.card_fin]
    exact hD

/-- The comparison in dimension `r` gives the one for projective schemes of dimension `r + 1`. -/
private theorem Comparison.succ_of_isProjectiveOver [IsIntegral X] [X.IsProjectiveOver κ]
    (h : Comparison κ r) (hd : d = r) (hX : genericPoint X ∈ pointsOfDimension X (d + 1))
    (a : Fin (r + 1) → Additive (LineBundleClass X)) :
    TotalChowGroup.degree κ X
        (TotalChowGroup.c1Prod κ (r + 1) a (of (ChowGroup X) (d + 1) (fundamentalClass hX))) =
      eulerIntersectionNumber κ fun i ↦ (a i).toMul := by
  have hdim : topologicalKrullDim X ≤ Fintype.card (Option (Fin r)) := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact (genericPoint_mem_pointsOfDimension_iff.mp (by rwa [hd] at hX)).le
  -- Both sides as homomorphisms in the last class.
  let φ : Additive (LineBundleClass X) →+ ℤ :=
    (TotalChowGroup.degree κ X ∘ₗ TotalChowGroup.c1Prod κ r (fun i ↦ a i.castSucc) ∘ₗ
      LinearMap.applyₗ (of (ChowGroup X) (d + 1) (fundamentalClass hX)) ∘ₗ
        TotalChowGroup.c1 κ).toAddMonoidHom
  let ψ : Additive (LineBundleClass X) →+ ℤ :=
    ((LineBundleClass.eulerIntersectionForm κ hdim).toLinearMap
      (fun o ↦ o.elim 0 fun i ↦ a i.castSucc) none).toAddMonoidHom
  have hφ (b) : φ b = TotalChowGroup.degree κ X (TotalChowGroup.c1Prod κ r
      (fun i ↦ a i.castSucc) (of (ChowGroup X) d (c1 κ d b.toMul (fundamentalClass hX)))) := by
    simp [φ]
  have hψ (b) : ψ b = eulerIntersectionNumber κ fun o : Option (Fin r) ↦
      o.elim b.toMul fun i ↦ (a i.castSucc).toMul := by
    simp only [ψ, LinearMap.toAddMonoidHom_coe, MultilinearMap.toLinearMap_apply,
      LineBundleClass.eulerIntersectionForm_apply]
    congr 1
    funext o
    cases o <;> simp
  have hφψ : φ = ψ := by
    refine LineBundleClass.addMonoidHom_ext_of_isGloballyGenerated κ fun b hb ↦ ?_
    obtain ⟨L, rfl, hL⟩ := LineBundleClass.isGloballyGenerated_iff.mp hb
    obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hL (genericPoint X)
    have hs₀ : s ≠ 0 := by
      rintro rfl
      simp at hs
    obtain ⟨I, hI, hIL⟩ := L.exists_isEffectiveCartier_of_ne_zero s hs₀
    rw [hφ, hψ, toMul_ofMul, ← inv_inv (LineBundleClass.mk L), ← hIL]
    exact h.degree_c1Prod_c1_of_isEffectiveCartier hd hX hI _
  rw [TotalChowGroup.c1Prod_succ_last, mul_apply_eq_comp, TotalChowGroup.c1_of, ← hφ, hφψ, hψ,
    ← LineBundleClass.eulerIntersectionNumber_comp_equiv κ _ (finSuccEquivLast (n := r))]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp

variable (κ) in
/-- The comparison in dimension zero: both sides are the degree of the residue field over `κ`. -/
private theorem comparison_zero : Comparison κ 0 := by
  intro X _ _ _ _ d hd hX a
  obtain rfl : d = 0 := by simpa using hd
  let f : X ⟶ Spec (.of κ) := X ↘ Spec (.of κ)
  have hdim : topologicalKrullDim X = 0 := by
    exact_mod_cast genericPoint_mem_pointsOfDimension_iff.mp hX
  have hS : genericPoint (Spec (.of κ)) ∈ pointsOfDimension (Spec (.of κ)) 0 :=
    genericPoint_mem_pointsOfDimension_of_topologicalKrullDim_eq
      (by rw [hdim, topologicalKrullDim_Spec]; exact ringKrullDim_eq_zero_of_field κ) hX
  have hid : Spec (.of κ) ↘ Spec (.of κ) = 𝟙 (Spec (.of κ)) := by
    rw [specOverSpec_over, Algebra.algebraMap_self]
    exact Spec.map_id _
  have : IsProper (Spec (.of κ) ↘ Spec (.of κ)) := hid ▸ inferInstance
  have : IsDominant f :=
    ⟨Function.Surjective.denseRange fun y ↦ ⟨genericPoint X, Subsingleton.elim _ _⟩⟩
  -- Compare both sides with their values on `Spec κ`, which are `1`.
  have h₁ : ChowGroup.degree κ (Spec (.of κ)) (fundamentalClass hS) = 1 := by
    classical
    rw [fundamentalClass_def]
    convert ChowGroup.degree_cycleClass_single_of_section κ (X := Spec (.of κ)) (s := 𝟙 _)
      (by rw [hid, Category.comp_id]) 1 using 4
    exact congrArg (Function.locallyFinsuppWithin.single · 1) (Subsingleton.elim _ _)
  have h₂ : eulerIntersectionNumber κ (fun i : Fin 0 ↦ i.elim0 : Fin 0 → LineBundleClass
      (Spec (.of κ))) = 1 := by
    rw [LineBundleClass.eulerIntersectionNumber_of_isEmpty]
    exact (Scheme.Modules.lengthEulerChar_trivial_spec κ (.of κ)).trans (by
      rw [Module.length_eq_finrank, Module.finrank_self, ENat.toNat_natCast, Nat.cast_one])
  have ha : (fun i ↦ (a i).toMul) = fun i ↦ LineBundleClass.pullback f
      ((fun i : Fin 0 ↦ i.elim0 : Fin 0 → LineBundleClass (Spec (.of κ))) i) :=
    Subsingleton.elim _ _
  rw [TotalChowGroup.c1Prod_zero, one_apply_eq_self, TotalChowGroup.degree_of_zero,
    ← ChowGroup.degree_properPushforward κ f, properPushforward_fundamentalClass κ f hX hS,
    map_nsmul, h₁, ha,
    LineBundleClass.eulerIntersectionNumber_pullback_eq_finrank_mul_of_isDominant κ f
      (by simpa using hdim.le), h₂, Scheme.Hom.topologicalDegree_toRationalMap]
  simp

variable (κ) in
/-- The comparison holds in every dimension. -/
private theorem comparison (r : ℕ) : Comparison κ r := by
  induction r with
  | zero => exact comparison_zero κ
  | succ r ih =>
    intro X _ _ _ _ d hd hX a
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, (sub_add_cancel d 1).symm⟩
    obtain ⟨Y, _, p, _, _, _, _, _⟩ := exists_isIntegral_projectiveModification (R := κ) (X := X)
    have : IsProper (Y ↘ Spec (.of κ)) := by
      rw [← comp_over p (Spec (.of κ))]
      infer_instance
    have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
    have hY : genericPoint Y ∈ pointsOfDimension Y (d + 1) :=
      genericPoint_mem_pointsOfDimension_of_topologicalKrullDim_eq
        ((IsModification.birational p).topologicalKrullDim_eq_of_locallyOfFiniteType
          (Y ↘ Spec (.of κ)) (X ↘ Spec (.of κ))) hX
    have hdim : topologicalKrullDim Y ≤ Fintype.card (Fin (r + 1)) := by
      rw [Fintype.card_fin]
      exact (genericPoint_mem_pointsOfDimension_iff.mp (by rwa [hd] at hY)).le
    have h := ih.succ_of_isProjectiveOver (by push_cast at hd; omega) hY
      fun i ↦ p.picardPullbackLinearMap (a i)
    rw [← TotalChowGroup.degree_properPushforward κ p, TotalChowGroup.properPushforward_c1Prod,
      TotalChowGroup.properPushforward_of, properPushforward_fundamentalClass κ p hY hX,
      IsModification.topologicalDegree_toRationalMap, one_nsmul] at h
    simp only [Scheme.Hom.toMul_picardPullbackLinearMap_apply] at h
    rw [h, LineBundleClass.eulerIntersectionNumber_pullback_of_isIso_functionFieldMap κ p hdim]

variable (κ)

/-- **Numerical intersection numbers are degrees of products of first Chern classes.** On an
integral scheme `X` of dimension `r`, proper over a field `κ`, the zero-cycle class
`c₁(L₁) ∩ ⋯ ∩ c₁(L_r) ∩ [X]` has degree the numerical intersection number `(L₁ ⋯ L_r)_X`. -/
theorem degree_c1Prod_fundamentalClass [IsIntegral X] (hd : d = r)
    (hX : genericPoint X ∈ pointsOfDimension X d) (a : Fin r → Additive (LineBundleClass X)) :
    TotalChowGroup.degree κ X
        (TotalChowGroup.c1Prod κ r a (of (ChowGroup X) d (fundamentalClass hX))) =
      eulerIntersectionNumber κ fun i ↦ (a i).toMul :=
  comparison κ r X hd hX a

/-- **Degrees of products of first Chern classes on cycles.** For an `r`-cycle
`α = ∑ᵥ nᵥ [closure {v}]` on a proper scheme over a field `κ`, the zero-cycle class
`c₁(L₁) ∩ ⋯ ∩ c₁(L_r) ∩ α` has degree `∑ᵥ nᵥ (L₁ ⋯ L_r · closure {v})`, where each closure carries
its reduced structure. -/
theorem degree_c1Prod_cycleClass (hd : d = r) (α : cyclesOfDimension X d)
    (a : Fin r → Additive (LineBundleClass X)) :
    TotalChowGroup.degree κ X (TotalChowGroup.c1Prod κ r a (of (ChowGroup X) d (cycleClass α))) =
      ∑ᶠ v ∈ pointsOfDimension X d, (α : AlgebraicCycle X ℤ) v *
        eulerIntersectionNumber κ fun i ↦ LineBundleClass.pullback
          (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι (a i).toMul :=
  (comparison κ r).degree_c1Prod_cycleClass hd α a

end TauCeti.AlgebraicGeometry.Chow
