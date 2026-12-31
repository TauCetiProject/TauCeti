/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Curry
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Real

/-!
# Mixed intersection numbers of classes pulled back along two morphisms

Let `G` be a scheme over a field `k` with two morphisms `p : G ⟶ X` and `q : G ⟶ Y`, for instance
the graph of a rational map from `X` to `Y` with its projections. For real classes `ωᵢ` on `X` and
`ηⱼ` on `Y`, given as formal combinations of line bundles, this file defines the number

`(∏ᵢ p^* ωᵢ · ∏ⱼ q^* ηⱼ)_G`

as a form `LineBundleClass.formalMixedIntersectionForm k p q`, multilinear in the `ωᵢ` with values
in the multilinear forms in the `ηⱼ`. Only the structure morphism of `G` to `Spec k` enters;
`X` and `Y` need not be schemes over `k`.

The form is symmetric in each group of variables. Exchanging `p` and `q` exchanges the two groups.
If `G` is proper of dimension at most the number of variables, the form depends only on the classes
in `Pic(X) ⊗ ℝ` and `Pic(Y) ⊗ ℝ`. Replacing `G` by a scheme `G'` over it multiplies the form by the
degree of `G'` over `G`, for isomorphisms, for finite flat morphisms and for dominant morphisms of
integral schemes. The base change of `G` to an extension of `k` does not change the form.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.formalMixedIntersectionForm`: the form, with its
  values `formalMixedIntersectionForm_apply` and `formalMixedIntersectionForm_single`.
* `formalMixedIntersectionForm_comp_equiv`, `formalMixedIntersectionForm_swap`: symmetry.
* `formalMixedIntersectionForm_congr`: dependence on the real classes only.
* `formalMixedIntersectionForm_comp_of_isIso`, `formalMixedIntersectionForm_comp_eq_finrank_mul`,
  `formalMixedIntersectionForm_comp_eq_topologicalDegree_mul`,
  `formalMixedIntersectionForm_comp_of_isPullback`: change of `G`.
* `formalMixedIntersectionForm_comp_right_of_isIso`: if `p` is an isomorphism and `q = g ∘ p`, the
  form is `(∏ᵢ ωᵢ · ∏ⱼ g^* ηⱼ)_X`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  (k : Type u) [Field k] {G X Y : Scheme.{u}} [G.Over (Spec (.of k))] (p : G ⟶ X) (q : G ⟶ Y)

/-- The **mixed intersection form** of two morphisms `p : G ⟶ X` and `q : G ⟶ Y` from a scheme `G`
over `k`: the number `(∏ᵢ p^* ωᵢ · ∏ⱼ q^* ηⱼ)_G`, for formal real combinations `ωᵢ` of line bundles
on `X` and `ηⱼ` of line bundles on `Y`, as a multilinear form in the `ωᵢ` with values in multilinear
forms in the `ηⱼ`. -/
def formalMixedIntersectionForm :
    (ι → LineBundleClass X →₀ ℝ) →ₘₗ[ℝ] (κ → LineBundleClass Y →₀ ℝ) →ₘₗ[ℝ] ℝ :=
  ((MultilinearMap.compLinearMapₗ fun _ : κ ↦ Finsupp.lmapDomain ℝ ℝ (pullback q) :
      ((κ → LineBundleClass G →₀ ℝ) →ₘₗ[ℝ] ℝ) →ₗ[ℝ]
        ((κ → LineBundleClass Y →₀ ℝ) →ₘₗ[ℝ] ℝ)).compMultilinearMap
    (formalEulerIntersectionForm (ι := ι ⊕ κ) k).currySum).compLinearMap
      fun _ : ι ↦ Finsupp.lmapDomain ℝ ℝ (pullback p)

/-- The mixed intersection form is the form on `G` at the pullbacks of all classes. -/
theorem formalMixedIntersectionForm_apply (ω : ι → LineBundleClass X →₀ ℝ)
    (η : κ → LineBundleClass Y →₀ ℝ) :
    formalMixedIntersectionForm k p q ω η =
      formalEulerIntersectionForm k (Sum.elim (fun i ↦ (ω i).mapDomain (pullback p))
        fun j ↦ (η j).mapDomain (pullback q)) :=
  (rfl)

/-- At multiples of single line bundles the mixed intersection form is the numerical intersection
number of the pullbacks times the product of the coefficients. -/
@[simp]
theorem formalMixedIntersectionForm_single (a : ι → LineBundleClass X) (s : ι → ℝ)
    (b : κ → LineBundleClass Y) (t : κ → ℝ) :
    formalMixedIntersectionForm k p q (fun i ↦ .single (a i) (s i)) (fun j ↦ .single (b j) (t j)) =
      (∏ i, s i) * (∏ j, t j) *
        (eulerIntersectionNumber k
          (Sum.elim (fun i ↦ pullback p (a i)) fun j ↦ pullback q (b j)) : ℝ) := by
  have h : Sum.elim (fun i ↦ (Finsupp.single (a i) (s i)).mapDomain (pullback p))
      (fun j ↦ (Finsupp.single (b j) (t j)).mapDomain (pullback q)) =
        fun x ↦ .single (Sum.elim (fun i ↦ pullback p (a i)) (fun j ↦ pullback q (b j)) x)
          (Sum.elim s t x) := by
    funext x
    rcases x with _ | _ <;> simp
  rw [formalMixedIntersectionForm_apply, h, formalEulerIntersectionForm_single,
    Fintype.prod_sum_type]
  simp

/-- Without classes on `Y` the mixed intersection form is `(∏ᵢ p^* ωᵢ)_G`. -/
theorem formalMixedIntersectionForm_of_isEmpty_right [IsEmpty κ] (ω : ι → LineBundleClass X →₀ ℝ)
    (η : κ → LineBundleClass Y →₀ ℝ) :
    formalMixedIntersectionForm k p q ω η =
      formalEulerIntersectionForm k fun i ↦ (ω i).mapDomain (pullback p) := by
  rw [formalMixedIntersectionForm_apply,
    ← formalEulerIntersectionForm_comp_equiv k _ (Equiv.sumEmpty ι κ).symm]
  simp

/-- Without classes on `X` the mixed intersection form is `(∏ⱼ q^* ηⱼ)_G`. -/
theorem formalMixedIntersectionForm_of_isEmpty_left [IsEmpty ι] (ω : ι → LineBundleClass X →₀ ℝ)
    (η : κ → LineBundleClass Y →₀ ℝ) :
    formalMixedIntersectionForm k p q ω η =
      formalEulerIntersectionForm k fun j ↦ (η j).mapDomain (pullback q) := by
  rw [formalMixedIntersectionForm_apply,
    ← formalEulerIntersectionForm_comp_equiv k _ (Equiv.emptySum ι κ).symm]
  simp

/-- **Symmetry in each group.** Reindexing the classes on `X` and those on `Y` does not change the
mixed intersection form. -/
theorem formalMixedIntersectionForm_comp_equiv (ω : ι → LineBundleClass X →₀ ℝ)
    (η : κ → LineBundleClass Y →₀ ℝ) (e : ι' ≃ ι) (e' : κ' ≃ κ) :
    formalMixedIntersectionForm k p q (fun i ↦ ω (e i)) (fun j ↦ η (e' j)) =
      formalMixedIntersectionForm k p q ω η := by
  rw [formalMixedIntersectionForm_apply, formalMixedIntersectionForm_apply,
    ← formalEulerIntersectionForm_comp_equiv k _ (Equiv.sumCongr e e')]
  congr 1
  funext x
  rcases x with _ | _ <;> rfl

/-- **Exchanging the two morphisms** exchanges the two groups of classes. -/
theorem formalMixedIntersectionForm_swap (ω : ι → LineBundleClass X →₀ ℝ)
    (η : κ → LineBundleClass Y →₀ ℝ) :
    formalMixedIntersectionForm k q p η ω = formalMixedIntersectionForm k p q ω η := by
  rw [formalMixedIntersectionForm_apply, formalMixedIntersectionForm_apply,
    ← formalEulerIntersectionForm_comp_equiv k _ (Equiv.sumComm κ ι)]
  congr 1
  funext x
  rcases x with _ | _ <;> rfl

section Proper

variable [IsProper (G ↘ Spec (.of k))]

/-- On a scheme `G` proper over `k`, the mixed intersection form in more variables than the
dimension of `G` is zero. -/
theorem formalMixedIntersectionForm_eq_zero_of_lt
    (hG : topologicalKrullDim G < (Fintype.card ι + Fintype.card κ : ℕ))
    (ω : ι → LineBundleClass X →₀ ℝ) (η : κ → LineBundleClass Y →₀ ℝ) :
    formalMixedIntersectionForm k p q ω η = 0 := by
  rw [formalMixedIntersectionForm_apply]
  exact formalEulerIntersectionForm_eq_zero_of_lt k (by rwa [Fintype.card_sum]) _

/-- **The mixed intersection form depends only on the real classes**, on a proper scheme `G` of
dimension at most the number of variables. -/
theorem formalMixedIntersectionForm_congr
    (hG : topologicalKrullDim G ≤ (Fintype.card ι + Fintype.card κ : ℕ))
    {ω ω' : ι → LineBundleClass X →₀ ℝ} {η η' : κ → LineBundleClass Y →₀ ℝ}
    (hω : ∀ i, X.formalToRealPicard (ω i) = X.formalToRealPicard (ω' i))
    (hη : ∀ j, Y.formalToRealPicard (η j) = Y.formalToRealPicard (η' j)) :
    formalMixedIntersectionForm k p q ω η = formalMixedIntersectionForm k p q ω' η' := by
  rw [formalMixedIntersectionForm_apply, formalMixedIntersectionForm_apply]
  refine formalEulerIntersectionForm_eq_of_formalToRealPicard_eq k (by rwa [Fintype.card_sum]) ?_
  rintro (i | j)
  · simp only [Sum.elim_inl, Scheme.Hom.formalToRealPicard_mapDomain_pullback, hω i]
  · simp only [Sum.elim_inr, Scheme.Hom.formalToRealPicard_mapDomain_pullback, hη j]

end Proper

/-! ### Change of `G` -/

section Comp

variable {G' : Scheme.{u}}

omit [Fintype ι] [Fintype κ] in
/-- The pullbacks to `G'` of the two groups of classes are the pullbacks along `e : G' ⟶ G` of their
pullbacks to `G`. -/
private theorem sumElim_mapDomain_pullback_comp (e : G' ⟶ G) (ω : ι → LineBundleClass X →₀ ℝ)
    (η : κ → LineBundleClass Y →₀ ℝ) :
    Sum.elim (fun i ↦ (ω i).mapDomain (pullback (e ≫ p)))
        (fun j ↦ (η j).mapDomain (pullback (e ≫ q))) =
      fun x ↦ (Sum.elim (fun i ↦ (ω i).mapDomain (pullback p))
        (fun j ↦ (η j).mapDomain (pullback q)) x).mapDomain (pullback e) := by
  funext x
  rcases x with _ | _
  · exact mapDomain_pullback_comp e p _
  · exact mapDomain_pullback_comp e q _

section Over

variable [G'.Over (Spec (.of k))] (e : G' ⟶ G) [e.IsOver (Spec (.of k))]

/-- An isomorphism `G' ≅ G` over `k` preserves the mixed intersection form. -/
theorem formalMixedIntersectionForm_comp_of_isIso [IsIso e] :
    formalMixedIntersectionForm (ι := ι) (κ := κ) k (e ≫ p) (e ≫ q) =
      formalMixedIntersectionForm k p q := by
  refine MultilinearMap.ext fun ω ↦ MultilinearMap.ext fun η ↦ ?_
  rw [formalMixedIntersectionForm_apply, formalMixedIntersectionForm_apply,
    sumElim_mapDomain_pullback_comp, formalEulerIntersectionForm_mapDomain_pullback_of_isIso]

/-- **The projection formula for finite flat morphisms.** Let `G` be irreducible and proper over `k`
of dimension at most the number of variables. A finite flat morphism `e : G' ⟶ G` over `k`
multiplies the mixed intersection form by the rank of `e`, at any point. -/
theorem formalMixedIntersectionForm_comp_eq_finrank_mul [IsProper (G ↘ Spec (.of k))]
    [IrreducibleSpace G] (hG : topologicalKrullDim G ≤ (Fintype.card ι + Fintype.card κ : ℕ))
    [IsFinite e] [Flat e] (ω : ι → LineBundleClass X →₀ ℝ) (η : κ → LineBundleClass Y →₀ ℝ)
    (x : G) :
    formalMixedIntersectionForm k (e ≫ p) (e ≫ q) ω η =
      e.finrank x * formalMixedIntersectionForm k p q ω η := by
  rw [formalMixedIntersectionForm_apply, formalMixedIntersectionForm_apply,
    sumElim_mapDomain_pullback_comp]
  exact formalEulerIntersectionForm_mapDomain_pullback_eq_finrank_mul k
    (by rwa [Fintype.card_sum]) e _ x

/-- **The projection formula for dominant morphisms.** Let `G'` and `G` be integral and proper over
`k`, with `G'` of dimension at most the number of variables. A dominant morphism `e : G' ⟶ G` over
`k` multiplies the mixed intersection form by the topological degree of `e`. -/
theorem formalMixedIntersectionForm_comp_eq_topologicalDegree_mul [IsProper (G ↘ Spec (.of k))]
    [IsProper (G' ↘ Spec (.of k))] [IsIntegral G] [IsIntegral G'] [IsDominant e]
    (hG' : topologicalKrullDim G' ≤ (Fintype.card ι + Fintype.card κ : ℕ))
    (ω : ι → LineBundleClass X →₀ ℝ) (η : κ → LineBundleClass Y →₀ ℝ) :
    formalMixedIntersectionForm k (e ≫ p) (e ≫ q) ω η =
      e.toRationalMap.topologicalDegree * formalMixedIntersectionForm k p q ω η := by
  rw [formalMixedIntersectionForm_apply, formalMixedIntersectionForm_apply,
    sumElim_mapDomain_pullback_comp]
  exact formalEulerIntersectionForm_mapDomain_pullback_eq_topologicalDegree_mul k e
    (by rwa [Fintype.card_sum]) _

end Over

/-- **Extension of the ground field** preserves the mixed intersection form, for `G` quasi-compact
and quasi-separated. -/
theorem formalMixedIntersectionForm_comp_of_isPullback {K : Type u} [Field K] [Algebra k K]
    [G'.Over (Spec (.of K))] {e : G' ⟶ G}
    (H : IsPullback e (G' ↘ Spec (.of K)) (G ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) [CompactSpace G] [QuasiSeparatedSpace G] :
    formalMixedIntersectionForm (ι := ι) (κ := κ) K (e ≫ p) (e ≫ q) =
      formalMixedIntersectionForm k p q := by
  refine MultilinearMap.ext fun ω ↦ MultilinearMap.ext fun η ↦ ?_
  rw [formalMixedIntersectionForm_apply, formalMixedIntersectionForm_apply,
    sumElim_mapDomain_pullback_comp, formalEulerIntersectionForm_mapDomain_pullback_of_isPullback H]

end Comp

/-- For `p` an isomorphism over `k` and a morphism `g : X ⟶ Y`, the mixed intersection form of `p`
and `g ∘ p` is `(∏ᵢ ωᵢ · ∏ⱼ g^* ηⱼ)_X`. -/
theorem formalMixedIntersectionForm_comp_right_of_isIso [X.Over (Spec (.of k))] [IsIso p]
    [p.IsOver (Spec (.of k))] (g : X ⟶ Y) (ω : ι → LineBundleClass X →₀ ℝ)
    (η : κ → LineBundleClass Y →₀ ℝ) :
    formalMixedIntersectionForm k p (p ≫ g) ω η =
      formalEulerIntersectionForm k (Sum.elim ω fun j ↦ (η j).mapDomain (pullback g)) := by
  have h := formalMixedIntersectionForm_comp_of_isIso (ι := ι) (κ := κ) k (𝟙 X) g p
  rw [Category.comp_id] at h
  rw [h, formalMixedIntersectionForm_apply]
  simp only [mapDomain_pullback_id]

end TauCeti.AlgebraicGeometry.LineBundleClass
