/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
public import TauCeti.AlgebraicGeometry.VectorBundle.FiberDegree
public import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.VectorBundle.ElementaryModification.Degree
import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Map

/-!
# Degrees of the members of an Iwahori bundle

Let `E` be an Iwahori bundle on a proper scheme `X` of dimension at most one over a field `k`, along
effective Cartier divisors `Dᵢ`. The inclusion `E(d) ⟶ E(d + i)` has a line bundle on `Dᵢ` as its
cokernel. So it is an isomorphism away from `Dᵢ`, and the degree grows by the degree of `Dᵢ` over
`k`. The same holds on the fibres of a proper family, for divisors which are finite and flat over
the base.

If `Dᵢ` and `Dⱼ` are disjoint, then at every point the steps in at least one of the two directions
are isomorphisms. Hence the change of the degree of a saturated subbundle in the direction `i` does
not depend on the position in the direction `j`.

## Main declarations

* `IwahoriBundle.vectorBundleDegree_toFixedRank_obj`: `deg E(d + i) = deg E(d) + deg Dᵢ`.
* `IwahoriBundle.fiberDegree_toFixedRank_obj`: in a proper family, the degrees on the fibres of all
  the `E(d)` in terms of one of them.
* `IwahoriBundle.degree_saturatedSubbundle_add_degree_saturatedSubbundle`: steps along disjoint
  divisors change the degrees of saturated subbundles independently.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.1.
-/

public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.IwahoriBundle

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe w u

noncomputable section

variable {X : Scheme.{u}} {σ : Type w} {D : σ → X.IdealSheafData} {n : ℕ} {d d' : σ →₀ ℤ}

/-- **The degree of a unit step**: on a proper scheme of dimension at most one over `k`, passing
from `E(d)` to `E(d + i)` in an Iwahori bundle raises the degree by the degree of the divisor `Dᵢ`.
-/
theorem vectorBundleDegree_toFixedRank_obj (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) (E : IwahoriBundle D n) (i : σ)
    (h : d' = d + Finsupp.single i 1) (s : Spec (.of k)) :
    ((toFixedRank D n d').obj E).vectorBundleDegree k =
      ((toFixedRank D n d).obj E).vectorBundleDegree k +
        ((D i).subschemeι ≫ X ↘ Spec (.of k)).finrank s := by
  have hle : d ≤ d' := h ▸ le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one)
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).mpr hX
  let _ : (D i).subscheme.Over (Spec (.of k)) := ⟨(D i).subschemeι ≫ X ↘ Spec (.of k)⟩
  have : (D i).subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsFinite ((D i).subscheme ↘ Spec (.of k)) :=
    (E.property.isEffectiveCartier i).isFinite_subschemeι_comp
  have hj : (E.toFixedRankMap (homOfLE hle)).hom.hom.IsElementaryModification (D i).subschemeι := by
    rw [toFixedRankMap_hom_hom]
    -- The modules underlying the values of `toFixedRank` are the members `E(d)` by definition.
    exact E.isElementaryModification_map i (homOfLE hle) h
  -- The structure morphism of `(D i).subscheme` is `(D i).subschemeι ≫ X ↘ Spec (.of k)` by the
  -- choice of the instance above.
  exact hj.vectorBundleDegree_eq_add_finrank k s

/-- On a proper scheme of dimension at most one over `k`, passing from `E(d)` to `E(d + i)` in an
Iwahori bundle raises the degree by one if `Dᵢ` is a rational point. -/
theorem vectorBundleDegree_toFixedRank_obj_of_isIso (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) (E : IwahoriBundle D n) (i : σ)
    (h : d' = d + Finsupp.single i 1)
    [IsIso ((D i).subschemeι ≫ X ↘ Spec (.of k))] :
    ((toFixedRank D n d').obj E).vectorBundleDegree k =
      ((toFixedRank D n d).obj E).vectorBundleDegree k + 1 := by
  rw [E.vectorBundleDegree_toFixedRank_obj k hX i h default, Scheme.Hom.finrank_eq_one_of_isIso,
    Pi.one_apply, Nat.cast_one]

/-- **Degrees of the fractional twists on fibres.** Let `g : X ⟶ S` be proper and let the divisors
`Dᵢ` with `d'ᵢ ≠ 0` be finite and flat over `S`. Then the degrees on the fibres of the members of an
Iwahori bundle satisfy `deg E(d + d') = deg E(d) + ∑ᵢ d'ᵢ · deg Dᵢ`. -/
theorem fiberDegree_toFixedRank_obj {g : X ⟶ S} [IsProper g] (E : IwahoriBundle D n)
    (d d' : σ →₀ ℤ) (hfin : ∀ i ∈ d'.support, IsFinite ((D i).subschemeι ≫ g))
    (hflat : ∀ i ∈ d'.support, Flat ((D i).subschemeι ≫ g)) (s : S) :
    FixedRank.fiberDegree g ((toFixedRank D n (d + d')).obj E) s =
      FixedRank.fiberDegree g ((toFixedRank D n d).obj E) s +
        d'.sum fun i a ↦ a * (((D i).subschemeι ≫ g).finrank s : ℤ) := by
  have step (i : σ) [IsFinite ((D i).subschemeι ≫ g)] [Flat ((D i).subschemeι ≫ g)] (d : σ →₀ ℤ) :
      FixedRank.fiberDegree g ((toFixedRank D n (d + Finsupp.single i 1)).obj E) s =
        FixedRank.fiberDegree g ((toFixedRank D n d).obj E) s +
          ((D i).subschemeι ≫ g).finrank s := by
    have hle : d ≤ d + Finsupp.single i 1 :=
      le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one)
    have hj : (E.toFixedRankMap (homOfLE hle)).hom.hom.IsElementaryModification
        (D i).subschemeι := by
      rw [toFixedRankMap_hom_hom]
      -- The modules underlying the values of `toFixedRank` are the members `E(d)` by definition.
      exact E.isElementaryModification_map i (homOfLE hle) rfl
    exact hj.fiberDegree_eq_add_finrank s
  have h (i : σ) [IsFinite ((D i).subschemeι ≫ g)] [Flat ((D i).subschemeι ≫ g)] (a : ℤ)
      (d : σ →₀ ℤ) :
      FixedRank.fiberDegree g ((toFixedRank D n (d + Finsupp.single i a)).obj E) s =
        FixedRank.fiberDegree g ((toFixedRank D n d).obj E) s +
          a * ((D i).subschemeι ≫ g).finrank s := by
    induction a with
    | zero => simp
    | succ a ih => rw [Finsupp.single_add, ← add_assoc, step, ih]; ring
    | pred a ih =>
      have := step i (d + Finsupp.single i (-a - 1 : ℤ))
      rw [add_assoc, ← Finsupp.single_add, sub_add_cancel, ih] at this
      linarith
  induction d' using Finsupp.induction generalizing d with
  | zero => simp
  | single_add i a f hi ha ih =>
    rw [Finsupp.support_single_add hi ha, Finset.forall_mem_cons] at hfin hflat
    have := hfin.1
    have := hflat.1
    rw [← add_assoc, ih _ hfin.2 hflat.2, h, Finsupp.sum_add_index' (by simp) (by intros; ring),
      Finsupp.sum_single_index (by simp), add_assoc]

/-- **Steps along disjoint divisors are independent**: if `Dᵢ` and `Dⱼ` are disjoint, then in the
square of the members `E(d)`, `E(d + i)`, `E(d + j)` and `E(d + i + j)` of an Iwahori bundle on a
normal curve, the degrees at opposite corners of the saturated subbundles given by a subspace `W` of
the generic fiber have the same sum. -/
theorem degree_saturatedSubbundle_add_degree_saturatedSubbundle (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))] [IsLocallyNoetherian X]
    [IsNormalScheme X]
    (hX : topologicalKrullDim X ≤ 1) (E : IwahoriBundle D n) {i j : σ}
    (hD : Disjoint (D i).support (D j).support) {d₁ d₂ d₃ d₄ : σ →₀ ℤ}
    (t : d₁ ⟶ d₂) (l : d₁ ⟶ d₃) (r : d₂ ⟶ d₄) (b : d₃ ⟶ d₄)
    (h₂ : d₂ = d₁ + Finsupp.single i 1) (h₃ : d₃ = d₁ + Finsupp.single j 1)
    (h₄ : d₄ = d₁ + Finsupp.single i 1 + Finsupp.single j 1)
    (W : Submodule X.functionField ((genericFiber X).obj ((toFixedRank D n d₄).obj E).obj).obj) :
    degree k (((toFixedRank D n d₁).obj E).obj.saturatedSubbundle
          (W.comap ((genericFiber X).map (E.toFixedRankMap (t ≫ r)).hom).hom.hom) hX) +
        degree k (((toFixedRank D n d₄).obj E).obj.saturatedSubbundle W hX) =
      degree k (((toFixedRank D n d₂).obj E).obj.saturatedSubbundle
          (W.comap ((genericFiber X).map (E.toFixedRankMap r).hom).hom.hom) hX) +
        degree k (((toFixedRank D n d₃).obj E).obj.saturatedSubbundle
          (W.comap ((genericFiber X).map (E.toFixedRankMap b).hom).hom.hom) hX) := by
  have sq : CommSq (E.toFixedRankMap t).hom (E.toFixedRankMap l).hom (E.toFixedRankMap r).hom
      (E.toFixedRankMap b).hom :=
    ⟨congrArg (·.hom) ((E.toFixedRankMap_comp t r).trans (E.toFixedRankMap_comp l b).symm)⟩
  have h := degree_saturatedSubbundle_add_degree_saturatedSubbundle_of_commSq hX k sq (fun x ↦ ?_) W
  · rwa [← ObjectProperty.FullSubcategory.comp_hom, toFixedRankMap_comp] at h
  simp only [toFixedRankMap_hom_hom]
  -- The modules underlying the values of `toFixedRank` are the members `E(d)` by definition.
  by_cases hx : x ∈ (D i).support
  · have hx' : x ∉ (D j).support := fun hx' ↦ hD.le_bot ⟨hx, hx'⟩
    exact .inr ⟨E.isIso_stalkFunctor_map j l h₃ hx', E.isIso_stalkFunctor_map j r (h₂ ▸ h₄) hx'⟩
  · exact .inl ⟨E.isIso_stalkFunctor_map i t h₂ hx,
      E.isIso_stalkFunctor_map i b (by rw [h₄, h₃, add_right_comm]) hx⟩

end

end TauCeti.AlgebraicGeometry.IwahoriBundle
