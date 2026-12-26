/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
public import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward
import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Map

/-!
# Degrees of the members of an Iwahori bundle

Let `E` be an Iwahori bundle on a proper scheme `X` of dimension at most one over a field `k`, along
effective Cartier divisors `Dᵢ`. The inclusion `E(d) ⟶ E(d + i)` has a line bundle on `Dᵢ` as its
cokernel. So it is an isomorphism away from `Dᵢ`, and the degree grows by the degree of `Dᵢ` over
`k`.

If `Dᵢ` and `Dⱼ` are disjoint, then at every point the steps in at least one of the two directions
are isomorphisms. Hence the change of the degree of a saturated subbundle in the direction `i` does
not depend on the position in the direction `j`.

## Main declarations

* `IwahoriBundle.isIso_stalkFunctor_map`: the inclusion `E(d) ⟶ E(d + i)` is an isomorphism on the
  stalks outside `Dᵢ`.
* `IwahoriBundle.vectorBundleDegree_toFixedRank_obj`: `deg E(d + i) = deg E(d) + deg Dᵢ`.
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

/-- The inclusion `E(d) ⟶ E(d + i)` of members of an Iwahori bundle is an isomorphism on the stalks
at the points outside `Dᵢ`. -/
theorem isIso_stalkFunctor_map (E : IwahoriBundle D n) (i : σ) (f : d ⟶ d')
    (h : d' = d + Finsupp.single i 1) {x : X} (hx : x ∉ (D i).support) :
    IsIso ((Scheme.Modules.stalkFunctor x).map (E.obj.map f)) := by
  obtain ⟨L, -, ⟨e⟩⟩ := E.property.exists_cokernel_iso i f h
  have hL : Subsingleton (((Scheme.Modules.pushforward (D i).subschemeι).obj L).presheaf.stalk x) :=
    Scheme.Modules.subsingleton_stalk_pushforward _ _ <| by
      rwa [(D i).range_subschemeι, (D i).support.isClosed.closure_eq]
  have : Subsingleton ((cokernel (E.obj.map f)).presheaf.stalk x) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp <|
      (AddCommGrpCat.isZero_iff_subsingleton.mpr hL).of_iso
        ((Scheme.Modules.stalkFunctor x).mapIso e)
  exact Scheme.Modules.Hom.isIso_stalkFunctor_map_of_subsingleton_stalk_cokernel _ x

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
  obtain ⟨L, hL, ⟨e⟩⟩ := E.property.exists_cokernel_iso i (homOfLE hle) h
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).mpr hX
  let _ : (D i).subscheme.Over (Spec (.of k)) := ⟨(D i).subschemeι ≫ X ↘ Spec (.of k)⟩
  have : IsFinite ((D i).subscheme ↘ Spec (.of k)) :=
    (E.property.isEffectiveCartier i).isFinite_subschemeι_comp
  have : (D i).subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
  -- A line bundle on the finite scheme `Dᵢ` is trivial, since `Dᵢ` is discrete.
  have : IsLocallyArtinian (Spec (.of k)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  have : IsLocallyArtinian (D i).subscheme :=
    .of_locallyQuasiFinite ((D i).subscheme ↘ Spec (.of k))
  obtain ⟨t⟩ := LineBundleClass.mk_eq_one_iff.mp
    (Subsingleton.elim (LineBundleClass.mk (⟨L, hL⟩ : InvertibleSheaf (D i).subscheme)) 1)
  let t' : L ≅ SheafOfModules.unit (D i).subscheme.ringCatSheaf := t
  let E₁ := (toFixedRank D n d).obj E
  let E₂ := (toFixedRank D n d').obj E
  rw [FixedRank.vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_topologicalKrullDim_le_one
    k hX (E₁ := E₁) (E₂ := E₂) (TauCeti.cokernelSequence_shortExact (E.obj.map (homOfLE hle)))]
  exact congrArg _ <| (Scheme.Modules.eulerCharBelow_congr k
    (e ≪≫ (Scheme.Modules.pushforward (D i).subschemeι).mapIso t') 2).trans
      ((D i).subschemeι.eulerCharBelow_pushforward_structureSheaf k s 1)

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
  by_cases hx : x ∈ (D i).support
  · have hx' : x ∉ (D j).support := fun hx' ↦ hD.le_bot ⟨hx, hx'⟩
    exact .inr ⟨E.isIso_stalkFunctor_map j l h₃ hx', E.isIso_stalkFunctor_map j r (h₂ ▸ h₄) hx'⟩
  · exact .inl ⟨E.isIso_stalkFunctor_map i t h₂ hx,
      E.isIso_stalkFunctor_map i b (by rw [h₄, h₃, add_right_comm]) hx⟩

end

end TauCeti.AlgebraicGeometry.IwahoriBundle
