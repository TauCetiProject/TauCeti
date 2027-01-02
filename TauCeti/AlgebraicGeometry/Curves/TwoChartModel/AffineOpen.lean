/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AlgHom
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Restrict
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Proper open subsets of the two-chart model are affine

Let `F / k` be an algebraic function field and `X_F` its two-chart model, the regular proper curve
over `k` obtained by normalizing the projective line in `F`. Every open subset `W ≠ X_F` of `X_F`
is affine (`TauCeti.AlgebraicGeometry.twoChartModel.isAffineOpen_of_ne_top`): a regular proper
curve minus a nonempty finite set of closed points is affine.

Indeed, the complement of a nonempty `W` is a finite nonempty set of closed points, that is, a
finite nonempty set `T` of places of `F`. Some `z ∈ F` has its poles exactly at `T`
(`TauCeti.exists_setOf_mem_integers_eq_compl`), and `z` is transcendental over `k` since it has a
pole. The two-chart model built from `z` is isomorphic to `X_F`, compatibly with the identification
of points with places (`TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom_equivPlace_symm`), and
its finite chart `Spec 𝒪_z`, the integral closure of `k[z]` in `F`, consists of the points at which
`z` is regular (`TauCeti.AlgebraicGeometry.twoChartModel.mem_range_ιFinite_iff`). So `W` is the
image of this affine chart.

This is the step of the affine-or-proper dichotomy for curves which uses the function field.

## Main results

* `TauCeti.AlgebraicGeometry.twoChartModel.isAffineOpen_of_ne_top`: every open subset other than
  the whole two-chart model is affine.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercise IV.1.3.
* [Stacks Project, Lemma 33.43.10](https://stacks.math.columbia.edu/tag/0A27) (a curve is affine or
  projective).
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Appendix B.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.twoChartModel

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {hF : IsFunctionField k F} {x : F}
  {hx : x ≠ 0}

/-- For an open `W ≠ ⊤` of the two-chart model containing the generic point, some function
transcendental over `k` is regular exactly at the places of the points of `W`: its poles are the
finitely many points off `W`, and there is at least one. -/
private theorem exists_transcendental_forall_mem_integers_iff (hxt : Transcendental k x)
    {W : (twoChartModel hF hx).Opens} (hW : W ≠ ⊤) (hη : genericPoint (twoChartModel hF hx) ∈ W) :
    ∃ z : F, Transcendental k z ∧
      ∀ P : Place k F, z ∈ P.integers ↔ ((equivPlace hxt).symm P : twoChartModel hF hx) ∈ W := by
  have hdim : topologicalKrullDim (twoChartModel hF hx) ≤ 1 := topologicalKrullDim_le_one
  -- The places of the points off `W` form a finite set `T`.
  let T : Set (Place k F) := {P | ((equivPlace hxt).symm P : twoChartModel hF hx) ∉ W}
  have hTfin : T.Finite :=
    (Scheme.finite_of_isClosed_of_genericPoint_notMem hdim W.isOpen.isClosed_compl
      fun h ↦ h hη).preimage (Subtype.val_injective.comp (equivPlace hxt).symm.injective).injOn
  obtain ⟨z, hz⟩ := exists_setOf_mem_integers_eq_compl hF hTfin
  have hz' (P : Place k F) :
      z ∈ P.integers ↔ ((equivPlace hxt).symm P : twoChartModel hF hx) ∈ W := by
    simpa [T] using Set.ext_iff.mp hz P
  refine ⟨z, fun halg ↦ ?_, hz'⟩
  -- Some point `c` is off `W`; it is not the generic point, so it has a place, a pole of `z`.
  obtain ⟨c, hc⟩ : ∃ c : twoChartModel hF hx, c ∉ W := by
    by_contra! h
    exact hW (top_le_iff.mp fun c _ ↦ h c)
  have hc1 : Order.coheight c = 1 :=
    (Scheme.coheight_eq_one_iff_ne_genericPoint hdim).mpr fun h ↦ hc (h ▸ hη)
  have h := (hz' (equivPlace hxt ⟨c, hc1⟩)).mp <| by
    simpa using Set.ext_iff.mp (Place.setOf_mem_integers_eq_univ_of_isAlgebraic halg)
      (equivPlace hxt ⟨c, hc1⟩)
  rw [Equiv.symm_apply_apply] at h
  exact hc h

/-- **An open subset of the two-chart model other than the whole curve is affine**: for `x`
transcendental over `k`, every open subset `W ≠ ⊤` of the two-chart model built from `x` is
affine. -/
theorem isAffineOpen_of_ne_top (hxt : Transcendental k x) {W : (twoChartModel hF hx).Opens}
    (hW : W ≠ ⊤) : IsAffineOpen W := by
  by_cases hW0 : (W : Set (twoChartModel hF hx)).Nonempty
  swap
  · rw [(TopologicalSpace.Opens.not_nonempty_iff_eq_bot W).mp hW0]
    exact isAffineOpen_bot _
  have : Nonempty W := hW0.to_subtype
  have hη : genericPoint (twoChartModel hF hx) ∈ W := Scheme.genericPoint_mem W
  obtain ⟨z, hzt, hz⟩ := exists_transcendental_forall_mem_integers_iff hxt hW hη
  -- The two-chart model built from `z` is isomorphic to the one built from `x`, compatibly with
  -- places.
  let e := isoOfAlgEquiv hF hF hx hzt.ne_zero (AlgEquiv.refl : F ≃ₐ[k] F) (hxt := hxt) (hx't := hzt)
  have he : e.hom = homOfAlgHom hF hF hx hzt.ne_zero hxt hzt (IsScalarTower.toAlgHom k F F) := by
    -- Both `AlgEquiv.refl` and `IsScalarTower.toAlgHom k F F` are the identity of `F`.
    have hid : ((AlgEquiv.refl : F ≃ₐ[k] F) : F →ₐ[k] F) = IsScalarTower.toAlgHom k F F :=
      AlgHom.ext fun y ↦ by simp
    rw [isoOfAlgEquiv_hom, hid]
  -- A point of the model built from `z` is sent into `W` exactly when it is on the finite chart.
  have hmem (n : twoChartModel hF hzt.ne_zero) :
      e.hom n ∈ W ↔ n ∈ Set.range (ιFinite hF hzt.ne_zero) := by
    by_cases hn : n = genericPoint _
    · subst hn
      have : Nonempty (ιFinite hF hzt.ne_zero ''ᵁ ⊤) := by simpa using Set.Nonempty.of_subtype
      have hηz := Scheme.genericPoint_mem (ιFinite hF hzt.ne_zero ''ᵁ ⊤)
      rw [genericPoint_eq_of_isOpenImmersion e.hom]
      exact iff_of_true hη (by rcases hηz with ⟨y, _, hy⟩; exact ⟨y, hy⟩)
    · have hn1 : Order.coheight n = 1 :=
        (Scheme.coheight_eq_one_iff_ne_genericPoint topologicalKrullDim_le_one).mpr hn
      set P := equivPlace hzt ⟨n, hn1⟩
      have hnP : ((equivPlace hzt).symm P : twoChartModel hF hzt.ne_zero) = n := by simp [P]
      have hen : e.hom n = ((equivPlace hxt).symm P : twoChartModel hF hx) := by
        rw [← hnP, he, homOfAlgHom_equivPlace_symm, Place.restrict_self]
      rw [hen, ← hnP, mem_range_ιFinite_iff hzt, Equiv.apply_symm_apply, hz]
  -- So `W` is the image of the affine finite chart under the isomorphism.
  have hWe : W = e.hom ''ᵁ (ιFinite hF hzt.ne_zero ''ᵁ ⊤) := by
    ext c
    obtain ⟨n, rfl⟩ := e.hom.surjective c
    rw [SetLike.mem_coe, hmem, Scheme.Hom.coe_image, e.hom.isOpenEmbedding.injective.mem_set_image]
    simp
  rw [hWe]
  exact (isAffineOpen_image_ιFinite_top hF hzt.ne_zero).image_of_isOpenImmersion e.hom

end TauCeti.AlgebraicGeometry.twoChartModel
