/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Section
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Basic
import TauCeti.AlgebraicGeometry.Fibers.BaseChange

/-!
# Affine-local lifts under the Abel map

A section nonzero on the residue fibre over a chosen point stays nonzero on all fibres over
some affine neighborhood. Its zero scheme on that neighborhood is a relative effective Cartier
divisor. If the line bundle has constant fibre degree `d`, this divisor gives a point of `Divᵈ`
whose Abel class is the restriction of the original relative Picard class.

## References

* S. L. Kleiman, *The Picard scheme*, in *FGA Explained*, Theorem 4.8 and §9.3.
* J. S. Milne, *Jacobian Varieties*, §§4–5.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

universe u

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  {T : Over S} (L : InvertibleSheaf (pullback T.hom f)) (d : ℕ)

omit [IsProper f] [SmoothOfRelativeDimension 1 f] in
/-- If a relative effective Cartier divisor `D` is cut out by a section of the line bundle `L`,
then `𝒪(D)` has the class of `L`. -/
theorem divisorBundleClass_eq_mk_of_zeroIdealSheaf_eq
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj (op T)) {s : Γ(L.obj, ⊤)}
    (h : L.zeroIdealSheaf s = D.val) : divisorBundleClass f D = LineBundleClass.mk L := by
  rw [divisorBundleClass_def, L.mk_toInvertibleSheaf_of_zeroIdealSheaf_eq _ h, inv_inv]

/-- If `D` is the divisor cut out by a fibrewise nonzero section of `L`, then `𝒪(D)` has the class
of `L`. -/
theorem divisorBundleClass_relativeEffectiveCartierDegreeOfSection (s : Γ(L.obj, ⊤))
    [∀ t : T.left, IsIntegral ((pullback.fst T.hom f).fiber t)]
    (hs : ∀ t : T.left, ((pullback.fst T.hom f).fiberι t).pullbackSections L.obj ⊤ s ≠ 0)
    (hd : ∀ t : T.left, letI := (pullback.fst T.hom f).fiberOverSpecResidueField t
      ((InvertibleSheaf.pullback ((pullback.fst T.hom f).fiberι t)).obj L).eulerDegree
        (T.left.residueField t) = d) :
    divisorBundleClass f (T := op T) (relativeEffectiveCartierDegreeOfSection f L s d hs hd).val =
      LineBundleClass.mk L :=
  divisorBundleClass_eq_mk_of_zeroIdealSheaf_eq f L _
    (relativeEffectiveCartierDegreeOfSection_val f (T := op T) L s d hs hd).symm

/-- The Abel class of a divisor cut out by a fibrewise nonzero section is the class of the
line bundle containing the section. -/
theorem abelMap_app_relativeEffectiveCartierDegreeOfSection (s : Γ(L.obj, ⊤))
    [∀ t : T.left, IsIntegral ((pullback.fst T.hom f).fiber t)]
    (hs : ∀ t : T.left, ((pullback.fst T.hom f).fiberι t).pullbackSections L.obj ⊤ s ≠ 0)
    (hd : ∀ t : T.left, letI := (pullback.fst T.hom f).fiberOverSpecResidueField t
      ((InvertibleSheaf.pullback ((pullback.fst T.hom f).fiberι t)).obj L).eulerDegree
        (T.left.residueField t) = d) :
    (abelMap f).app (op T) (ULift.up
      (relativeEffectiveCartierDegreeOfSection f L s d hs hd).val) =
      (QuotientGroup.mk (LineBundleClass.mk L) : (relativePicardPresheaf f).obj (op T)) := by
  rw [abelMap_app_apply, divisorBundleClass_relativeEffectiveCartierDegreeOfSection]

/-- On a test family with integral fibres, a relative Picard class represented by a bundle of
constant fibre degree `d` has a degree-`d` Abel lift near each point where a global section of the
bundle is nonzero on the fibre. -/
theorem exists_isAffineOpen_abelMap_app_eq_of_pullbackSections_fiberι_ne_zero
    [∀ t : T.left, IsIntegral ((pullback.fst T.hom f).fiber t)] (s : Γ(L.obj, ⊤)) (t : T.left)
    (hs : ((pullback.fst T.hom f).fiberι t).pullbackSections L.obj ⊤ s ≠ 0)
    (hd : ∀ y : T.left, letI := (pullback.fst T.hom f).fiberOverSpecResidueField y
      ((InvertibleSheaf.pullback ((pullback.fst T.hom f).fiberι y)).obj L).eulerDegree
        (T.left.residueField y) = d) :
    ∃ U : T.left.Opens, IsAffineOpen U ∧ t ∈ U ∧
      let T' : Over S := Over.mk (U.ι ≫ T.hom)
      let j : T' ⟶ T := Over.homMk U.ι
      ∃ D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T'),
        (abelMap f).app (op T') (ULift.up D.val) =
          (relativePicardPresheaf f).map j.op (QuotientGroup.mk (LineBundleClass.mk L)) := by
  let π := pullback.fst T.hom f
  have := SmoothOfRelativeDimension.smooth 1 f
  have : Smooth π := inferInstanceAs (Smooth (pullback.fst T.hom f))
  obtain ⟨U, hU, ht, hnonzero⟩ := L.exists_isAffineOpen_forall_pullbackSections_fiberι_ne_zero
    π π.isOpenMap hs
  refine ⟨U, hU, ht, ?_⟩
  let T' : Over S := Over.mk (U.ι ≫ T.hom)
  let j : T' ⟶ T := Over.homMk U.ι
  let i := ((Over.pullback f).map j).left
  let π' := pullback.fst T'.hom f
  let M := (InvertibleSheaf.pullback i).obj L
  let s' : Γ(M.obj, ⊤) := i.pullbackSections L.obj ⊤ s
  have H : IsPullback i π' π j.left := Over.isPullback_pullback_map_left f j
  let _ : ∀ y : (op T').unop.left, IsIntegral ((pullback.fst (op T').unop.hom f).fiber y) :=
    fun y ↦ by
      have : IsIntegral (π.fiber (j.left y)) := inferInstance
      have : IsIso (j.left.residueFieldMap y) :=
        inferInstanceAs (IsIso (U.ι.residueFieldMap y))
      have : IsIso (H.toCommSq.fiberBaseChangeMap y) :=
        (H.isPullback_fiberBaseChangeMap y).isIso_fst_of_isIso
      exact IsIntegral.of_isIso (asIso (H.toCommSq.fiberBaseChangeMap y)).inv
  have h₁ (y : T'.left) : (π'.fiberι y).pullbackSections M.obj ⊤ s' ≠ 0 :=
    (L.pullbackSections_fiberι_ne_zero_iff_of_isPullback π H s y).mpr
      (hnonzero (U.ι y) y.property)
  have h₂ (y : T'.left) : letI := π'.fiberOverSpecResidueField y
      ((InvertibleSheaf.pullback (π'.fiberι y)).obj M).eulerDegree
        (T'.left.residueField y) = d := (H.eulerDegree_fiber_pullback L y).trans (hd (U.ι y))
  refine ⟨relativeEffectiveCartierDegreeOfSection (T := op T') f M s' d h₁ h₂, ?_⟩
  rw [abelMap_app_relativeEffectiveCartierDegreeOfSection, relativePicardPresheaf_map_mk,
    LineBundleClass.pullback_mk]
  -- The opposite morphism returns to the same map `j` after taking `unop`.
  rfl

end TauCeti.AlgebraicGeometry
