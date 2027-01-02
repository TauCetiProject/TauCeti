/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import Mathlib.RingTheory.Depth.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.CohenMacaulay
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Over
import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

/-!
# Smooth group schemes over a field are equidimensional

A smooth group scheme `G` over a field `k` is smooth of constant relative dimension. If `k` is
algebraically closed, left translations by `k`-points act transitively on the closed points of `G`,
so all the local rings at closed points have the same dimension. In general the relative dimension
descends from the base change to the algebraic closure. Neither quasi-compactness nor connectedness
is assumed.

## Main results

* `TauCeti.GroupScheme.exists_smoothOfRelativeDimension`: `G` is smooth of relative dimension `n`
  over `k` for some `n`, and `n` is the dimension of `G`.
* `TauCeti.GroupScheme.depth_stalk_eq_topologicalKrullDim`: the local ring of `G` at a closed point
  has depth the dimension of `G`.

## References

* [Stacks Project, Lemma 39.8.1](https://stacks.math.columbia.edu/tag/045X): group schemes locally
  of finite type over a field are equidimensional. The proof here is the same argument, extending
  the ground field and then translating, for smooth group schemes.
-/

public section

open CategoryTheory MonoidalCategory MonObj AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti.GroupScheme

variable {k : Type u} [Field k]

/-- Over an algebraically closed field left translations by rational points act transitively on the
closed points, so the local rings at closed points all have the dimension of the one at the unit
point. -/
private theorem exists_smoothOfRelativeDimension_of_isAlgClosed [IsAlgClosed k]
    (G : Over (Spec (.of k))) [GrpObj G] [Smooth G.hom] :
    ∃ n : ℕ, SmoothOfRelativeDimension n G.hom := by
  let e : G.left := (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G).left (closedPoint k)
  -- near the unit point `e`, `G` is smooth of some relative dimension `n`
  obtain ⟨V, n, heV, hV⟩ := G.hom.exists_smoothOfRelativeDimension_ι_comp_of_smooth e
  have he : IsClosed {e} :=
    TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (Over.w (1 : 𝟙_ _ ⟶ G))
  have hdim : (Order.coheight e : WithBot ℕ∞) = n := by
    obtain ⟨e', he'⟩ : e ∈ Set.range V.ι := by rwa [Scheme.Opens.range_ι]
    have hV₀ : IsClosed {e'} := by
      have h : V.ι ⁻¹' {e} = {e'} := by
        rw [← he', ← Set.image_singleton, V.ι.injective.preimage_image]
      exact h ▸ he.preimage V.ι.continuous
    rw [← he', coheight_eq_of_isOpenImmersion, ← ringKrullDim_stalk_eq_coheight]
    exact ((AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ n).1 hV).2
      _ hV₀
  -- a closed point `x` is the image of `e` under the translation by `x`
  refine ⟨n, (AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ n).2
    ⟨inferInstance, fun x hx ↦ ?_⟩⟩
  let p := RationalPoint.pointOfClosedPoint x hx
  have : IsIso (leftTranslation p).hom.left := (Over.forget _).map_isIso (leftTranslation p).hom
  have hpx : (leftTranslation p).hom.left e = x := by
    rw [← Over.pointValue_comp, one_comp_leftTranslation_hom]
    exact RationalPoint.pointOfClosedPoint_apply x hx _
  rw [ringKrullDim_stalk_eq_coheight, ← hdim, ← hpx, coheight_eq_of_isOpenImmersion]

/-- **Smooth group schemes are equidimensional.** A smooth group scheme `G` over a field is smooth
of relative dimension `n` for some `n`, the dimension of `G`. -/
theorem exists_smoothOfRelativeDimension (G : Over (Spec (.of k))) [GrpObj G] [Smooth G.hom] :
    ∃ n : ℕ, SmoothOfRelativeDimension n G.hom ∧ topologicalKrullDim G.left = n := by
  -- the relative dimension descends from the algebraic closure
  let s := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  obtain ⟨n, hn⟩ :=
    exists_smoothOfRelativeDimension_of_isAlgClosed ((Over.pullback s).mapGrp.obj ⟨G⟩).X
  have hs : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) s :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have h : SmoothOfRelativeDimension n G.hom :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @SmoothOfRelativeDimension n) hs hn
  have : Nonempty G.left := ⟨(1 : 𝟙_ (Over (Spec (.of k))) ⟶ G).left (closedPoint k)⟩
  exact ⟨n, h, AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension G.hom⟩

/-- The local ring of a smooth group scheme `G` over a field at a closed point has depth the
dimension of `G`, since it is Cohen–Macaulay. -/
theorem depth_stalk_eq_topologicalKrullDim (G : Over (Spec (.of k))) [GrpObj G] [Smooth G.hom]
    {z : G.left} (hz : IsClosed {z}) :
    ((depth (ModuleCat.of (G.left.presheaf.stalk z) (G.left.presheaf.stalk z)) : ℕ∞) :
      WithBot ℕ∞) = topologicalKrullDim G.left := by
  obtain ⟨n, _, hdim⟩ := exists_smoothOfRelativeDimension G
  rw [hdim, AlgebraicGeometry.depth_stalk_eq_of_smoothOfRelativeDimension G.hom (n := n) hz,
    WithBot.coe_natCast]

end TauCeti.GroupScheme
