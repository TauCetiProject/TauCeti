/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Addition
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Separated
public import TauCeti.AlgebraicGeometry.Hilbert.Curve
public import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FiniteFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.CategoryTheory.Yoneda

/-!
# Smoothness and properness of the scheme of effective divisors of a curve

Let `f : X ⟶ S` be proper and smooth of relative dimension one. A scheme `Divᵈ` representing the
functor of relative effective Cartier divisors of degree `d` on `X` over `S` is smooth and proper
over `S`, provided the divisor functors of all lower degrees are representable as well. Over a
field `k` every degree is representable, through the Hilbert scheme of points, and `Divᵈ` is
moreover smooth of relative dimension `d` over `k`.

The proof is an induction on `d`. The base `Div⁰` is `S` itself. Adding the graph of a point is a
finite, flat, finitely presented surjection `Divᵈ ×_S X ⟶ Divᵈ⁺¹`
(`CategoryTheory.Functor.RepresentableBy.effectiveCartierAddition`), and its source is smooth and
proper over `S` by induction. Local finite presentation, smoothness and universal closedness then
descend from the source to the target, and `Divᵈ⁺¹` is separated as the representing object of a
functor of closed subschemes. Over a field, the dimension of the local ring at a closed point of
`Divᵈ⁺¹` equals that at a closed point of `Divᵈ ×_k X` above it, because a flat map with discrete
fibres preserves codimension; the latter is `d + 1`.

## Main results

* `TauCeti.AlgebraicGeometry.smooth_of_representableBy_relativeEffectiveCartierDegreeSubfunctor`
  and
  `TauCeti.AlgebraicGeometry.isProper_of_representableBy_relativeEffectiveCartierDegreeSubfunctor`:
  a representing scheme of `Divᵈ` is smooth and proper over `S` when `Divⁿ` is representable for
  every `n < d`.
* `TauCeti.AlgebraicGeometry.isRepresentable_relativeEffectiveCartierDegreeSubfunctor`: over a
  field, `Divᵈ` is representable in every degree.
* `smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor`, in
  the namespace `TauCeti.AlgebraicGeometry`: over a field, a representing scheme of `Divᵈ` is
  smooth of relative dimension `d`.

## References

* The Stacks Project, Tags 0B9I and 0B9J.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry

section Base

variable {X S : Scheme.{u}} {f : X ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]

/-- The inductive step: if `Divᵈ` is represented by a scheme smooth and proper over `S`, then any
scheme representing `Divᵈ⁺¹` is smooth and proper over `S`, since point addition
`Divᵈ ×_S X ⟶ Divᵈ⁺¹` is a finite, flat, finitely presented surjection. -/
private theorem smooth_and_isProper_of_effectiveCartierAddition {d : ℕ} {H H' : Over S}
    (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H)
    (e' : (relativeEffectiveCartierDegreeSubfunctor f (d + 1)).toFunctor.RepresentableBy H')
    [Smooth H.hom] [IsProper H.hom] : Smooth H'.hom ∧ IsProper H'.hom := by
  have := SmoothOfRelativeDimension.smooth 1 f
  let p := (e.effectiveCartierAddition e').left
  have hp : p ≫ H'.hom = pullback.fst H.hom f ≫ H.hom :=
    (Over.w (e.effectiveCartierAddition e')).trans (Over.tensorObj_hom H (Over.mk f))
  have : Smooth (p ≫ H'.hom) := hp ▸ inferInstance
  have : IsProper (p ≫ H'.hom) := hp ▸ inferInstance
  have : LocallyOfFinitePresentation H'.hom := .of_comp_isFinite_flat_surjective p H'.hom
  have : UniversallyClosed H'.hom := .of_comp_surjective p H'.hom
  have : IsSeparated H'.hom :=
    isSeparated_of_representableBy_relativeEffectiveCartierDegreeSubfunctor f (d + 1) e'
  exact ⟨Smooth.of_comp_surjective p H'.hom, ⟨⟩⟩

/-- A scheme representing the degree-zero divisor functor is isomorphic to `S`. -/
private theorem isIso_hom_of_representableBy_relativeEffectiveCartierDegreeSubfunctor_zero
    {H : Over S} (e : (relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor.RepresentableBy H) :
    IsIso H.hom := by
  let i : H ≅ Over.mk (𝟙 S) := e.uniqueUpToIso
    (Functor.RepresentableBy.ofIsTerminal _ Over.mkIdTerminal)
  -- `(Over.mk (𝟙 S)).hom` is `𝟙 S` by definition (`Over.mk_hom`).
  have : IsIso (Over.mk (𝟙 S)).hom := inferInstanceAs (IsIso (𝟙 S))
  rw [← Over.w i.hom]
  infer_instance

private theorem smooth_and_isProper_of_representableBy (d : ℕ)
    (hd : ∀ n < d, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.IsRepresentable)
    {H : Over S} (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) :
    Smooth H.hom ∧ IsProper H.hom := by
  induction d generalizing H with
  | zero =>
    have := isIso_hom_of_representableBy_relativeEffectiveCartierDegreeSubfunctor_zero e
    exact ⟨inferInstance, inferInstance⟩
  | succ d ih =>
    have := hd d d.lt_succ_self
    obtain ⟨_, _⟩ := ih (fun n hn ↦ hd n (hn.trans d.lt_succ_self))
      (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.representableBy
    exact smooth_and_isProper_of_effectiveCartierAddition
      (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.representableBy e

/-- **The scheme of effective divisors of a curve is smooth.** For `f : X ⟶ S` proper and smooth
of relative dimension one, a scheme representing the relative effective Cartier divisors of degree
`d` is smooth over `S`, provided the divisors of every lower degree form a representable functor.
-/
theorem smooth_of_representableBy_relativeEffectiveCartierDegreeSubfunctor (d : ℕ)
    (hd : ∀ n < d, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.IsRepresentable)
    {H : Over S} (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) :
    Smooth H.hom :=
  (smooth_and_isProper_of_representableBy d hd e).1

/-- **The scheme of effective divisors of a curve is proper.** For `f : X ⟶ S` proper and smooth
of relative dimension one, a scheme representing the relative effective Cartier divisors of degree
`d` is proper over `S`, provided the divisors of every lower degree form a representable functor.
-/
theorem isProper_of_representableBy_relativeEffectiveCartierDegreeSubfunctor (d : ℕ)
    (hd : ∀ n < d, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.IsRepresentable)
    {H : Over S} (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) :
    IsProper H.hom :=
  (smooth_and_isProper_of_representableBy d hd e).2

end Base

section Field

variable {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 g] [IsProper g]

/-- **The Hilbert scheme of points of a curve.** For a proper curve smooth of relative dimension
one over a field, the relative effective Cartier divisors of degree `d` form a representable functor
on all test schemes, in every degree. -/
instance isRepresentable_relativeEffectiveCartierDegreeSubfunctor (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.IsRepresentable :=
  have := Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper g d
  isRepresentable_of_natIso _ (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor g d)

/-- **The scheme of effective divisors of a curve has dimension `d`.** Over a field `k`, a scheme
representing the relative effective Cartier divisors of degree `d` on a proper curve smooth of
relative dimension one is smooth of relative dimension `d` over `k`. -/
theorem smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor
    (d : ℕ) {H : Over (Spec (.of k))}
    (e : (relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.RepresentableBy H) :
    SmoothOfRelativeDimension d H.hom := by
  induction d generalizing H with
  | zero =>
    have := isIso_hom_of_representableBy_relativeEffectiveCartierDegreeSubfunctor_zero e
    infer_instance
  | succ d ih =>
    let e₀ := (relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.representableBy
    let D := (relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.reprX
    have := ih e₀
    have := SmoothOfRelativeDimension.smooth d D.hom
    have := isProper_of_representableBy_relativeEffectiveCartierDegreeSubfunctor d
      (fun _ _ ↦ inferInstance) e₀
    have := smooth_of_representableBy_relativeEffectiveCartierDegreeSubfunctor (d + 1)
      (fun _ _ ↦ inferInstance) e
    -- Point addition `p : Divᵈ ×_k C ⟶ Divᵈ⁺¹` is finite, flat and surjective, and its source
    -- is smooth of relative dimension `d + 1` and proper over `k`.
    let p := (e₀.effectiveCartierAddition e).left
    let Z := D ⊗ Over.mk g
    have hZhom : Z.hom = pullback.fst D.hom g ≫ D.hom := Over.tensorObj_hom D (Over.mk g)
    have : IsProper Z.hom := hZhom ▸ inferInstance
    have hZ : SmoothOfRelativeDimension (d + 1) Z.hom := by
      rw [hZhom, add_comm]
      infer_instance
    have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
    rw [smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq] at hZ ⊢
    refine ⟨inferInstance, fun y hy ↦ ?_⟩
    -- A closed point `x` of the closed fibre of `p` over `y` has the same local dimension.
    obtain ⟨x₀, hx₀⟩ := p.surjective y
    obtain ⟨x, hx, hxc⟩ := (hy.preimage p.continuous).exists_closed_singleton
      ⟨x₀, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hx₀)⟩
    rw [← Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx),
      ← p.ringKrullDim_stalk_eq_of_flat_of_locallyQuasiFinite x]
    exact hZ.2 x hxc

end Field

end TauCeti.AlgebraicGeometry
