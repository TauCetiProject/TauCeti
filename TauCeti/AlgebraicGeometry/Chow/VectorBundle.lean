/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth
import TauCeti.AlgebraicGeometry.Chow.AffineBundle
import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
import TauCeti.AlgebraicGeometry.Chow.PullbackSurjective
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Fiber
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.ZeroSection

/-!
# Pullback to a vector bundle

Let `X` be a quasi-compact scheme locally of finite type over a field `k`, and `E` a finite locally
free sheaf of constant rank `r` on `X`, with total space `p : 𝕍(E) = Spec_X (Sym E^∨) ⟶ X`
(`totalSpaceProj E`). The projection `p` is smooth of relative dimension `r`, so it has a flat
pullback `p^* : CH_m(X) → CH_{m+r}(𝕍(E))`, and this pullback is surjective
(`Chow.ChowGroup.flatPullback_totalSpaceProj_surjective`): every class on `𝕍(E)` is the class of the
pullback of a cycle on `X` (`Chow.cycleClass_comp_cyclesPullback_totalSpaceProj_surjective`). This
is Fulton, *Intersection Theory*, Proposition 1.9, for vector bundles.

The fibre of `p` over a point `y` of `X` is the affine space `𝔸ʳ_{κ(y)}`
(`totalSpaceFiberIso`), which is integral and has `CH_j(𝔸ʳ_{κ(y)}) = 0` for `j < r`
(`Chow.subsingleton_chowGroup_affineSpace_of_lt`). Surjectivity then follows from the criterion
`Chow.cycleClass_comp_cyclesPullback_surjective` for fibrations with such fibres.

For rank zero the projection is an isomorphism with inverse the zero section. In this case
flat pullback is bijective without quasi-compactness of the base.

## Main results

* `Chow.cycleClass_comp_cyclesPullback_totalSpaceProj_surjective`: every class in
  `CH_{m+r}(𝕍(E))` is the class of the pullback of an `m`-cycle on `X`.
* `Chow.ChowGroup.flatPullback_totalSpaceProj_surjective`: the flat pullback
  `p^* : CH_m(X) → CH_{m+r}(𝕍(E))` is surjective.
* `isIso_totalSpaceProj_of_rank_zero`: the projection of a rank-zero bundle is an isomorphism.
* `Chow.ChowGroup.flatPullback_totalSpaceProj_bijective_of_rank_zero`: its flat pullback is
  bijective, with inverse given by pushforward after identifying degrees.

Adapted in rank zero from the GromovWitten contributors' [Gysin.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/Gysin.lean#L108-L139)
and [BundleHomotopyInjectiveGlobal.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/BundleHomotopyInjectiveGlobal.lean#L432-L486)
under Apache 2.0.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [CompactSpace X] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank X r)
  [((totalSpaceScheme X).obj E.obj).left.Over (Spec (.of k))]
  [LocallyOfFiniteType (((totalSpaceScheme X).obj E.obj).left ↘ Spec (.of k))]
  [(totalSpaceProj E.obj).IsOver (Spec (.of k))]
  [IsLocallyNoetherian ((totalSpaceScheme X).obj E.obj).left]

/-- **Pullback to a vector bundle is surjective on cycle classes.** For a quasi-compact scheme `X`
locally of finite type over a field and a finite locally free sheaf `E` of constant rank `r` on
`X`, every class in `CH_{m+r}(𝕍(E))` is the class of the pullback of an `m`-cycle on `X` along the
projection `𝕍(E) ⟶ X`. -/
theorem cycleClass_comp_cyclesPullback_totalSpaceProj_surjective {m : ℤ} :
    Function.Surjective ((cycleClass (X := ((totalSpaceScheme X).obj E.obj).left)).comp
      (cyclesPullback k (totalSpaceProj E.obj) r (m := m))) := by
  let p := totalSpaceProj E.obj
  have : IsAffineHom p := ((totalSpaceScheme X).obj E.obj).prop
  have : CompactSpace ((totalSpaceScheme X).obj E.obj).left :=
    QuasiCompact.compactSpace_of_compactSpace p
  -- The fibre of `p` over `y` is the affine space `Spec κ(y)[ULift (Fin (rank_y E))]`.
  let i (y : X) : p.fiber y ≅
      Spec (.of (MvPolynomial (ULift.{u} (Fin (E.obj.rank y))) (X.residueField y))) :=
    (MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).mapIso (totalSpaceFiberIso E.obj y) ≪≫
      AffineSpace.SpecIso _ _
  have (y : X) : IsIntegral (p.fiber y) := IsIntegral.of_isIso (i y).inv
  refine cycleClass_comp_cyclesPullback_surjective k p r fun y j hj ↦ ?_
  have := subsingleton_chowGroup_affineSpace_of_lt (X.residueField y)
    (σ := ULift.{u} (Fin (E.obj.rank y))) (j := j) (by simpa [E.rank_apply] using hj)
  have := isLocallyNoetherian_of_isOpenImmersion (i y).hom
  exact (ChowGroup.equivOfIso (i y)).toEquiv.subsingleton

/-- **Flat pullback to a vector bundle is surjective** (Fulton, *Intersection Theory*,
Proposition 1.9). For a quasi-compact scheme `X` locally of finite type over a field and a finite
locally free sheaf `E` of constant rank `r` on `X`, the flat pullback
`p^* : CH_m(X) → CH_{m+r}(𝕍(E))` along the projection `p : 𝕍(E) ⟶ X` is surjective. -/
theorem ChowGroup.flatPullback_totalSpaceProj_surjective [IsLocallyNoetherian X] {m : ℤ} :
    Function.Surjective (ChowGroup.flatPullback k (totalSpaceProj E.obj) r (m := m)) := by
  intro a
  obtain ⟨α, rfl⟩ := cycleClass_comp_cyclesPullback_totalSpaceProj_surjective k E a
  exact ⟨cycleClass α, ChowGroup.flatPullback_cycleClass k _ r α⟩

end TauCeti.AlgebraicGeometry.Chow

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf.FixedRank X 0)

namespace Chow.ChowGroup

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsLocallyNoetherian X]
  [((totalSpaceScheme X).obj E.obj).left.Over (Spec (.of k))]
  [LocallyOfFiniteType (((totalSpaceScheme X).obj E.obj).left ↘ Spec (.of k))]
  [(totalSpaceProj E.obj).IsOver (Spec (.of k))]
  [IsLocallyNoetherian ((totalSpaceScheme X).obj E.obj).left]

/-- After identifying the degrees, pullback to a rank-zero bundle is inverse to pushforward
along its projection. -/
theorem pushforward_totalSpaceProj_flatPullback_of_rank_zero {m : ℤ} (a : ChowGroup X m) :
    let := isIso_totalSpaceProj_of_rank_zero E
    pushforward (totalSpaceProj E.obj) (flatPullback k (totalSpaceProj E.obj) 0 a) =
      congr (by simp) a := by
  let := isIso_totalSpaceProj_of_rank_zero E
  let p := totalSpaceProj E.obj
  let e := equivOfIso (asIso p) (k := m)
  have h (b : ChowGroup _ m) : restrict k p (e b) = b := by
    obtain ⟨β, rfl⟩ := cycleClass_surjective b
    rw [show e = equivOfIso (asIso p) from rfl, equivOfIso_apply,
      pushforward_cycleClass, restrict_cycleClass, ← cyclesMap_eq_cyclesPushforward k]
    exact congrArg cycleClass (cyclesRestrict_cyclesMap k p β)
  have he : restrict k p a = e.symm a := by
    simpa only [e.apply_symm_apply] using h (e.symm a)
  change pushforward p (flatPullback k p 0 a) = congr (by simp) a
  rw [flatPullback_eq_restrict, he, pushforward_congr]
  have ha : pushforward p (e.symm a) = a := by
    have h' := e.apply_symm_apply a
    rw [show e = equivOfIso (asIso p) from rfl, equivOfIso_apply] at h'
    exact h'
  exact congrArg (congr _) ha

/-- Homotopy invariance in rank zero, with no compactness condition on the base. -/
theorem flatPullback_totalSpaceProj_bijective_of_rank_zero {m : ℤ} :
    Function.Bijective (flatPullback k (totalSpaceProj E.obj) 0 (m := m)) := by
  let := isIso_totalSpaceProj_of_rank_zero E
  let p := totalSpaceProj E.obj
  let e := equivOfIso (asIso p) (k := m + (0 : ℕ))
  let c := congr (X := X) (show m = m + (0 : ℕ) by simp)
  have h : (e : _ → _) ∘ flatPullback k p 0 (m := m) = c := by
    funext a
    rw [Function.comp_apply, show e = equivOfIso (asIso p) from rfl, equivOfIso_apply]
    exact pushforward_totalSpaceProj_flatPullback_of_rank_zero E k a
  exact (e.bijective.of_comp_iff' _).mp (h.symm ▸ c.bijective)

end Chow.ChowGroup

end TauCeti.AlgebraicGeometry
