/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Universal
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Affine
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Rank
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Fiber.Vanishing
import TauCeti.AlgebraicGeometry.Cohomology.Grauert
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec

/-!
# Grauert's theorem over a locally Noetherian base

Let `f : X ⟶ S` be a proper morphism to a locally Noetherian scheme and `M` a coherent sheaf on
`X` that is flat over `S`: each stalk `M_x` is flat over the local ring `𝒪_{S, f x}`, acting
through the stalk map of `f`. Write `X_s = X ×_S Spec κ(s)` for the fibre `f.fiber s` and `M_s`
for the pullback of `M` to it.

* **Grauert's theorem.** If `S` is reduced and `s ↦ dim_{κ(s)} Hⁿ(X_s, M_s)` is locally constant,
  the higher direct image `Rⁿ f_* M` is finite locally free. This is
  `isFiniteLocallyFree_higherDirectImage_of_isLocallyConstant_fiberCohomologyFinrank`, in the
  namespace `AlgebraicGeometry.Scheme.Hom`. Moreover `Rⁿ f_* M` then commutes with every base change
  `S' ⟶ S` (`isIso_higherDirectImageBaseChange_app_of_isLocallyConstant_fiberCohomologyFinrank`),
  as does `Rⁿ⁻¹ f_* M`
  (`isIso_higherDirectImageBaseChange_app_of_isLocallyConstant_fiberCohomologyFinrank_succ`). For
  the inclusion of a point `s` this says that `Rⁿ f_* M ⊗ κ(s) ⟶ Hⁿ(X_s, M_s)` is an isomorphism, so
  the rank of `Rⁿ f_* M` at `s` is `dim_{κ(s)} Hⁿ(X_s, M_s)`
  (`rank_higherDirectImage_eq_of_isLocallyConstant_fiberCohomologyFinrank`).
* **Direct images.** If `S` is reduced and `s ↦ dim_{κ(s)} H¹(X_s, M_s)` is locally constant,
  then the direct image `f_* M` is finite locally free. Over an arbitrary, possibly nonreduced,
  locally Noetherian base the same holds as soon as `H¹(X_s, M_s) = 0` for every `s`; for a
  family of curves this says that fibrewise vanishing of `H¹` makes the direct image locally free.
  These are `isFiniteLocallyFree_pushforward_of_isLocallyConstant_fiberCohomologyFinrank_one` and
  `isFiniteLocallyFree_pushforward_of_forall_subsingleton_cohomology_one_fiber`, in the namespace
  `AlgebraicGeometry.Scheme.Hom`.
* **Fibrewise vanishing.** Over an arbitrary locally Noetherian base, if `Hⁿ(X_s, M_s) = 0` for
  every `s`, then `Rⁿ f_* M = 0`
  (`AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_of_forall_subsingleton_cohomology_fiber`).
  If `Hⁿ⁺¹(X_s, M_s) = 0` for every `s`, then the formation of `Rⁿ f_* M` commutes with every base
  change (`higherDirectImageCommutesWithBaseChange_of_forall_subsingleton_cohomology_succ_fiber`);
  for `n = 0` the rank of the direct image `f_* M` at `s` is therefore `dim_{κ(s)} H⁰(X_s, M_s)`
  (`rank_pushforward_eq_fiberCohomologyFinrank_of_forall_subsingleton_cohomology_one_fiber`).

All these statements are local on `S`. The affine chart uses `preimageOverAffineOpen` and
pullback of the coefficient sheaf. The comparison
`fiberCohomologyFinrank_pullback_preimageOverAffineOpen` identifies its fibre dimensions with the
original ones; the chart finiteness and flatness theorem supplies
the hypotheses over a Noetherian ring. Projectivity on the charts gives local freeness by
`isFiniteLocallyFree_higherDirectImage_of_finite_projective_cohomology`. For vanishing of first
cohomology the more general closed-point criterion on an affine cover applies directly.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Corollary III.12.9.
* D. Mumford, *Abelian Varieties*, §5, Corollary 2.
-/

public section

noncomputable section

open CategoryTheory Limits
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S]
  (M : X.Modules) [M.IsFinitePresentation]

variable (hM : ∀ x : X, letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
  Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))

omit [IsLocallyNoetherian S] in
/-- Over an affine open `U` of `S`, local constancy of the fibre cohomology finranks of `M` gives
local constancy of those of the restriction of `M` to `f⁻¹ U`, read at the primes of `Γ(S, U)`
that the theorems over a Noetherian ring use. -/
private lemma isLocallyConstant_finrank_cohomology_fiber_restrict {U : S.Opens}
    (hU : IsAffineOpen U) (n : ℕ)
    (h : IsLocallyConstant (fiberCohomologyFinrank M f n)) :
    letI := f.preimageOverAffineOpen hU
    IsLocallyConstant fun p : PrimeSpectrum Γ(S, U) ↦ fiberCohomologyFinrank
      ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M) ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) n
        p := by
  have h' : IsLocallyConstant fun p : PrimeSpectrum Γ(S, U) ↦
      fiberCohomologyFinrank M f n (hU.fromSpec p) :=
    h.comp_continuous hU.fromSpec.continuous
  convert h' using 2 with p
  exact f.fiberCohomologyFinrank_pullback_preimageOverAffineOpen hU M n p

include hM in
/-- **Grauert's theorem over a locally Noetherian base.** Let `f : X ⟶ S` be a proper morphism to
a reduced locally Noetherian scheme and `M` a coherent sheaf on `X` that is flat over `S`, in that
each stalk `M_x` is flat over `𝒪_{S, f x}`. If the dimension `s ↦ dim_{κ(s)} Hⁿ(X_s, M_s)` of the
cohomology of `M` on the fibres of `f` is locally constant on `S`, then the higher direct image
`Rⁿ f_* M` is finite locally free. -/
theorem isFiniteLocallyFree_higherDirectImage_of_isLocallyConstant_fiberCohomologyFinrank
    [IsReduced S] (n : ℕ) (h : IsLocallyConstant (fiberCohomologyFinrank M f n)) :
    isFiniteLocallyFree S ((f.higherDirectImage n).obj M) := by
  refine f.isFiniteLocallyFree_higherDirectImage_of_finite_projective_cohomology M n
    (fun U : S.affineOpens ↦ U.val) (fun U ↦ U.property) (iSup_affineOpens_eq_top S)
    fun ⟨U, hU⟩ ↦ ?_
  let := f.preimageOverAffineOpen hU
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hU fun x _ ↦ hM x
  exact ⟨hfin n, projective_cohomology_of_isLocallyConstant_finrank_cohomology_fiber _ hN hfin
    (isLocallyConstant_finrank_cohomology_fiber_restrict f M hU n h)⟩

section BaseChange

variable [IsReduced S] (n : ℕ) {S' X' : Scheme.{u}} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}

include hM in
/-- Base change for `Rⁿ f_* M` when the fibre cohomology in degree `n` or in degree `n + 1` has
locally constant dimension; the two cases are the next two theorems. -/
private lemma isIso_higherDirectImageBaseChange_app_of_isLocallyConstant_or
    (h : IsLocallyConstant (fiberCohomologyFinrank M f n) ∨
      IsLocallyConstant (fiberCohomologyFinrank M f (n + 1))) (H : IsPullback g' f' f g) :
    IsIso ((higherDirectImageBaseChange H.w n).app M) := by
  refine H.isIso_higherDirectImageBaseChange_app_of_forall_affineOpens n M
    (fun U : S.affineOpens ↦ U.val) (fun U ↦ U.property)
    (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)) fun ⟨U, hU⟩ V hV hVU ↦ ?_
  let := (g.appLE U V hVU).hom.toAlgebra
  let := f.preimageOverAffineOpen hU
  let := f'.preimageOverAffineOpen hV
  have H₀ := H.isPullback_resLE_preimage hU hV hVU
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hU fun x _ ↦ hM x
  exact h.elim
    (fun h ↦ bijective_cohomologyBaseChange_of_isLocallyConstant _ hN hfin
      (isLocallyConstant_finrank_cohomology_fiber_restrict f M hU n h) H₀)
    (fun h ↦ bijective_cohomologyBaseChange_of_isLocallyConstant_succ _ hN hfin
      (isLocallyConstant_finrank_cohomology_fiber_restrict f M hU (n + 1) h) H₀)

include hM in
/-- **Grauert's theorem: base change.** Let `f : X ⟶ S` be a proper morphism to a reduced locally
Noetherian scheme and `M` a coherent sheaf on `X` that is flat over `S`. If
`s ↦ dim_{κ(s)} Hⁿ(X_s, M_s)` is locally constant on `S`, then the base change map
`g^* Rⁿ f_* M ⟶ Rⁿ f'_* g'^* M` is an isomorphism for every morphism `g : S' ⟶ S`, where
`f' : X' ⟶ S'` is the base change of `f` and `g' : X' ⟶ X` the projection. -/
theorem isIso_higherDirectImageBaseChange_app_of_isLocallyConstant_fiberCohomologyFinrank
    (h : IsLocallyConstant (fiberCohomologyFinrank M f n)) (H : IsPullback g' f' f g) :
    IsIso ((higherDirectImageBaseChange H.w n).app M) :=
  f.isIso_higherDirectImageBaseChange_app_of_isLocallyConstant_or M hM n (.inl h) H

include hM in
/-- **Grauert's theorem: base change in the previous degree.** Let `f : X ⟶ S` be a proper morphism
to a reduced locally Noetherian scheme and `M` a coherent sheaf on `X` that is flat over `S`. If
`s ↦ dim_{κ(s)} Hⁿ⁺¹(X_s, M_s)` is locally constant on `S`, then `Rⁿ f_* M` commutes with every base
change `g : S' ⟶ S`. -/
theorem isIso_higherDirectImageBaseChange_app_of_isLocallyConstant_fiberCohomologyFinrank_succ
    (h : IsLocallyConstant (fiberCohomologyFinrank M f (n + 1))) (H : IsPullback g' f' f g) :
    IsIso ((higherDirectImageBaseChange H.w n).app M) :=
  f.isIso_higherDirectImageBaseChange_app_of_isLocallyConstant_or M hM n (.inr h) H

include hM in
/-- **Grauert's theorem: the rank.** Under the hypotheses of
`isFiniteLocallyFree_higherDirectImage_of_isLocallyConstant_fiberCohomologyFinrank`, the rank of the
finite locally free sheaf `Rⁿ f_* M` at `s` is `dim_{κ(s)} Hⁿ(X_s, M_s)`. -/
theorem rank_higherDirectImage_eq_of_isLocallyConstant_fiberCohomologyFinrank
    (h : IsLocallyConstant (fiberCohomologyFinrank M f n)) (s : S) :
    FiniteLocallyFreeSheaf.rank ⟨(f.higherDirectImage n).obj M,
      f.isFiniteLocallyFree_higherDirectImage_of_isLocallyConstant_fiberCohomologyFinrank
        M hM n h⟩ s = fiberCohomologyFinrank M f n s :=
  f.rank_higherDirectImage_eq_fiberCohomologyFinrank M n s _
    (f.isIso_higherDirectImageBaseChange_app_of_isLocallyConstant_fiberCohomologyFinrank M hM n h
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)))

end BaseChange

include hM in
/-- **Direct images over a reduced locally Noetherian base.** Let `f : X ⟶ S` be a proper morphism
to a reduced locally Noetherian scheme and `M` a coherent sheaf on `X` that is flat over `S`. If
`s ↦ dim_{κ(s)} H¹(X_s, M_s)` is locally constant on `S`, then the direct image `f_* M` is finite
locally free. -/
theorem isFiniteLocallyFree_pushforward_of_isLocallyConstant_fiberCohomologyFinrank_one
    [IsReduced S] (h : IsLocallyConstant (fiberCohomologyFinrank M f 1)) :
    isFiniteLocallyFree S ((pushforward f).obj M) := by
  refine (isFiniteLocallyFree S).prop_of_iso (f.higherDirectImageZeroIso.app M)
    (f.isFiniteLocallyFree_higherDirectImage_of_finite_projective_cohomology M 0
      (fun U : S.affineOpens ↦ U.val) (fun U ↦ U.property) (iSup_affineOpens_eq_top S)
      fun ⟨U, hU⟩ ↦ ?_)
  let := f.preimageOverAffineOpen hU
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hU fun x _ ↦ hM x
  exact ⟨hfin 0, projective_cohomology_zero_of_isLocallyConstant_finrank_cohomology_one_fiber
    _ hN hfin (isLocallyConstant_finrank_cohomology_fiber_restrict f M hU 1 h)⟩

include hM in
/-- **Direct images under fibrewise vanishing.** Let `f : X ⟶ S` be a proper morphism to a locally
Noetherian scheme, not necessarily reduced, and `M` a coherent sheaf on `X` that is flat over `S`.
If `H¹(X_s, M_s) = 0` on the fibre of `f` at every point `s` of `S`, then the direct image `f_* M`
is finite locally free. -/
theorem isFiniteLocallyFree_pushforward_of_forall_subsingleton_cohomology_one_fiber
    (h : ∀ s : S, Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) 1)) :
    isFiniteLocallyFree S ((pushforward f).obj M) := by
  exact f.isFiniteLocallyFree_pushforward_of_subsingletonCohomologyAtChartClosedPoints M
    (fun U : S.affineOpens ↦ U.val) (fun U ↦ U.property) (iSup_affineOpens_eq_top S) hM
    (fun _ _ _ ↦ h _)

/-- **The rank of the direct image under fibrewise vanishing.** With the hypotheses of
`isFiniteLocallyFree_pushforward_of_forall_subsingleton_cohomology_one_fiber`, the rank of `f_* M`
at `s` is `dim_{κ(s)} H⁰(X_s, M_s)`. -/
theorem rank_pushforward_eq_fiberCohomologyFinrank_of_forall_subsingleton_cohomology_one_fiber
    (h : ∀ s : S, Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) 1))
    (s : S) :
    FiniteLocallyFreeSheaf.rank ⟨(pushforward f).obj M,
      f.isFiniteLocallyFree_pushforward_of_forall_subsingleton_cohomology_one_fiber M hM h⟩ s =
        fiberCohomologyFinrank M f 0 s := by
  let U := fun V : S.affineOpens ↦ V.val
  have hU : ∀ i, IsAffineOpen (U i) := fun i ↦ i.property
  have h₁ : ∀ i, f.SubsingletonCohomologyAtChartClosedPoints M (hU i) 1 := fun _ _ _ ↦ h _
  let F : FiniteLocallyFreeSheaf S := ⟨(pushforward f).obj M,
    f.isFiniteLocallyFree_pushforward_of_forall_subsingleton_cohomology_one_fiber M hM h⟩
  exact f.rank_eq_of_pushforward_iso_of_subsingletonCohomologyAtChartClosedPoints M U hU
    (iSup_affineOpens_eq_top S) hM h₁
    (Q := F) (Iso.refl _) s

include hM in
/-- **Base change below fibrewise vanishing.** Let `f : X ⟶ S` be a proper morphism to a locally
Noetherian scheme, not necessarily reduced, and `M` a coherent sheaf on `X` that is flat over `S`.
If `Hⁿ⁺¹(X_s, M_s) = 0` on the fibre of `f` at every point `s` of `S`, then the formation of
`Rⁿ f_* M` commutes with every base change `S' ⟶ S`, where `S'` need not be locally Noetherian. -/
theorem higherDirectImageCommutesWithBaseChange_of_forall_subsingleton_cohomology_succ_fiber (n : ℕ)
    (h : ∀ s : S, Subsingleton
      (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) (n + 1))) :
    f.HigherDirectImageCommutesWithBaseChange M n :=
  (f.higherDirectImageCommutesWithBaseChange_iff M n).2 fun _ _ _ _ g H ↦
    f.isIso_higherDirectImageBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints_succ M
      (fun U : S.affineOpens ↦ U.val) (fun U ↦ U.property) (fun _ x _ ↦ hM x) n (fun _ _ _ ↦ h _)
      (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)) H

include hM in
/-- **Higher direct images under fibrewise vanishing.** Let `f : X ⟶ S` be a proper morphism to a
locally Noetherian scheme, not necessarily reduced, and `M` a coherent sheaf on `X` that is flat
over `S`. If `Hⁿ(X_s, M_s) = 0` on the fibre of `f` at every point `s` of `S`, then
`Rⁿ f_* M = 0`. -/
theorem isZero_higherDirectImage_of_forall_subsingleton_cohomology_fiber (n : ℕ)
    (h : ∀ s : S, Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n)) :
    IsZero ((f.higherDirectImage n).obj M) := by
  refine (f.isZero_higherDirectImage_iff_of_iSup_eq_top (fun U : S.affineOpens ↦ U.val)
    (iSup_affineOpens_eq_top S) M n).mpr fun ⟨U, hU⟩ ↦ ?_
  let W := f ⁻¹ᵁ U
  have : IsAffine U.toScheme := hU
  have : Subsingleton (Cohomology (M.restrict W.ι) n) :=
    (subsingleton_cohomology_congr ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app M) n).mpr
      (f.subsingleton_cohomology_pullback_preimage_of_isAffineOpen M hU (fun x _ ↦ hM x) n
        fun s _ ↦ h s)
  exact (f ∣_ U).isZero_higherDirectImage_of_subsingleton_cohomology (M.restrict W.ι) n

end AlgebraicGeometry.Scheme.Hom
