/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.FiberVanishing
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
  namespace `AlgebraicGeometry.Scheme.Hom`.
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
local constancy of those of the restriction of `M` to `f⁻¹ U`, read on the concrete fibres over
the primes of `Γ(S, U)` that the theorems over a Noetherian ring use. -/
private lemma isLocallyConstant_finrank_cohomology_fiber_restrict {U : S.Opens}
    (hU : IsAffineOpen U) (n : ℕ)
    (h : IsLocallyConstant (fiberCohomologyFinrank M f n)) :
    letI := f.preimageOverAffineOpen hU
    IsLocallyConstant fun p : PrimeSpectrum Γ(S, U) ↦ Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField))))).obj
          ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M)) n) := by
  have h' : IsLocallyConstant fun p : PrimeSpectrum Γ(S, U) ↦
      fiberCohomologyFinrank M f n (hU.fromSpec p) :=
    h.comp_continuous hU.fromSpec.continuous
  convert h' using 2 with p
  let := f.preimageOverAffineOpen hU
  exact (f.fiberCohomologyFinrank_eq_finrank_cohomology_pullback_preimageOverAffineOpen
    hU M n p).symm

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
      M hU hM
  exact ⟨hfin n, projective_cohomology_of_isLocallyConstant_finrank_cohomology_fiber _ hN hfin
    (isLocallyConstant_finrank_cohomology_fiber_restrict f M hU n h)⟩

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
      M hU hM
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
  let N := (Scheme.Modules.pullback W.ι).obj M
  let := f.preimageOverAffineOpen hU
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hU hM
  have : Subsingleton (Cohomology N n) :=
    subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber _ hN hfin
      (fun I _ ↦ (f.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
        M hU n I).mp (h _))
  have : IsAffine U.toScheme := hU
  have : Subsingleton (Cohomology (M.restrict W.ι) n) :=
    (subsingleton_cohomology_congr ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app M) n).mpr
      inferInstance
  exact (f ∣_ U).isZero_higherDirectImage_of_subsingleton_cohomology (M.restrict W.ι) n

end AlgebraicGeometry.Scheme.Hom
