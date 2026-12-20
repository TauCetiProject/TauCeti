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
import TauCeti.AlgebraicGeometry.Cohomology.Grauert
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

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

All these statements are local on `S`. Over an affine open `U ≅ Spec R` of `S` the restriction of
`f` is a proper morphism `f⁻¹ U ⟶ Spec R` with the fibres of `f` over the points of `U`
(`AlgebraicGeometry.Scheme.Hom.fiberCohomologyFinrank_restrict_of_isAffineOpen`), and the
restriction of `M` satisfies the hypotheses of the theorems over the Noetherian ring `R`: its
stalks are flat over `R` (`AlgebraicGeometry.Scheme.Hom.flat_stalk_restrict_of_isAffineOpen`) and
its cohomology is finitely generated
(`AlgebraicGeometry.Scheme.Hom.finite_cohomology_restrict_of_isAffineOpen`). The restriction of
`Rⁿ f_* M` to `U` is the sheaf associated with `Hⁿ(f⁻¹ U, M)`
(`AlgebraicGeometry.Scheme.Hom.higherDirectImageRestrictIso`,
`AlgebraicGeometry.Scheme.Hom.higherDirectImageRestrictInvIso` and
`AlgebraicGeometry.Scheme.Modules.tildeCohomologyIsoHigherDirectImage`). The theorems over `R` show
that this module is projective
(`TauCeti.AlgebraicGeometry.projective_cohomology_of_isLocallyConstant_finrank_cohomology_fiber`
and its degree-zero companions) or zero
(`TauCeti.AlgebraicGeometry.subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber`), and
the sheaf of a finite projective module is finite locally free
(`TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde`). This last step, over a single affine
open `U`, is `isFiniteLocallyFree_restrict_higherDirectImage_of_isAffineOpen_of_projective` in the
namespace `AlgebraicGeometry.Scheme.Hom`: if `Hⁿ(f⁻¹ U, M)` is projective over `Γ(S, U)`, then
`Rⁿ f_* M` is finite locally free on `U`.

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

/-- Over an affine open `U` of `S`, if `Hⁿ(f⁻¹ U, M)` is a projective `Γ(S, U)`-module, for the
structure of a scheme over `Spec Γ(S, U)` given by `f ∣_ U` and `U ≅ Spec Γ(S, U)`, then the
restriction of `Rⁿ f_* M` to `U` is finite locally free. -/
theorem isFiniteLocallyFree_restrict_higherDirectImage_of_isAffineOpen_of_projective {U : S.Opens}
    (hU : IsAffineOpen U) (n : ℕ)
    (h : letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
      Module.Projective Γ(S, U) (Cohomology (M.restrict (f ⁻¹ᵁ U).ι) n)) :
    isFiniteLocallyFree U.toScheme (((f.higherDirectImage n).obj M).restrict U.ι) := by
  let e := hU.isoSpec
  let g := f ∣_ U
  let N := M.restrict (f ⁻¹ᵁ U).ι
  let R := Γ(S, U)
  let : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of R)) := ⟨g ≫ e.hom⟩
  have : IsProper ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of R)) :=
    inferInstanceAs (IsProper (g ≫ e.hom))
  have : Module.Finite R (Cohomology N n) := finite_cohomology_restrict_of_isAffineOpen f hU M n
  -- Over `Spec R`, the higher direct image is the sheaf of the finite projective module `Hⁿ`.
  have hR : isFiniteLocallyFree (Spec (.of R))
      ((((f ⁻¹ᵁ U).toScheme ↘ Spec (.of R)).higherDirectImage n).obj N) :=
    (isFiniteLocallyFree (Spec (.of R))).prop_of_iso (N.tildeCohomologyIsoHigherDirectImage R n)
      (isFiniteLocallyFree_tilde (ModuleCat.of (CommRingCat.of R) (Cohomology N n)))
  -- Transport along `U ≅ Spec R`, then along the restriction of `Rⁿ f_*` to `U`.
  have hg : isFiniteLocallyFree U.toScheme ((g.higherDirectImage n).obj N) :=
    (isFiniteLocallyFree U.toScheme).prop_of_iso
      ((Scheme.Modules.restrictFunctorInvCompHomIso (asIso e.inv).symm).app _)
      (isFiniteLocallyFree_restrict (inv e.inv)
        ((isFiniteLocallyFree (Spec (.of R))).prop_of_iso
          ((g.higherDirectImageRestrictInvIso e n).app N).symm hR))
  exact (isFiniteLocallyFree U.toScheme).prop_of_iso
    ((f.higherDirectImageRestrictIso U n).app M).symm hg

variable (hM : ∀ x : X, letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
  Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))

/-- `Rⁿ f_* M` is finite locally free as soon as, over every affine open `U` of `S`, the module
`Hⁿ(f⁻¹ U, M)` is projective over `Γ(S, U)`. -/
private lemma isFiniteLocallyFree_higherDirectImage_of_forall_isAffineOpen (n : ℕ)
    (h : ∀ (U : S.Opens) (hU : IsAffineOpen U),
      letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
      Module.Projective Γ(S, U) (Cohomology (M.restrict (f ⁻¹ᵁ U).ι) n)) :
    isFiniteLocallyFree S ((f.higherDirectImage n).obj M) := by
  refine isFiniteLocallyFree_of_forall_exists_open _ fun s ↦ ?_
  obtain ⟨U, hU, hsU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top s)
  exact ⟨U, hsU,
    isFiniteLocallyFree_restrict_higherDirectImage_of_isAffineOpen_of_projective f M hU n (h U hU)⟩

omit [IsLocallyNoetherian S] in
/-- Over an affine open `U` of `S`, local constancy of the fibre cohomology finranks of `M` gives
local constancy of those of the restriction of `M` to `f⁻¹ U`, read on the concrete fibres over
the primes of `Γ(S, U)` that the theorems over a Noetherian ring use. -/
private lemma isLocallyConstant_finrank_cohomology_fiber_restrict {U : S.Opens}
    (hU : IsAffineOpen U) (n : ℕ)
    (h : IsLocallyConstant (fiberCohomologyFinrank M f n)) :
    letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
    IsLocallyConstant fun p : PrimeSpectrum Γ(S, U) ↦ Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField))))).obj
          (M.restrict (f ⁻¹ᵁ U).ι)) n) := by
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
  have : IsProper ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    inferInstanceAs (IsProper (f ∣_ U ≫ hU.isoSpec.hom))
  have h' : IsLocallyConstant fun p : PrimeSpectrum Γ(S, U) ↦
      fiberCohomologyFinrank M f n (hU.fromSpec p) :=
    h.comp_continuous hU.fromSpec.continuous
  convert h' using 2 with p
  rw [← fiberCohomologyFinrank_restrict_of_isAffineOpen f hU M n p]
  exact (fiberCohomologyFinrank_eq_finrank_cohomology_pullback _ p n).symm

omit [IsLocallyNoetherian S] in
/-- Over an affine open `U` of `S`, if the cohomology of `M` vanishes on every fibre of `f`, then
so does that of the restriction of `M` to `f⁻¹ U` on the concrete fibres over the maximal ideals of
`Γ(S, U)` that the theorems over a Noetherian ring use. -/
private lemma subsingleton_cohomology_fiber_restrict {U : S.Opens} (hU : IsAffineOpen U) (n : ℕ)
    (h : ∀ s : S, Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n))
    (I : Ideal Γ(S, U)) [I.IsMaximal] :
    letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
    Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst
      ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) I.ResidueField))))).obj
          (M.restrict (f ⁻¹ᵁ U).ι)) n) := by
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
  have : IsProper ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    inferInstanceAs (IsProper (f ∣_ U ≫ hU.isoSpec.hom))
  exact (subsingleton_cohomology_fiber_iff_cohomology_pullback _ ⟨I, inferInstance⟩ n).mp
    ((subsingleton_cohomology_fiber_restrict_iff_of_isAffineOpen f hU M n _).mpr (h _))

include hM in
/-- **Grauert's theorem over a locally Noetherian base.** Let `f : X ⟶ S` be a proper morphism to
a reduced locally Noetherian scheme and `M` a coherent sheaf on `X` that is flat over `S`, in that
each stalk `M_x` is flat over `𝒪_{S, f x}`. If the dimension `s ↦ dim_{κ(s)} Hⁿ(X_s, M_s)` of the
cohomology of `M` on the fibres of `f` is locally constant on `S`, then the higher direct image
`Rⁿ f_* M` is finite locally free. -/
theorem isFiniteLocallyFree_higherDirectImage_of_isLocallyConstant_fiberCohomologyFinrank
    [IsReduced S] (n : ℕ) (h : IsLocallyConstant (fiberCohomologyFinrank M f n)) :
    isFiniteLocallyFree S ((f.higherDirectImage n).obj M) := by
  refine isFiniteLocallyFree_higherDirectImage_of_forall_isAffineOpen f M n fun U hU ↦ ?_
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
  have : IsProper ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    inferInstanceAs (IsProper (f ∣_ U ≫ hU.isoSpec.hom))
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : CompactSpace (f ⁻¹ᵁ U) := isCompact_iff_compactSpace.1 (f.isCompact_preimage hU.isCompact)
  have : IsSeparated (terminal.from (f ⁻¹ᵁ U).toScheme) := by
    rw [← terminal.comp_from (f ∣_ U ≫ hU.isoSpec.hom)]
    infer_instance
  exact projective_cohomology_of_isLocallyConstant_finrank_cohomology_fiber _
    (flat_stalk_restrict_of_isAffineOpen f hU M hM)
    (finite_cohomology_restrict_of_isAffineOpen f hU M)
    (isLocallyConstant_finrank_cohomology_fiber_restrict f M hU n h)

include hM in
/-- **Direct images over a reduced locally Noetherian base.** Let `f : X ⟶ S` be a proper morphism
to a reduced locally Noetherian scheme and `M` a coherent sheaf on `X` that is flat over `S`. If
`s ↦ dim_{κ(s)} H¹(X_s, M_s)` is locally constant on `S`, then the direct image `f_* M` is finite
locally free. -/
theorem isFiniteLocallyFree_pushforward_of_isLocallyConstant_fiberCohomologyFinrank_one
    [IsReduced S] (h : IsLocallyConstant (fiberCohomologyFinrank M f 1)) :
    isFiniteLocallyFree S ((pushforward f).obj M) := by
  refine (isFiniteLocallyFree S).prop_of_iso (f.higherDirectImageZeroIso.app M)
    (isFiniteLocallyFree_higherDirectImage_of_forall_isAffineOpen f M 0 fun U hU ↦ ?_)
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
  have : IsProper ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    inferInstanceAs (IsProper (f ∣_ U ≫ hU.isoSpec.hom))
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : CompactSpace (f ⁻¹ᵁ U) := isCompact_iff_compactSpace.1 (f.isCompact_preimage hU.isCompact)
  have : IsSeparated (terminal.from (f ⁻¹ᵁ U).toScheme) := by
    rw [← terminal.comp_from (f ∣_ U ≫ hU.isoSpec.hom)]
    infer_instance
  exact projective_cohomology_zero_of_isLocallyConstant_finrank_cohomology_one_fiber _
    (flat_stalk_restrict_of_isAffineOpen f hU M hM)
    (finite_cohomology_restrict_of_isAffineOpen f hU M)
    (isLocallyConstant_finrank_cohomology_fiber_restrict f M hU 1 h)

include hM in
/-- **Direct images under fibrewise vanishing.** Let `f : X ⟶ S` be a proper morphism to a locally
Noetherian scheme, not necessarily reduced, and `M` a coherent sheaf on `X` that is flat over `S`.
If `H¹(X_s, M_s) = 0` on the fibre of `f` at every point `s` of `S`, then the direct image `f_* M`
is finite locally free. -/
theorem isFiniteLocallyFree_pushforward_of_forall_subsingleton_cohomology_one_fiber
    (h : ∀ s : S, Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) 1)) :
    isFiniteLocallyFree S ((pushforward f).obj M) := by
  refine (isFiniteLocallyFree S).prop_of_iso (f.higherDirectImageZeroIso.app M)
    (isFiniteLocallyFree_higherDirectImage_of_forall_isAffineOpen f M 0 fun U hU ↦ ?_)
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
  have : IsProper ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    inferInstanceAs (IsProper (f ∣_ U ≫ hU.isoSpec.hom))
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : CompactSpace (f ⁻¹ᵁ U) := isCompact_iff_compactSpace.1 (f.isCompact_preimage hU.isCompact)
  have : IsSeparated (terminal.from (f ⁻¹ᵁ U).toScheme) := by
    rw [← terminal.comp_from (f ∣_ U ≫ hU.isoSpec.hom)]
    infer_instance
  exact projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber _
    (flat_stalk_restrict_of_isAffineOpen f hU M hM)
    (finite_cohomology_restrict_of_isAffineOpen f hU M)
    (subsingleton_cohomology_fiber_restrict f M hU 1 h)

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
  have hU : IsAffineOpen U := hU
  let e := hU.isoSpec
  let N := M.restrict (f ⁻¹ᵁ U).ι
  let _ : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ e.hom⟩
  have : IsProper ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) :=
    inferInstanceAs (IsProper (f ∣_ U ≫ hU.isoSpec.hom))
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : CompactSpace (f ⁻¹ᵁ U) := isCompact_iff_compactSpace.1 (f.isCompact_preimage hU.isCompact)
  have : IsSeparated (terminal.from (f ⁻¹ᵁ U).toScheme) := by
    rw [← terminal.comp_from (f ∣_ U ≫ hU.isoSpec.hom)]
    infer_instance
  have : Subsingleton (Cohomology N n) :=
    subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber _
    (flat_stalk_restrict_of_isAffineOpen f hU M hM)
    (finite_cohomology_restrict_of_isAffineOpen f hU M)
      (subsingleton_cohomology_fiber_restrict f M hU n h)
  -- Over `Spec Γ(S, U)` the higher direct image vanishes; transport back along `U ≅ Spec Γ(S, U)`.
  have hz : IsZero ((((f ∣_ U).higherDirectImage n).obj N).restrict e.inv) :=
    (((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))).isZero_higherDirectImage_of_subsingleton_cohomology
      N n).of_iso (((f ∣_ U).higherDirectImageRestrictInvIso e n).app N)
  exact ((Scheme.Modules.restrictFunctor (inv e.inv)).map_isZero hz).of_iso
    ((Scheme.Modules.restrictFunctorInvCompHomIso (asIso e.inv).symm).app _).symm

end AlgebraicGeometry.Scheme.Hom
