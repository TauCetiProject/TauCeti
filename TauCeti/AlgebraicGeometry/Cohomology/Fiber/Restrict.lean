/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Fibre cohomology on affine charts

The fibre cohomology finranks of the pullback of a quasi-coherent sheaf to the preimage
of an affine open agree with those of the original family. The chart is the canonical
`preimageOverAffineOpen`; the comparison uses `IsPullback.fiberCohomologyFinrank_baseChange`.
The same comparison computes the finrank using the concrete fibre over the ideal residue field.
For proper families over a locally Noetherian base with finitely presented coefficients that are
base-flat over an affine open, the preimage of this open has a Noetherian chart ring, is compact
and separated, has base-flat coefficient stalks and has finite cohomology in every degree. If the
cohomology in some degree vanishes on all the fibres over the affine open, it therefore vanishes on
the preimage
(`AlgebraicGeometry.Scheme.Hom.subsingleton_cohomology_pullback_preimage_of_isAffineOpen`).
If the cohomology in degree `n + 1` vanishes on the fibres at the points closed in the affine open,
the cohomology in degree `n` on the preimage commutes with every extension of the chart ring
(`AlgebraicGeometry.Scheme.Hom.bijective_cohomologyBaseChange_preimageOverAffineOpen`).
If the first cohomology vanishes on the fibres at the points closed in the affine open, the zeroth
cohomology on the preimage is finite projective over the chart ring
(`finite_projective_cohomology_zero_of_subsingletonCohomologyAtChartClosedPoints`), and the sections
over the preimage are projective
(`projective_sections_preimage_of_subsingletonCohomologyAtChartClosedPoints`).

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, III.12.8–III.12.11.
* D. Mumford, *Abelian Varieties*, Tata Institute, 1970, §5.
-/

public section

noncomputable section

open CategoryTheory Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

variable {U : S.Opens} (hU : IsAffineOpen U)

variable [QuasiCompact f] [QuasiSeparated f] (M : X.Modules) [M.IsQuasicoherent]

/-- The fibre cohomology finranks of the pullback of `M` over an affine open `U` are those of
`M` at the corresponding points of `U`. -/
theorem fiberCohomologyFinrank_pullback_preimageOverAffineOpen (n : ℕ) (q : Spec (.of Γ(S, U))) :
    letI := f.preimageOverAffineOpen hU
    Scheme.Modules.fiberCohomologyFinrank ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M)
        ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) n q =
      Scheme.Modules.fiberCohomologyFinrank M f n (hU.fromSpec q) := by
  rw [f.preimageOverAffineOpen_over hU]
  exact (hU.isPullback_morphismRestrict_isoSpec f).fiberCohomologyFinrank_baseChange M n q

/-- Compute the fibre cohomology finrank at a point of an affine open on the concrete fibre
over the residue field of the corresponding prime of the chart ring. -/
theorem fiberCohomologyFinrank_eq_finrank_cohomology_pullback_preimageOverAffineOpen (n : ℕ)
    (p : PrimeSpectrum Γ(S, U)) :
    letI := f.preimageOverAffineOpen hU
    Scheme.Modules.fiberCohomologyFinrank M f n (hU.fromSpec p) =
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst
          ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)))
          (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField))))).obj
            ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M)) n) := by
  let := f.preimageOverAffineOpen hU
  have : QuasiCompact ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) := by
    rw [f.preimageOverAffineOpen_over hU]
    infer_instance
  have : QuasiSeparated ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U))) := by
    rw [f.preimageOverAffineOpen_over hU]
    infer_instance
  rw [← fiberCohomologyFinrank_pullback_preimageOverAffineOpen f hU M n p]
  exact Scheme.Modules.fiberCohomologyFinrank_eq_finrank_cohomology_pullback _ p n

/-- On the preimage of an affine open `U` of a locally Noetherian base, properness and finitely
presented coefficients with base-flat stalks at the points over `U` give a Noetherian chart ring, a
compact separated scheme, flat pulled-back coefficient stalks and finite cohomology in every
degree. -/
theorem isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S]
    (M : X.Modules) [M.IsFinitePresentation] {U : S.Opens} (hU : IsAffineOpen U)
    (hM : ∀ x : X, f x ∈ U →
      letI : Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x)) :
    let R := Γ(S, U)
    let W := f ⁻¹ᵁ U
    let := f.preimageOverAffineOpen hU
    let N := (Scheme.Modules.pullback W.ι).obj M
    IsNoetherianRing R ∧ CompactSpace W ∧ W.toScheme.IsSeparated ∧
      (∀ x, Module.Flat R (N.presheaf.stalk x)) ∧
      ∀ i, Module.Finite R (Cohomology N i) := by
  dsimp only
  let := f.preimageOverAffineOpen hU
  have : IsAffine U.toScheme := hU
  exact ⟨IsLocallyNoetherian.component_noetherian ⟨U, hU⟩,
    isCompact_iff_compactSpace.mp (f.isCompact_preimage hU.isCompact),
    Scheme.IsSeparated.of_isSeparated (f ∣_ U),
    fun x ↦ (M.flat_stalk_iff_flat_stalk_pullback_preimageOverAffineOpen f hU x).mp
      (hM _ x.property),
    f.finite_cohomology_preimageOverAffineOpen M hU⟩

/-- **Base change over an affine open below fibrewise vanishing.** Let `f` be proper to a locally
Noetherian scheme, `U` an affine open of the base and `M` a finitely presented sheaf whose stalks at
the points over `U` are base-flat. If `Hⁿ⁺¹` vanishes on the fibres over the points closed in `U`,
then the degree `n` cohomology of `M` on `f⁻¹ U` commutes with every extension of `Γ(S, U)`. -/
theorem bijective_cohomologyBaseChange_preimageOverAffineOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S]
    (M : X.Modules) [M.IsFinitePresentation] {U : S.Opens} (hU : IsAffineOpen U) (n : ℕ)
    (hM : ∀ x : X, f x ∈ U →
      letI : Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))
    (h : f.SubsingletonCohomologyAtChartClosedPoints M hU (n + 1))
    {R' : Type u} [CommRing R'] [Algebra Γ(S, U) R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {j : Y ⟶ (f ⁻¹ᵁ U).toScheme} (H : letI := f.preimageOverAffineOpen hU
      IsPullback j (Y ↘ Spec (.of R')) ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(S, U)))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) R')))) :
    letI := f.preimageOverAffineOpen hU
    Function.Bijective (TauCeti.AlgebraicGeometry.cohomologyBaseChange H.toCommSq
      ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M) n) := by
  let := f.preimageOverAffineOpen hU
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hU hM
  exact Scheme.Modules.bijective_cohomologyBaseChange_of_forall_subsingleton_cohomology_succ_fiber
    _ hN hfin (fun I _ ↦
      (f.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
        M hU (n + 1) I).mp (h I)) H

/-- Let `f` be proper to a locally Noetherian scheme and `M` a coherent sheaf flat over the affine
open `U` of the base. If the degree `n` cohomology of `M` vanishes on the fibres over `U`, then
the degree `n` cohomology of the pullback of `M` to `f⁻¹ U` vanishes. -/
theorem subsingleton_cohomology_pullback_preimage_of_isAffineOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S]
    (M : X.Modules) [M.IsFinitePresentation] {U : S.Opens} (hU : IsAffineOpen U)
    (hM : ∀ x : X, f x ∈ U →
      letI : Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x)) (n : ℕ)
    (h : ∀ s ∈ U, Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n)) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M) n) := by
  let := f.preimageOverAffineOpen hU
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hU hM
  exact TauCeti.AlgebraicGeometry.subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber
    _ hN hfin fun I _ ↦
      (f.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
        M hU n I).mp (h _ (hU.range_fromSpec.le ⟨_, rfl⟩))

section ClosedPoints

open TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S]
  (M : X.Modules) [M.IsFinitePresentation] {U : S.Opens}
  (hM : ∀ x : X, f x ∈ U → letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))
  (hU : IsAffineOpen U) (h : f.SubsingletonCohomologyAtChartClosedPoints M hU 1)

include hM h

/-- **Zeroth cohomology over an affine open under vanishing on its closed fibres.** Let
`f : X ⟶ S` be a proper morphism to a locally Noetherian scheme, `U` an affine open of `S`, and `M`
a finitely presented sheaf of modules on `X` whose stalks at the points of `f⁻¹ U` are flat over
`S`. If `H¹(X_s, M_s) = 0` for every point `s` closed in `U`, then `H⁰(f⁻¹ U, M)` is a finite
projective module over `Γ(S, U)`. -/
theorem finite_projective_cohomology_zero_of_subsingletonCohomologyAtChartClosedPoints :
    letI := f.preimageOverAffineOpen hU
    Module.Finite Γ(S, U) (Cohomology ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M) 0) ∧
      Module.Projective Γ(S, U)
        (Cohomology ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M) 0) := by
  let := f.preimageOverAffineOpen hU
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      M hU hM
  exact ⟨hfin 0, projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber
    _ hN hfin (fun I _ ↦
      (f.subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField
        M hU 1 I).mp (h I))⟩

/-- **Sections over the preimage of an affine open under vanishing on its closed fibres.** Under the
hypotheses of `finite_projective_cohomology_zero_of_subsingletonCohomologyAtChartClosedPoints`, the
sections of `M` over `f⁻¹ U` form a projective module over `Γ(S, U)`, acting through `f`. -/
theorem projective_sections_preimage_of_subsingletonCohomologyAtChartClosedPoints :
    letI := Module.compHom Γ(M, f ⁻¹ᵁ U) (f.app U).hom
    Module.Projective Γ(S, U) Γ(M, f ⁻¹ᵁ U) := by
  let := f.preimageOverAffineOpen hU
  have :=
    (f.finite_projective_cohomology_zero_of_subsingletonCohomologyAtChartClosedPoints M hM hU h).2
  let := Module.compHom Γ(M, f ⁻¹ᵁ U) (f.app U).hom
  obtain ⟨e, -⟩ := M.exists_linearEquiv_pullbackSectionsLE_ι (f ⁻¹ᵁ U) (f.app U)
    (MulAction.compHom_smul_def (f.app U).hom.toMonoidHom) fun r t ↦ by
      rw [base_smul_globalSections, f.baseRingToGlobalSections_preimage hU, Scheme.Opens.ι_appLE]
      -- `topIso.inv` is by definition the same restriction map of the structure sheaf of `X`.
      rfl
  exact Module.Projective.of_equiv ((cohomologyZeroBaseLinearEquiv Γ(S, U) _ _).trans e.symm)

end ClosedPoints

end AlgebraicGeometry.Scheme.Hom
