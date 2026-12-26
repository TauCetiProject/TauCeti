/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible.Derived
import TauCeti.AlgebraicGeometry.Sites.Etale.LocallyConstant.Opens
import TauCeti.Topology.LocallyClosed

/-!
# Generic lissity of constructible étale sheaves

Let `X` be a scheme and `Λ` a ring. A constructible étale sheaf of `Λ`-modules on `X` is finite
lisse on a dense open of `X`. An object `K` of `Dᵇ_c(X, Λ)` has only finitely many nonzero
cohomology sheaves, so there is one dense open on which all of them are finite lisse, that is, on
which `K` is a lisse complex.

There is no hypothesis on `X`. If `X` is irreducible then an open is dense if and only if it is
nonempty, if and only if it contains the generic point, so these results say that a constructible
sheaf is lisse near the generic point of an irreducible scheme. The open need not be `X`: the
extension by zero of `Λ` from `𝔾_m` to `𝔸¹` is constructible and not lisse
(`TauCeti/Examples/AlgebraicGeometry/Sites/Etale/ExtensionByZero.lean`).

On an affine open, the sheaf is finite lisse on the strata of a finite stratification by locally
closed subschemes. The union of the interiors of the strata is dense
(`TauCeti.subset_closure_iUnion_interior_of_isLocallyClosed`), and the sheaf is finite lisse on the
interior of each stratum. Since the strata carry arbitrary scheme structures, and `X` need not be
reduced, the last point uses the topological invariance of the small étale site for thickenings
(`CategoryTheory.Sheaf.IsLocallyConstantIn.smallEtalePullback_ι_of_subset_range`).

## Main results

* `CategoryTheory.Sheaf.IsConstructibleOn.exists_le_isFiniteLisse`: a sheaf constructible on an open
  `U` is finite lisse on an open `V ≤ U` dense in `U`.
* `AlgebraicGeometry.Scheme.exists_dense_isFiniteLisse_of_constructibleSheaf`: a constructible sheaf
  is finite lisse on a dense open.
* `AlgebraicGeometry.Scheme.exists_dense_isFiniteLisse_homology_of_boundedConstructible` and
  `AlgebraicGeometry.Scheme.exists_dense_isLisse_of_boundedConstructible`: the cohomology sheaves of
  an object of `Dᵇ_c(X, Λ)` are all finite lisse on one dense open, and its restriction to some
  dense open is a lisse complex.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IX, §2.
* The Stacks Project, Section 59.71, Constructible sheaves.
-/

public section

universe w w' u

open CategoryTheory Limits DerivedCategory AlgebraicGeometry Scheme

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} {Λ : Type u} [Ring Λ]
  {F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)} {U : X.Opens}

/-- A sheaf constructible on an open `U` is finite lisse on an open contained in `U` and dense in
`U`. -/
theorem IsConstructibleOn.exists_le_isFiniteLisse (hF : F.IsConstructibleOn U) :
    ∃ V ≤ U, (U : Set X) ⊆ closure V ∧
      ((V.ι.smallEtalePullback (ModuleCat.{u} Λ)).obj F).IsFiniteLisse := by
  obtain ⟨S, hS⟩ := isConstructibleOn_iff.1 hF
  let V (i : S.ι) : X.Opens := ⟨interior (Set.range (S.f i)), isOpen_interior⟩
  refine ⟨⨆ i, V i, iSup_le fun i ↦ interior_subset.trans (S.range_subset i), ?_,
    (isLocallyConstantIn_smallEtalePullback_iSup_ι_iff V).2 fun i ↦
      (hS i).smallEtalePullback_ι_of_subset_range interior_subset⟩
  rw [TopologicalSpace.Opens.coe_iSup]
  exact TauCeti.subset_closure_iUnion_interior_of_isLocallyClosed
    (fun i ↦ (S.f i).isLocallyClosed_range) U.isOpen S.iUnion_range.ge

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {Λ : Type u} [Ring Λ]

/-- **Generic lissity of constructible sheaves.** A constructible étale sheaf of `Λ`-modules on a
scheme `X` is finite lisse on a dense open of `X`. -/
theorem exists_dense_isFiniteLisse_of_constructibleSheaf
    {F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)}
    (hF : X.constructibleSheaf Λ F) :
    ∃ V : X.Opens, Dense (V : Set X) ∧
      ((V.ι.smallEtalePullback (ModuleCat.{u} Λ)).obj F).IsFiniteLisse := by
  choose V _ hUV hV using fun U : X.affineOpens ↦
    (constructibleSheaf_iff.1 hF U U.property).exists_le_isFiniteLisse
  refine ⟨⨆ U, V U, fun x ↦ ?_, (Sheaf.isLocallyConstantIn_smallEtalePullback_iSup_ι_iff V).2 hV⟩
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  exact closure_mono (le_iSup V ⟨U, hU⟩) (hUV ⟨U, hU⟩ hxU)

section Derived

variable [HasDerivedCategory.{w} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  {K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))}

/-- **Generic lissity of cohomology sheaves.** For an object `K` of `Dᵇ_c(X, Λ)`, there is a dense
open of `X` on which all cohomology sheaves of `K` are finite lisse. -/
theorem exists_dense_isFiniteLisse_homology_of_boundedConstructible
    (hK : X.boundedConstructible Λ K) :
    ∃ V : X.Opens, Dense (V : Set X) ∧ ∀ n : ℤ,
      ((V.ι.smallEtalePullback (ModuleCat.{u} Λ)).obj
        ((homologyFunctor _ n).obj K)).IsFiniteLisse := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hK⟩ := boundedConstructible_iff.1 hK
  choose V hVd hV using fun n ↦ exists_dense_isFiniteLisse_of_constructibleSheaf (hK n)
  refine ⟨(Finset.Icc a b).inf V, ?_, fun n ↦ ?_⟩
  · refine Finset.inf_induction (p := fun W : X.Opens ↦ Dense (W : Set X)) dense_univ
      (fun W hW W' hW' ↦ ?_) fun n _ ↦ hVd n
    exact hW.inter_of_isOpen_left hW' W.isOpen
  by_cases hn : n ∈ Finset.Icc a b
  · exact (hV n).smallEtalePullback_ι_of_le (Finset.inf_le hn)
  have h₀ : IsZero ((homologyFunctor _ n).obj K) := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    obtain hn | hn := hn
    · exact isZero_of_isGE K a n hn
    · exact isZero_of_isLE K b n hn
  exact ObjectProperty.prop_of_isZero _ (Functor.map_isZero _ h₀)

/-- **Generic lissity in `Dᵇ_c`.** The restriction of an object of `Dᵇ_c(X, Λ)` to some dense open
of `X` is a lisse complex. -/
theorem exists_dense_isLisse_of_boundedConstructible
    [∀ V : X.Opens, HasDerivedCategory.{w'} (Sheaf (smallEtaleTopology V) (ModuleCat.{u} Λ))]
    (hK : X.boundedConstructible Λ K) :
    ∃ V : X.Opens, Dense (V : Set X) ∧ V.toScheme.isLisse Λ
      ((V.ι.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj K) := by
  obtain ⟨V, hVd, hV⟩ := exists_dense_isFiniteLisse_homology_of_boundedConstructible hK
  refine ⟨V, hVd, ?_⟩
  rw [isLisse_def]
  exact homologyIn_mapDerivedCategory_obj (P' := Sheaf.IsFiniteLisse)
    (P := fun G ↦ ((V.ι.smallEtalePullback (ModuleCat.{u} Λ)).obj G).IsFiniteLisse) _
    (fun _ h ↦ h) ((homologyIn_iff K).2 hV)

end Derived

end AlgebraicGeometry.Scheme
