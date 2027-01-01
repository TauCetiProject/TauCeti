/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.Algebra.MonoidAlgebra.Adjoin
import TauCeti.LinearAlgebra.Eigenspace.Character
import TauCeti.LinearAlgebra.Eigenspace.Intertwining
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Joint generalized eigenspaces of a representation

Let `ρ` be a representation of a monoid `G` on an `R`-module `V`, and let `χ : G →* R` be a
character. The joint generalized eigenspace `⨅ g, End.maxGenEigenspace (ρ g) (χ g)` consists of the
vectors killed by a power of `ρ g - χ g` for every `g`. Here `V` may be infinite-dimensional and `G`
need not be finitely generated.

If `R` is a domain and `V` is torsion-free, these submodules are independent for distinct
characters, by `iSupIndep.iInf` and `Module.End.independent_maxGenEigenspace`. Now let `R` be a
field, let the operators `ρ g` commute with each other, and let every orbit span a
finite-dimensional space. If the generalized eigenspaces of each `ρ g` span `V`, as they do over an
algebraically closed field, then the joint generalized eigenspaces span `V`.

The counterpart for a representation of an algebra is `AlgHom.maxGenCharSpace`, in
`TauCeti/LinearAlgebra/Eigenspace/Character.lean`. For generalized weight spaces after an extension
of the coefficients, see `Representation.genWeightSpace`, in
`TauCeti/RepresentationTheory/GenWeightSpace.lean`.

## Main results

* `Representation.IsGFinite.mem_iSup_maxGenEigenspace`: over an algebraically closed field, a vector
  with finite-dimensional orbit span is a sum of generalized eigenvectors of each operator.
* `Representation.iSup_inf_iInf_maxGenEigenspace_eq_of_isGFinite`: a stable submodule on which
  commuting operators are triangularizable and have finite-dimensional orbit spans is the sum of its
  intersections with the joint generalized eigenspaces.
-/

public section

open Module

namespace Representation

/-- Over an algebraically closed field, a vector whose orbit under a representation `ρ` spans a
finite-dimensional space is a sum of generalized eigenvectors of each operator `ρ g`. -/
theorem IsGFinite.mem_iSup_maxGenEigenspace {k G V : Type*} [Field k] [IsAlgClosed k] [Monoid G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} {v : V} (hv : ρ.IsGFinite v) (g : G) :
    v ∈ ⨆ μ, End.maxGenEigenspace (ρ g) μ := by
  obtain ⟨W, _, hvW⟩ := (ρ.isGFinite_iff_exists_subrepresentation v).1 hv
  simpa using End.range_le_biSup_maxGenEigenspace_of_comp_eq (S := Set.univ)
    (W.subtype.isIntertwining' g).symm (fun _ _ ↦ Set.mem_univ _) ⟨⟨v, hvW⟩, rfl⟩

/-- **Decomposition into generalized characters.** Let `G` act on a vector space by commuting
operators, and let `p` be a stable submodule in which every orbit spans a finite-dimensional space.
Suppose that every vector of `p` is a sum of generalized eigenvectors of each operator. Over an
algebraically closed field this is automatic, by
`Representation.IsGFinite.mem_iSup_maxGenEigenspace`. Then `p` is the sum of its intersections with
the joint generalized eigenspaces of the characters of `G`. -/
theorem iSup_inf_iInf_maxGenEigenspace_eq_of_isGFinite {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (hρ : ∀ g h, Commute (ρ g) (ρ h)) {p : Submodule k V} (hp : ∀ g, ∀ v ∈ p, ρ g v ∈ p)
    (hfin : ∀ v ∈ p, ρ.IsGFinite v) (htri : ∀ g, p ≤ ⨆ μ, End.maxGenEigenspace (ρ g) μ) :
    ⨆ χ : G →* k, p ⊓ ⨅ g, End.maxGenEigenspace (ρ g) (χ g) = p := by
  refine le_antisymm (iSup_le fun _ ↦ inf_le_left) fun v hv ↦ ?_
  obtain ⟨W, hW, hWp, hvW⟩ : ∃ W : Subrepresentation ρ, FiniteDimensional k W.toSubmodule ∧
      W.toSubmodule ≤ p ∧ v ∈ W.toSubmodule :=
    ⟨ρ.cyclicSubrepresentation v, by
      rw [toSubmodule_cyclicSubrepresentation]; exact (ρ.isGFinite_iff v).1 (hfin v hv),
      cyclicSubrepresentation_le_iff (σ := ⟨p, fun g _ hw ↦ hp g _ hw⟩).2 hv,
      mem_cyclicSubrepresentation_self v⟩
  have hc (g h : G) : Commute (W.toRepresentation g) (W.toRepresentation h) :=
    LinearMap.ext fun w ↦ Subtype.ext congr($(hρ g h) (w : V))
  have heig (g : G) (μ : k) : End.maxGenEigenspace (W.toRepresentation g) μ =
      (End.maxGenEigenspace (ρ g) μ).comap W.toSubmodule.subtype :=
    TauCeti.genEigenspace_eq_comap_of_intertwine W.toSubmodule.injective_subtype
      (fun w ↦ by simp) μ ⊤
  -- The operators are triangularizable on `W`, which contains the components of its vectors.
  have htriW (g : G) : ⨆ μ, End.maxGenEigenspace (W.toRepresentation g) μ = ⊤ := by
    refine eq_top_iff.2 fun w _ ↦ ?_
    obtain ⟨m, hm, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (htri g (hWp w.property))
    rw [Finsupp.sum] at hs
    have hmW (μ : m.support) : m μ ∈ W.toSubmodule :=
      W.toSubmodule.mem_of_sum_mem_maxGenEigenspace (W.apply_mem_toSubmodule g)
        Function.injective_id.injOn (fun μ _ ↦ hm μ) (hs ▸ w.property) μ.property
    have hw : w = ∑ μ : m.support, ⟨m μ, hmW μ⟩ := Subtype.ext <| by
      simpa [Finset.sum_attach m.support m] using hs.symm
    rw [hw]
    exact Submodule.sum_mem _ fun μ _ ↦ Submodule.mem_iSup_of_mem μ.val (heig g μ ▸ hm μ)
  -- Decompose `W` as a module over the monoid algebra, whose characters are those of `G`.
  have hcA (a b : MonoidAlgebra k G) := commute_asAlgebraHom_of_forall_commute W.toRepresentation
    (fun g ↦ (commute_asAlgebraHom_of_forall_commute _ (hc g) a).symm) b
  have htop := AlgHom.iSup_maxGenCharSpace_eq_top W.toRepresentation.asAlgebraHom hcA <|
    AlgHom.iSup_maxGenEigenspace_apply_eq_top_of_adjoin_eq_top _ hcA
      (MonoidAlgebra.adjoin_image_of_eq_top Submonoid.closure_univ) <| by
        rintro _ ⟨g, -, rfl⟩
        rw [asAlgebraHom_of, htriW]
  have hv' := Submodule.mem_map_of_mem (f := W.toSubmodule.subtype)
    (htop.ge (Submodule.mem_top (x := ⟨v, hvW⟩)))
  rw [Submodule.map_iSup] at hv'
  refine (iSup_le fun χ ↦ ?_ : _ ≤ ⨆ χ : G →* k, p ⊓ ⨅ g, End.maxGenEigenspace (ρ g) (χ g)) hv'
  refine le_iSup_of_le ((MonoidAlgebra.lift k k G).symm χ) <| Submodule.map_le_iff_le_comap.2 <|
    fun w hw ↦ ⟨hWp w.property, (Submodule.mem_iInf _).2 fun g ↦ ?_⟩
  have hg := W.toRepresentation.asAlgebraHom.maxGenCharSpace_le χ (MonoidAlgebra.single g 1) hw
  rwa [asAlgebraHom_single_one, heig] at hg

end Representation
