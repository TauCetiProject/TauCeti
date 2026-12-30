/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RepresentationTheory.GFinite
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Algebra.Algebra.Hom.Interpolation
import TauCeti.LinearAlgebra.Eigenspace.Character
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Joint generalized eigenspaces of a representation

Let `ρ` be a representation of a monoid `G` on an `R`-module `V`, and let `χ : G →* R` be a
character. The joint generalized eigenspace `⨅ g, End.maxGenEigenspace (ρ g) (χ g)` consists of the
vectors killed by a power of `ρ g - χ g` for every `g`. Here `V` may be infinite-dimensional and `G`
need not be finitely generated.

If `R` is a domain and `V` is torsion-free, these submodules are independent for distinct
characters. If `R` is an algebraically closed field, the operators `ρ g` commute and every orbit
spans a finite-dimensional space, then they also span `V`.

The counterpart for a representation of an algebra is `AlgHom.maxGenCharSpace`, in
`TauCeti/LinearAlgebra/Eigenspace/Character.lean`. For generalized weight spaces after an extension
of the coefficients, see `Representation.genWeightSpace`, in
`TauCeti/RepresentationTheory/GenWeightSpace.lean`.

## Main results

* `Representation.iSupIndep_iInf_maxGenEigenspace`: the joint generalized eigenspaces for distinct
  characters are independent.
* `Representation.iSup_inf_iInf_maxGenEigenspace_eq_of_isGFinite`: over an algebraically closed
  field, a stable submodule on which commuting operators have finite-dimensional orbit spans is the
  sum of its intersections with the joint generalized eigenspaces.
-/

public section

open Module

namespace Representation

/-- The joint generalized eigenspaces of a representation for distinct characters are independent.
The operators `ρ g` need not commute. -/
theorem iSupIndep_iInf_maxGenEigenspace {R G V : Type*} [CommRing R] [IsDomain R] [Monoid G]
    [AddCommGroup V] [Module R V] [IsTorsionFree R V] (ρ : Representation R G V) :
    iSupIndep fun χ : G →* R ↦ ⨅ g, End.maxGenEigenspace (ρ g) (χ g) := by
  classical
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s v hv h0 χ hχ ↦ ?_
  -- Group the sum by the eigenvalue at `g`: each partial sum vanishes, so the sum weighted by the
  -- eigenvalues does too.
  have key (g : G) : ∑ ψ ∈ s, ψ g • v ψ = 0 := by
    have hz : ∀ μ ∈ s.image fun ψ ↦ ψ g, ∑ ψ ∈ s with ψ g = μ, v ψ = 0 := by
      refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
        (End.independent_maxGenEigenspace (ρ g)) _ _ (fun μ _ ↦ Submodule.sum_mem _ fun ψ hψ ↦ ?_)
        ((Finset.sum_fiberwise_of_maps_to (fun ψ hψ ↦ Finset.mem_image_of_mem _ hψ) _).trans h0)
      obtain ⟨hs, rfl⟩ := Finset.mem_filter.1 hψ
      exact (Submodule.mem_iInf _).1 (hv ψ hs) g
    rw [← Finset.sum_fiberwise_of_maps_to (t := s.image fun ψ ↦ ψ g) (g := fun ψ ↦ ψ g)
      (fun ψ hψ ↦ Finset.mem_image_of_mem _ hψ)]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    rw [Finset.sum_congr rfl fun ψ hψ ↦ by rw [(Finset.mem_filter.1 hψ).2], ← Finset.smul_sum,
      hz μ hμ, smul_zero]
  -- Hence so does the sum weighted by the values at any `a` in the monoid algebra. Take `a` at
  -- which `χ` is nonzero and the other characters vanish.
  have key' (a : MonoidAlgebra R G) : ∑ ψ ∈ s, MonoidAlgebra.lift R R G ψ a • v ψ = 0 := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_smul, Finset.sum_add_distrib, ha, hb, add_zero]
    | single g r => simp [mul_smul, ← Finset.smul_sum, key]
  obtain ⟨a, ha, has⟩ := AlgHom.exists_apply_ne_zero_and_forall_mem_apply_eq_zero
    (χ := MonoidAlgebra.lift R R G χ)
    (s := (s.erase χ).map (MonoidAlgebra.lift R R G).toEmbedding) (by simp)
  have h := key' a
  rw [Finset.sum_eq_single_of_mem χ hχ fun ψ hψ hne ↦ by
    have h0 := has _ (Finset.mem_map_of_mem _ (Finset.mem_erase.2 ⟨hne, hψ⟩))
    rw [Equiv.coe_toEmbedding] at h0
    rw [h0, zero_smul]] at h
  exact (smul_eq_zero.1 h).resolve_left ha

/-- **Decomposition into generalized characters.** Let `G` act on a vector space over an
algebraically closed field by commuting operators, and let `p` be a stable submodule in which every
orbit spans a finite-dimensional space. Then `p` is the sum of its intersections with the joint
generalized eigenspaces of the characters of `G`. The sum is direct by
`Representation.iSupIndep_iInf_maxGenEigenspace`. -/
theorem iSup_inf_iInf_maxGenEigenspace_eq_of_isGFinite {k G V : Type*} [Field k]
    [IsAlgClosed k] [Monoid G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (hρ : ∀ g h, Commute (ρ g) (ρ h)) {p : Submodule k V} (hp : ∀ g, ∀ v ∈ p, ρ g v ∈ p)
    (hfin : ∀ v ∈ p, ρ.IsGFinite v) :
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
  -- Decompose `W` as a module over the monoid algebra, whose characters are those of `G`.
  have htop := AlgHom.iSup_maxGenCharSpace_eq_top W.toRepresentation.asAlgebraHom
    (fun a b ↦ commute_asAlgebraHom_of_forall_commute _
      (fun g ↦ (commute_asAlgebraHom_of_forall_commute _ (hc g) a).symm) b)
    fun a ↦ End.iSup_maxGenEigenspace_eq_top _
  have hv' := Submodule.mem_map_of_mem (f := W.toSubmodule.subtype)
    (htop.ge (Submodule.mem_top (x := ⟨v, hvW⟩)))
  rw [Submodule.map_iSup] at hv'
  refine (iSup_le fun χ ↦ ?_ : _ ≤ ⨆ χ : G →* k, p ⊓ ⨅ g, End.maxGenEigenspace (ρ g) (χ g)) hv'
  let ψ : G →* k := (MonoidAlgebra.lift k k G).symm χ
  have hle : W.toRepresentation.asAlgebraHom.maxGenCharSpace χ ≤
      ⨅ g, End.maxGenEigenspace (W.toRepresentation g) (ψ g) := le_iInf fun g ↦ by
    simpa only [ψ, MonoidAlgebra.lift_symm_apply, asAlgebraHom_single_one] using
      W.toRepresentation.asAlgebraHom.maxGenCharSpace_le χ (MonoidAlgebra.single g 1)
  refine le_iSup_of_le ψ (le_trans ?_ (inf_le_inf_right _ hWp))
  exact (Submodule.map_mono hle).trans_eq
    (W.toSubmodule.inf_iInf_maxGenEigenspace_of_forall_mapsTo (fun g ↦ ρ g)
      (fun g _ hw ↦ W.apply_mem_toSubmodule g hw)).symm

end Representation
