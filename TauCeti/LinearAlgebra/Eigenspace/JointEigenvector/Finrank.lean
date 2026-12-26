/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Dimensions of the eigenspaces of commuting endomorphisms

When `f` and `g` commute and the eigenspaces of `g` span the space, the dimensions of the
simultaneous eigenspaces of `f` and `g` give those of the finite-dimensional eigenspaces of `f + g`.

## Main declarations

* `Module.End.finrank_eq_finsum_finrank_inf_eigenspace`: the dimension of a finite-dimensional
  subspace stable under a diagonalizable `g` is the sum of the dimensions of its intersections with
  the eigenspaces.
* `Module.End.finrank_eigenspace_add_eq_finsum`: for commuting `f` and `g` with `g` diagonalizable,
  the dimension of the eigenspace of `f + g` at `μ` is `∑ᶠ c, dim (V_f(μ - c) ∩ V_g(c))`, if it is
  finite.
-/

public section

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **An invariant subspace is graded by the eigenvalues of a diagonalizable endomorphism.** If the
eigenspaces of `g` span `V`, then the dimension of a finite-dimensional subspace `p` stable under
`g` is the sum over the scalars `c` of the dimensions of its intersections with the eigenspaces of
`g`. -/
theorem finrank_eq_finsum_finrank_inf_eigenspace {g : End K V} (hg : ⨆ c, g.eigenspace c = ⊤)
    {p : Submodule K V} [FiniteDimensional K p] (hp : ∀ x ∈ p, g x ∈ p) :
    finrank K p = ∑ᶠ c, finrank K ↥(p ⊓ g.eigenspace c) := by
  -- The intersections are the eigenspaces of the restriction of `g` to `p`, and these span `p`.
  let g' : End K p := g.restrict hp
  have hE (c : K) : p ⊓ g.eigenspace c = (g'.eigenspace c).map p.subtype :=
    p.inf_genEigenspace g hp
  have htop : ⨆ c, g'.eigenspace c = ⊤ := by
    apply Submodule.map_injective_of_injective p.injective_subtype
    have h := p.inf_iSup_iInf_eigenspace (f := fun _ : Unit ↦ g) (fun _ ↦ hp) fun c _ ↦ c
    simp only [iInf_const, hg, inf_top_eq, hE] at h
    rw [Submodule.map_iSup, Submodule.map_subtype_top, ← h]
  have hind := g'.eigenspaces_iSupIndep
  rw [← finrank_top K p, ← htop, TauCeti.finrank_iSup_eq_finsum_finrank_of_iSupIndep hind
    (Submodule.finite_ne_bot_of_iSupIndep hind)]
  exact finsum_congr fun c ↦ by rw [hE, Submodule.finrank_map_subtype_eq]

/-- **The eigenspaces of a sum of commuting endomorphisms.** If `f` and `g` commute and the
eigenspaces of `g` span `V`, then the dimension of the eigenspace of `f + g` at `μ`, if it is
finite-dimensional, is the sum over the scalars `c` of the dimensions of the simultaneous
eigenspaces of `f` at `μ - c` and of `g` at `c`. -/
theorem finrank_eigenspace_add_eq_finsum {f g : End K V} (h : Commute f g)
    (hg : ⨆ c, g.eigenspace c = ⊤) (μ : K) [FiniteDimensional K ((f + g).eigenspace μ)] :
    finrank K ((f + g).eigenspace μ) =
      ∑ᶠ c, finrank K ↥(f.eigenspace (μ - c) ⊓ g.eigenspace c) := by
  rw [finrank_eq_finsum_finrank_inf_eigenspace hg
    (mapsTo_genEigenspace_of_comm (h.add_left (Commute.refl g)) μ 1)]
  refine finsum_congr fun c ↦ congrArg (fun q : Submodule K V ↦ finrank K q) ?_
  ext x
  simp only [Submodule.mem_inf, mem_eigenspace_iff, LinearMap.add_apply, sub_smul]
  exact and_congr_left fun hx ↦ by rw [hx, eq_sub_iff_add_eq]

end Module.End
