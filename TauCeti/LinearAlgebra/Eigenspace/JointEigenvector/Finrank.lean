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

When a family of endomorphisms acts on each factor `M i` of a product of torsion-free modules over a
domain by scalars, and distinct factors have distinct families of scalars, the factors are the
simultaneous eigenspaces.

## Main declarations

* `Module.End.finrank_eq_finsum_finrank_inf_eigenspace`: the dimension of a finite-dimensional
  subspace stable under a diagonalizable `g` is the sum of the dimensions of its intersections with
  the eigenspaces.
* `Module.End.finrank_eigenspace_add_eq_finsum`: for commuting `f` and `g` with `g` diagonalizable,
  the dimension of the eigenspace of `f + g` at `μ` is `∑ᶠ c, dim (V_f(μ - c) ∩ V_g(c))`, if it is
  finite.
* `Module.End.map_iInf_eigenspace_eq_range_single`, `Module.End.finrank_iInf_eigenspace_of_pi`: if a
  family acts on the factors of a product `∀ i, M i` of torsion-free modules over a domain by
  pairwise distinct families of scalars, its simultaneous eigenspaces are the factors, and have
  their ranks.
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
  rw [← finrank_top K p, ← htop, TauCeti.finrank_iSup_eq_finsum_finrank_of_iSupIndep hind]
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

section Pi

variable {R S ι X : Type*} [CommRing R] [IsDomain R] [AddCommGroup X] [Module R X]
  {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  [∀ i, Module.IsTorsionFree R (M i)] (E : X ≃ₗ[R] ∀ i, M i) {f : S → End R X} {χ : ι → S → R}

/-- **The simultaneous eigenspaces of a family of scalars on a product.** Let the `M i` be
torsion-free modules over a domain. Suppose that, in the coordinates `E`, the endomorphism `f s`
multiplies the `i`th factor of `∀ i, M i` by `χ i s`. If the families `χ i` are pairwise distinct,
the simultaneous eigenspace of `f` for `χ i` is the `i`th factor. -/
theorem map_iInf_eigenspace_eq_range_single [DecidableEq ι] (hχ : Function.Injective χ)
    (hE : ∀ s x i, E (f s x) i = χ i s • E x i) (i : ι) :
    (⨅ s, (f s).eigenspace (χ i s)).map E.toLinearMap =
      LinearMap.range (LinearMap.single R M i) := by
  ext y
  obtain ⟨x, rfl⟩ := E.surjective y
  simp only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_iInf,
    mem_eigenspace_iff, LinearMap.mem_range, LinearMap.coe_single,
    ← E.injective.eq_iff (a := f _ x), funext_iff, hE, map_smul, Pi.smul_apply]
  constructor
  · intro h
    refine ⟨E x i, fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · simp
    · -- Some `f s` acts by different scalars on the factors `i` and `j`.
      obtain ⟨s, hs⟩ := Function.ne_iff.1 (hχ.ne hj)
      have hx := h s j
      rw [← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_right (sub_ne_zero.2 hs)] at hx
      rw [Pi.single_eq_of_ne hj, hx]
  · rintro ⟨z, hz⟩ s j
    rcases eq_or_ne j i with rfl | hj
    · rfl
    · simp [← hz, hj]

/-- Let the `M i` be torsion-free modules over a domain. If, in the coordinates `E`, the
endomorphism `f s` multiplies the `i`th factor of `∀ i, M i` by `χ i s`, and the families `χ i` are
pairwise distinct, the simultaneous eigenspace of `f` for `χ i` has the rank of the `i`th factor. -/
theorem finrank_iInf_eigenspace_of_pi (hχ : Function.Injective χ)
    (hE : ∀ s x i, E (f s x) i = χ i s • E x i) (i : ι) :
    finrank R ↥(⨅ s, (f s).eigenspace (χ i s)) = finrank R (M i) := by
  classical
  rw [(E.submoduleMap _).finrank_eq, map_iInf_eigenspace_eq_range_single E hχ hE,
    LinearMap.finrank_range_of_inj (Pi.single_injective i)]

end Pi

end Module.End
