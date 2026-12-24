/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.LinearAlgebra.Submodule.Independent
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Eigenspaces of commuting endomorphisms

An endomorphism `g` commuting with `f` commutes with every polynomial `p(f)`, so it preserves the
generalized eigenspaces of `p(f)`. Taking `g = f` shows that `f` preserves them too. This is the
commuting analogue of `Module.End.mapsTo_genEigenspace_neg_of_anticommute`.

Generalized eigenvalues of commuting endomorphisms multiply: a common generalized eigenvector of
`f` and `g`, for the eigenvalues `μ` and `ν`, is a generalized eigenvector of `f * g` for `μ * ν`.
This is the multiplicative counterpart of Mathlib's `Module.End.genEigenspace_inf_le_add`. As
there, it shows that an eigenvalue function with a nonzero simultaneous generalized eigenspace
respects multiplication, and also the unit, of the family it is attached to.

When `f` and `g` commute and the eigenspaces of `g` span the space, the dimensions of the
simultaneous eigenspaces of `f` and `g` give those of the finite-dimensional eigenspaces of `f + g`.

## Main declarations

* `Commute.maxGenEigenspace_mul`: multiplying by a commuting endomorphism `g`
  with `g.maxGenEigenspace 1 = ⊤` preserves every maximal generalized eigenspace.
* `Module.End.mapsTo_genEigenspace_aeval_of_comm`: an endomorphism commuting with `f`
  preserves the generalized eigenspaces of `p(f)`.
* `Module.End.genEigenspace_inf_le_mul`: generalized eigenvalues of commuting endomorphisms
  multiply.
* `Commute.iSup_iSup_genEigenspace_inf_eq_top`: over a domain, if the generalized eigenspaces of
  each of two commuting endomorphisms of a torsion-free module span, so do their pairwise
  intersections.
* `Module.End.map_mul_of_iInf_genEigenspace_ne_bot_of_commute`,
  `Module.End.map_one_of_iInf_genEigenspace_ne_bot`: an eigenvalue function with a nonzero
  simultaneous generalized eigenspace is multiplicative and unital.
* `Module.End.finrank_eq_finsum_finrank_inf_eigenspace`: the dimension of a finite-dimensional
  subspace stable under a diagonalizable `g` is the sum of the dimensions of its intersections with
  the eigenspaces.
* `Module.End.finrank_eigenspace_add_eq_finsum`: for commuting `f` and `g` with `g` diagonalizable,
  the dimension of the eigenspace of `f + g` at `μ` is `∑ᶠ c, dim (V_f(μ - c) ∩ V_g(c))`, if it is
  finite.
-/

public section

open Polynomial

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An endomorphism `g` commuting with `f` preserves the generalized eigenspaces of `p(f)`, for
every polynomial `p`. -/
theorem mapsTo_genEigenspace_aeval_of_comm {f g : End R M} (h : Commute f g) (p : R[X])
    (μ : R) (k : ℕ∞) :
    Set.MapsTo g ((aeval f p).genEigenspace μ k) ((aeval f p).genEigenspace μ k) :=
  mapsTo_genEigenspace_of_comm
    (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton R f)
      h.symm).symm μ k

/-- Multiplying a shifted endomorphism by a commuting factor preserves the bound on the
power killing each generalized eigenvector. -/
theorem _root_.Commute.genEigenspace_le_sub_smul_mul {f g : End R M} (h : Commute f g)
    (μ : R) (k : ℕ∞) :
    f.genEigenspace μ k ≤ ((f - μ • 1) * g).genEigenspace 0 k := by
  have hfμ := h.sub_left ((Commute.one_left g).smul_left μ)
  intro m hm
  simp only [mem_genEigenspace, zero_smul, sub_zero, LinearMap.mem_ker] at hm ⊢
  obtain ⟨j, hjk, hj⟩ := hm
  exact ⟨j, hjk, by rw [hfμ.mul_pow, (hfμ.pow_pow j j).eq, mul_apply_eq_comp, hj, map_zero]⟩

/-- **Generalized eigenvalues of commuting endomorphisms multiply.** A common generalized
eigenvector of commuting `f` and `g`, for the eigenvalues `μ` and `ν` and with exponents `k` and
`l`, is a generalized eigenvector of `f * g` for `μ * ν`, with exponent `k + l`. -/
theorem genEigenspace_inf_le_mul (f g : End R M) (μ ν : R) (k l : ℕ∞) (h : Commute f g) :
    f.genEigenspace μ k ⊓ g.genEigenspace ν l ≤ (f * g).genEigenspace (μ * ν) (k + l) := by
  -- Write `f * g = (f - μ • 1) * g + μ • g`, a sum of commuting endomorphisms for which the
  -- vector is a generalized eigenvector with eigenvalues `0` and `μ * ν` respectively.
  have hfμ : Commute (f - μ • 1) g := h.sub_left ((Commute.one_left g).smul_left μ)
  have hP := h.genEigenspace_le_sub_smul_mul μ k
  have hfg : f * g = (f - μ • 1) * g + μ • g := by
    rw [sub_mul, smul_mul_assoc, one_mul, sub_add_cancel]
  have hcomm : Commute ((f - μ • 1) * g) (μ • g) :=
    (hfμ.mul_left (Commute.refl g)).smul_right μ
  rw [hfg]
  simpa only [zero_add] using (inf_le_inf hP (genEigenspace_le_smul g ν μ l)).trans
    (genEigenspace_inf_le_add _ _ 0 (μ * ν) k l hcomm)

/-- Multiplication by a commuting, locally unipotent endomorphism preserves all maximal
generalized eigenspaces. -/
theorem _root_.Commute.maxGenEigenspace_mul {f g : End R M} (h : Commute f g)
    (hg : g.maxGenEigenspace 1 = ⊤) (μ : R) :
    (f * g).maxGenEigenspace μ = f.maxGenEigenspace μ := by
  rw [maxGenEigenspace] at hg
  refine le_antisymm ?_ (by
    simpa [hg, maxGenEigenspace] using genEigenspace_inf_le_mul f g μ 1 ⊤ ⊤ h)
  -- Recover f by adding the locally nilpotent correction f * (1 - g).
  have hc : Commute (f * g) (f - f * g) :=
    ((Commute.refl f).mul_left h.symm).sub_right (Commute.refl _)
  have hz : (f - f * g).genEigenspace 0 ⊤ = ⊤ := by
    have hsub : (g - 1) * (-f) = f - f * g := by
      rw [mul_neg, sub_mul, one_mul, neg_sub, h.eq]
    simpa only [hg, one_smul, hsub, top_le_iff] using
      h.symm.neg_right.genEigenspace_le_sub_smul_mul 1 ⊤
  simpa [maxGenEigenspace, hz] using genEigenspace_inf_le_add _ _ μ 0 ⊤ ⊤ hc

variable [IsDomain R] [IsTorsionFree R M]

/-- Let `f` and `g` be commuting endomorphisms of a torsion-free module over a domain. If the
generalized eigenspaces of `f` with exponent `k` span, and those of `g` with exponent `l` span, then
so do the intersections of one of the former and one of the latter. For `k = l = 1` these are the
eigenspaces, for `k = l = ⊤` the maximal generalized eigenspaces. For the maximal generalized
eigenspaces of a family of commuting endomorphisms of a finite-dimensional space see Mathlib's
`Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute`. -/
theorem _root_.Commute.iSup_iSup_genEigenspace_inf_eq_top {f g : End R M} (h : Commute f g)
    {k l : ℕ∞} (hf : ⨆ μ, f.genEigenspace μ k = ⊤) (hg : ⨆ ν, g.genEigenspace ν l = ⊤) :
    ⨆ μ, ⨆ ν, f.genEigenspace μ k ⊓ g.genEigenspace ν l = ⊤ := by
  refine eq_top_iff.mpr (hf.ge.trans (iSup_mono fun μ v hv ↦ ?_))
  obtain ⟨n, hn, hv⟩ := mem_genEigenspace.mp hv
  -- `(f - μ) ^ n` preserves the independent generalized eigenspaces of `g`, so its kernel is
  -- spanned by its intersections with them.
  have hc : Commute g ((f - μ • 1) ^ n) :=
    (h.symm.sub_right ((Commute.one_right g).smul_right μ)).pow_right n
  rw [LinearMap.ker_eq_iSup_inf_of_map_le _ hg (g.independent_genEigenspace l) fun ν ↦
    Submodule.map_le_iff_le_comap.mpr (mapsTo_genEigenspace_of_comm hc ν l)] at hv
  have hle : LinearMap.ker ((f - μ • 1) ^ n) ≤ f.genEigenspace μ k := fun x hx ↦
    mem_genEigenspace.mpr ⟨n, hn, hx⟩
  exact iSup_mono (f := fun ν ↦ _ ⊓ g.genEigenspace ν l) (fun _ ↦ inf_le_inf_right _ hle) hv

/-- If the simultaneous generalized eigenspace of a family of commuting endomorphisms, indexed
multiplicatively, is nonzero, then the eigenvalue function is multiplicative. This is the
multiplicative counterpart of `Module.End.map_add_of_iInf_genEigenspace_ne_bot_of_commute`. -/
lemma map_mul_of_iInf_genEigenspace_ne_bot_of_commute
    {L F : Type*} [Mul L] [FunLike F L (End R M)] [MulHomClass F L (End R M)] (f : F)
    (μ : L → R) (k : ℕ∞) (h_ne : ⨅ x, (f x).genEigenspace (μ x) k ≠ ⊥)
    (h : ∀ x y, Commute (f x) (f y)) (x y : L) :
    μ (x * y) = μ x * μ y := by
  by_contra contra
  let g : L → Submodule R M := fun x ↦ (f x).genEigenspace (μ x) k
  have : ⨅ x, g x ≤ (g x ⊓ g y) ⊓ g (x * y) :=
    le_inf_iff.mpr ⟨le_inf_iff.mpr ⟨iInf_le g x, iInf_le g y⟩, iInf_le g (x * y)⟩
  refine h_ne <| eq_bot_iff.mpr (le_trans this (disjoint_iff_inf_le.mp ?_))
  apply Disjoint.mono_left (genEigenspace_inf_le_mul (f x) (f y) (μ x) (μ y) k k (h x y))
  simp only [g, map_mul]
  exact disjoint_genEigenspace (f x * f y) (Ne.symm contra) _ k

/-- If the simultaneous generalized eigenspace of a family of endomorphisms whose unit index
acts as the identity is nonzero, then the eigenvalue function takes the value `1` there. -/
lemma map_one_of_iInf_genEigenspace_ne_bot
    {L F : Type*} [One L] [FunLike F L (End R M)] [OneHomClass F L (End R M)] (f : F)
    (μ : L → R) (k : ℕ∞) (h_ne : ⨅ x, (f x).genEigenspace (μ x) k ≠ ⊥) :
    μ 1 = 1 := by
  by_contra contra
  have htop : (1 : End R M).genEigenspace 1 1 = ⊤ := eq_top_iff.mpr fun m _ ↦ by simp
  have hbot := disjoint_genEigenspace (1 : End R M) contra k 1
  rw [htop, disjoint_top] at hbot
  exact h_ne <| eq_bot_iff.mpr <| (iInf_le _ 1).trans <| by simp [hbot]

/-! ### Diagonalizable commuting endomorphisms -/

section Field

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

end Field

end Module.End
