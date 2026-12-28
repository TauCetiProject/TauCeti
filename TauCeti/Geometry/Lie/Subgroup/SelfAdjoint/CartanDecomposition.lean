/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Conjugacy
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic

/-!
# The decomposition `G = K exp(𝔞) K` of a self-adjoint linear group

Let `G` be a self-adjoint linear group, that is a closed transpose-stable subgroup of `GL m ℝ` with
finitely many connected components, let `K = G ⊓ unitarySubgroup (GL m ℝ)`, and let `𝔞` be a maximal
abelian subspace of the symmetric part `𝔭` of its Lie algebra. This file proves the decomposition
`G = K * exp 𝔞 * K`, in which the middle factor can be taken in the exponential of the closed
chamber of `𝔞` that contains a given regular element.

By the polar decomposition every `g ∈ G` is `k * exp X` with `k ∈ K` and `X ∈ 𝔭`, and an element `c`
of the identity component of `K` carries `X` into `𝔞`; so `g = (k * c⁻¹) * exp (c * X * c⁻¹) * c`.
Finiteness of the set of components is used only for the polar decomposition, and is replaced in the
general statements by the condition that `G` contains `exp (t x)` for every real `t` whenever it
contains `exp x` with `x` symmetric.

For `G = GL m ℝ` and `𝔞` the diagonal matrices this is the singular value decomposition of
invertible matrices.

## Main results

* `Subgroup.IsMaximalAbelianSymmetric.exists_mul_expUnit_mul_eq_and_forall_restrictedRoots`: the
  decomposition with the middle factor in the exponential of a closed chamber.
* `Subgroup.IsMaximalAbelianSymmetric.exists_mul_expUnit_mul_eq`: the decomposition of an element.
* `Subgroup.IsSelfAdjointLinearGroup.coe_eq_mul_image_expUnit_mul`: `G = K * exp 𝔞 * K` as sets.

## References

* C. Böhm and R. A. Lafuente, *Real geometric invariant theory*, in *Differential geometry in
  the large*, London Math. Soc. Lecture Note Ser. 463, Cambridge University Press (2021),
  Corollary A.2.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Pointwise

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m] {G : Subgroup (GL m ℝ)}
  {𝔞 : Submodule ℝ (Matrix m m ℝ)} {H₀ : Matrix m m ℝ} {g : GL m ℝ}

namespace IsMaximalAbelianSymmetric

/-- **The decomposition `G = K exp(𝔞₊) K`**, for a closed transpose-stable subgroup `G` of `GL m ℝ`
containing the line `t ↦ exp (t x)` through every symmetric `x` with `exp x ∈ G`, and the closed
chamber `𝔞₊` of a regular element `H₀` of `𝔞`: every `g ∈ G` is `k * exp H * c` with
`k ∈ K = G ⊓ unitarySubgroup (GL m ℝ)`, `c` in the identity component of `K`, and `H ∈ 𝔞` such that
`0 ≤ μ H` for every restricted root `μ` with `0 < μ H₀`. -/
theorem exists_mul_expUnit_mul_eq_and_forall_restrictedRoots
    (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G)
    (hH₀ : G.IsRegularElement 𝔞 H₀) (hg : g ∈ G) :
    ∃ k ∈ G ⊓ unitarySubgroup (GL m ℝ), ∃ H : 𝔞,
      ∃ c ∈ (G ⊓ unitarySubgroup (GL m ℝ)).ambientConnectedComponentOfOne,
        k * TauCeti.expUnit (H : Matrix m m ℝ) * c = g ∧
          ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ ⟨H₀, hH₀.mem⟩ → 0 ≤ μ H := by
  obtain ⟨⟨k, X⟩, ⟨hk, hX, hXs, rfl⟩, -⟩ := existsUnique_mul_expUnit_of_star_mem hstar hexp hg
  obtain ⟨c, hc, h, hμ⟩ :=
    h𝔞.exists_smul_mem_and_forall_restrictedRoots_apply_mul_nonneg hG hstar hH₀ hX hXs
  refine ⟨k * c⁻¹, mul_mem hk (inv_mem (ambientConnectedComponentOfOne_le _ hc)), ⟨_, h⟩, c, hc,
    ?_, fun μ hμG h0 ↦ nonneg_of_mul_nonneg_left (hμ μ hμG) h0⟩
  have hc' : TauCeti.expUnit (ConjAct.toConjAct c • X) = c * TauCeti.expUnit X * c⁻¹ := by
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, TauCeti.expUnit_units_conj]
  simp only [hc']
  group

/-- **The decomposition `G = K exp(𝔞) K`** of an element, for a closed transpose-stable subgroup `G`
of `GL m ℝ` containing the line `t ↦ exp (t x)` through every symmetric `x` with `exp x ∈ G`. The
right factor can be taken in the identity component of `K = G ⊓ unitarySubgroup (GL m ℝ)`. -/
theorem exists_mul_expUnit_mul_eq
    (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) (hg : g ∈ G) :
    ∃ k ∈ G ⊓ unitarySubgroup (GL m ℝ), ∃ H ∈ 𝔞,
      ∃ c ∈ (G ⊓ unitarySubgroup (GL m ℝ)).ambientConnectedComponentOfOne,
        k * TauCeti.expUnit H * c = g := by
  obtain ⟨H₀, hH₀⟩ := h𝔞.exists_isRegularElement
  obtain ⟨k, hk, H, c, hc, h, -⟩ :=
    h𝔞.exists_mul_expUnit_mul_eq_and_forall_restrictedRoots hG hstar hexp hH₀ hg
  exact ⟨k, hk, H, H.property, c, hc, h⟩

end IsMaximalAbelianSymmetric

namespace IsSelfAdjointLinearGroup

/-- **The decomposition `G = K exp(𝔞₊) K` of a self-adjoint linear group**, for the closed chamber
`𝔞₊` of a regular element `H₀` of a maximal abelian subspace `𝔞` of the symmetric part of its Lie
algebra. -/
theorem exists_mul_expUnit_mul_eq (hG : G.IsSelfAdjointLinearGroup)
    (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) (hH₀ : G.IsRegularElement 𝔞 H₀) (hg : g ∈ G) :
    ∃ k ∈ G ⊓ unitarySubgroup (GL m ℝ), ∃ H : 𝔞,
      ∃ c ∈ (G ⊓ unitarySubgroup (GL m ℝ)).ambientConnectedComponentOfOne,
        k * TauCeti.expUnit (H : Matrix m m ℝ) * c = g ∧
          ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ ⟨H₀, hH₀.mem⟩ → 0 ≤ μ H :=
  h𝔞.exists_mul_expUnit_mul_eq_and_forall_restrictedRoots hG.isClosed hG.star_mem
    (expUnit_smul_mem_of_isClosed hG.isClosed hG.star_mem hG.finite_connectedComponents) hH₀ hg

/-- **`G = K exp(𝔞) K`** for a self-adjoint linear group `G`, as sets, where
`K = G ⊓ unitarySubgroup (GL m ℝ)` and `𝔞` is a maximal abelian subspace of the symmetric part of
its Lie algebra. -/
theorem coe_eq_mul_image_expUnit_mul (hG : G.IsSelfAdjointLinearGroup)
    (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞) :
    (G : Set (GL m ℝ)) = ((G ⊓ unitarySubgroup (GL m ℝ) : Subgroup (GL m ℝ)) : Set (GL m ℝ)) *
      TauCeti.expUnit '' (𝔞 : Set (Matrix m m ℝ)) *
        ((G ⊓ unitarySubgroup (GL m ℝ) : Subgroup (GL m ℝ)) : Set (GL m ℝ)) := by
  refine Set.Subset.antisymm (fun g hg ↦ ?_) ?_
  · obtain ⟨k, hk, H, hH, c, hc, rfl⟩ := h𝔞.exists_mul_expUnit_mul_eq hG.isClosed hG.star_mem
      (expUnit_smul_mem_of_isClosed hG.isClosed hG.star_mem hG.finite_connectedComponents) hg
    exact Set.mul_mem_mul (Set.mul_mem_mul hk ⟨H, hH, rfl⟩) (ambientConnectedComponentOfOne_le _ hc)
  · rintro _ ⟨_, ⟨k, hk, _, ⟨H, hH, rfl⟩, rfl⟩, c, hc, rfl⟩
    exact mul_mem (mul_mem (mem_inf.1 hk).1 (h𝔞.expUnit_mem hH)) (mem_inf.1 hc).1

end IsSelfAdjointLinearGroup

end Subgroup
