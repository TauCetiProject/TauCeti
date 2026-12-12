/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Adjoint
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Adjoint
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Commute

/-!
# Joint eigenvectors of the split Hecke operators

Let `ρ` be a representation of the finite adelic unitary group `G_f` of a CM field `E` on a
vector space `W` over an algebraically closed field with an involution, preserving a sesquilinear
form `B`. Let `S` be a set of split finite places stable under conjugation, and `p` a
finite-dimensional subspace on which `B` is definite (`B y y = 0` only for `y = 0`), spherical at
every `w ∈ S` and stable under every Hecke operator `T_{w,j}`, `w ∈ S`. Then `p` is spanned by
joint eigenvectors of all these operators.

The operators commute on spherical vectors
(`Representation.splitHeckeOperator_apply_splitHeckeOperator_apply_comm`), and `T_{conj w, j}` is
the adjoint of `T_{w,j}` for `B` (`Representation.splitHeckeOperator_adjoint`), so each `T_{w,j}`
is normal on `p` and the spectral theorem
`TauCeti.iSup_inf_iInf_eigenspace_of_adjoint_of_invariant` applies. Only definiteness of `B` on
`p` is used: neither hermitian symmetry nor positivity.

## Main results

* `Representation.iSup_inf_iInf_eigenspace_splitHeckeOperator_eq`: `p` is the supremum of its
  intersections with the joint eigenspaces of the `T_{w,j}`, `w ∈ S`, `j : ℕ`.

## Attribution

Adapted from `New.IsUnitary.le_span_joint_eigenvectors` and
`New.IsUnitary.le_span_hecke_eigenvectors` in `grh/src/Lib/Weil/Unramified/SplitHecke.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝕜 W : Type*} [Field 𝕜] [StarRing 𝕜] [IsAlgClosed 𝕜] [AddCommGroup W] [Module 𝕜 W]

/-- **Joint eigenvectors of the split Hecke operators.** Let `ρ` preserve a sesquilinear form
`B`, let `S` be a set of split places stable under conjugation, and let `p` be a
finite-dimensional subspace on which `B` is definite, spherical at every `w ∈ S` and stable under
every `T_{w,j}`, `w ∈ S`. Then `p` is spanned by joint eigenvectors of these operators: it is the
supremum of its intersections with the joint eigenspaces, indexed by eigensystems
`χ : S × ℕ → 𝕜`. -/
theorem iSup_inf_iInf_eigenspace_splitHeckeOperator_eq
    {ρ : Representation 𝕜 (finiteAdelicUnitaryGroup E (Fin n)) W}
    (B : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜) (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : ∀ w ∈ S, w.conjPlace ≠ w)
    (hS' : ∀ w ∈ S, w.conjPlace ∈ S) (p : Submodule 𝕜 W) [FiniteDimensional 𝕜 p]
    (hB : ∀ y ∈ p, B y y = 0 → y = 0)
    (hsph : ∀ w (hw : w ∈ S), p ≤ ρ.splitSphericalVectors w (hS w hw))
    (hp : ∀ w (hw : w ∈ S) j, ∀ x ∈ p, ρ.splitHeckeOperator w (hS w hw) j x ∈ p) :
    ⨆ χ : S × ℕ → 𝕜, p ⊓
      ⨅ i : S × ℕ, (ρ.splitHeckeOperator i.1 (hS _ i.1.property) i.2).eigenspace (χ i) = p := by
  -- `T'` is the family of operators at the conjugate places, adjoint to `T` for `B`. The
  -- ascription `(… :)` elaborates the specialization before it meets the goal: unifying it
  -- with the goal during elaboration times out in `isDefEq`.
  refine (iSup_inf_iInf_eigenspace_of_adjoint_of_invariant (B := B)
    (fun i : S × ℕ ↦ ρ.splitHeckeOperator i.1 (hS _ i.1.property) i.2)
    (fun i ↦ ρ.splitHeckeOperator (i.1 : HeightOneSpectrum (𝓞 E)).conjPlace
      (hS _ (hS' _ i.1.property)) i.2) p :)
    (fun i ↦ hp _ i.1.property i.2) (fun i ↦ hp _ (hS' _ i.1.property) i.2) hB ?_ ?_ ?_
  · rintro ⟨⟨w, hw⟩, j⟩ y hy z hz
    exact splitHeckeOperator_adjoint (hS w hw) B j (hsph w hw hy) (hsph w hw hz) fun g ↦ hρ _
  · rintro ⟨⟨w, hw⟩, i⟩ ⟨⟨u, hu⟩, j⟩ x hx
    exact splitHeckeOperator_apply_splitHeckeOperator_apply_comm (hS w hw) (hS u hu)
      (hsph w hw hx) i j
  · rintro ⟨⟨w, hw⟩, j⟩ x hx
    exact splitHeckeOperator_apply_splitHeckeOperator_apply_comm (hS w hw) _ (hsph w hw hx) j j

end Representation
