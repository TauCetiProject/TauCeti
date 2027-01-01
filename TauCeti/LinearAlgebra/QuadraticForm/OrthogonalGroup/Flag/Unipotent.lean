/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup.Flag

/-!
# The stabilizer of a flag in the special orthogonal group and its unipotent subgroup

Let `Q` be a quadratic form on a module `M` over a commutative ring, with polar form
`B = polar Q`, and let `x₁, …, x_r` be vectors of `M`, with span `X`. This file specializes the
flag stabilizer (`Subgroup.flagStabilizer`) and the unipotent subgroup (`LinearMap.flagUnipotent`)
of a group of isometries to `SO(Q)` and the form `B`, and gives the Eichler transvections in the
unipotent subgroup. The general results, such as
`LinearMap.flagUnipotent_le_flagStabilizer`, apply directly to the two subgroups.

When the `xᵢ` are the first halves of mutually orthogonal hyperbolic pairs, the flag is isotropic
and the unipotent subgroup has a complement in the flag stabilizer, the Levi subgroup; see
`TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Flag.Decomposition`.

## Main definitions

* `QuadraticMap.flagStabilizer`: the stabilizer of the flag in `SO(Q)`.
* `QuadraticMap.flagUnipotent`: the unipotent subgroup of the flag in `SO(Q)`.

## Main results

* `QuadraticMap.normal_flagUnipotent_subgroupOf` (an instance): the unipotent subgroup is normal in
  the flag stabilizer.
* `QuadraticMap.transvection_mem_flagUnipotent`: for `xᵢ` singular and orthogonal to every `xₖ`,
  the Eichler transvection `E_{xᵢ, y}` lies in the unipotent subgroup when `y` is orthogonal to
  `x₁, …, xᵢ`.

## References

* D. Jiang, L. Zhang, *Arthur parameters and cuspidal automorphic modules of classical groups*,
  Ann. of Math. 191 (2020), §2.1 (the parabolic subgroups of isotropic flags) and §2.4 (the
  unipotent group of a complete isotropic flag).
-/

public section

open TauCeti TauCeti.QuadraticMap

namespace QuadraticMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The stabilizer in `SO(Q)` of the flag `⟨x₁⟩ ⊂ ⟨x₁, x₂⟩ ⊂ ⋯ ⊂ ⟨x₁, …, x_r⟩`. -/
noncomputable abbrev flagStabilizer (Q : QuadraticForm R M) {r : ℕ} (x : Fin r → M) :
    Subgroup (specialOrthogonalGroup Q) :=
  (specialOrthogonalGroup Q).flagStabilizer x

/-- The *unipotent subgroup* of the flag spanned by `x₁, …, x_r` in `SO(Q)`: the special orthogonal
transformations `n` with `n xᵢ - xᵢ ∈ ⟨x₁, …, x_{i-1}⟩` for every `i`, and
`n v - v ∈ X = ⟨x₁, …, x_r⟩` for every `v` orthogonal to all of the `xᵢ` (`mem_flagUnipotent_iff`).
For an isotropic flag these conditions say that `n` acts trivially on the successive quotients of
`0 ⊂ ⟨x₁⟩ ⊂ ⋯ ⊂ X` and on `X^⊥ / X`. -/
noncomputable abbrev flagUnipotent (Q : QuadraticForm R M) {r : ℕ} (x : Fin r → M) :
    Subgroup (specialOrthogonalGroup Q) :=
  Q.polarBilin.flagUnipotent (specialOrthogonalGroup Q) x

variable {Q : QuadraticForm R M} {r : ℕ} {x : Fin r → M}

/-- Membership in the unipotent subgroup, in terms of the polar form. -/
theorem mem_flagUnipotent_iff {n : specialOrthogonalGroup Q} :
    n ∈ flagUnipotent Q x ↔ (∀ i : Fin r, (n : M ≃ₗ[R] M) (x i) - x i ∈ spanFlag R x i) ∧
      ∀ v, (∀ i, polar Q (x i) v = 0) → (n : M ≃ₗ[R] M) v - v ∈ spanFlag R x r :=
  LinearMap.mem_flagUnipotent_iff

/-- Every element of the flag stabilizer normalizes the unipotent subgroup. -/
theorem mul_mul_inv_mem_flagUnipotent {g n : specialOrthogonalGroup Q}
    (hg : g ∈ flagStabilizer Q x) (hn : n ∈ flagUnipotent Q x) :
    g * n * g⁻¹ ∈ flagUnipotent Q x :=
  LinearMap.mul_mul_inv_mem_flagUnipotent ((specialOrthogonalGroup_le_orthogonalGroup Q).trans
    (orthogonalGroup_le_isometryGroup_polarBilin Q)) hg hn

/-- The unipotent subgroup is normal in the flag stabilizer. -/
instance normal_flagUnipotent_subgroupOf :
    ((flagUnipotent Q x).subgroupOf (flagStabilizer Q x)).Normal :=
  LinearMap.normal_flagUnipotent_subgroupOf ((specialOrthogonalGroup_le_orthogonalGroup Q).trans
    (orthogonalGroup_le_isometryGroup_polarBilin Q))

/-- Let `xᵢ` be singular and orthogonal to every `xₖ`. For `y` orthogonal to `x₁, …, xᵢ`, the
Eichler transvection `E_{xᵢ, y}` lies in the unipotent subgroup: it fixes `x₁, …, xᵢ`, and moves
each later `xₖ` and each `v` orthogonal to the `xₖ` by a multiple of `xᵢ`. -/
theorem transvection_mem_flagUnipotent {i : Fin r} (hi : Q (x i) = 0)
    (hxi : ∀ k, polar Q (x k) (x i) = 0) {y : M} (hy : ∀ k ≤ i, polar Q (x k) y = 0) :
    (⟨transvection Q hi (hy i le_rfl), transvection_mem_specialOrthogonalGroup _ _⟩ :
      specialOrthogonalGroup Q) ∈ flagUnipotent Q x := by
  refine mem_flagUnipotent_iff.mpr ⟨fun k ↦ ?_, fun v hv ↦ ?_⟩
  · rcases le_or_gt k i with hki | hik
    · simp [hxi k, hy k hki]
    · simpa [transvection_apply, hxi k] using
        neg_mem (Submodule.smul_mem _ (polar Q (x k) y)
          (apply_mem_spanFlag (R := R) (x := x) (j := k) hik))
  · have hvi : polar Q v (x i) = 0 := by rw [polar_comm, hv i]
    simpa [transvection_apply, hvi] using
      neg_mem (Submodule.smul_mem _ (polar Q v y)
        (apply_mem_spanFlag (R := R) (x := x) (j := r) i.isLt))

end QuadraticMap
