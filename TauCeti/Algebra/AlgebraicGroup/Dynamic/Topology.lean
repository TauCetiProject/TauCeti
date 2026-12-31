/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability

/-!
# The dynamic subgroups are closed

Let `G` be an affine group over `R`, given by a Hopf algebra `H`, and `λ` a cocharacter of `G`.
The dynamic parabolic `P(λ)(A)` consists of the points `g` for which the coefficients of
`λ(T) g λ(T)⁻¹` in negative degree vanish, and `Z(λ)(A)` and `U(λ)(A)` are cut out in the same way.
Each such coefficient is the value of `g` at an element of `H`, so for a topological `R`-algebra `A`
in which points are closed, all three are closed subgroups of `G(A)` for the point topology. For a
reductive group over a local field this says that parabolic subgroups, their unipotent radicals and
their Levi factors are closed subgroups of the locally profinite group `G(E)`.

## Main results

* `TauCeti.Cocharacter.isClosed_parabolic`, `TauCeti.Cocharacter.isClosed_levi` and
  `TauCeti.Cocharacter.isClosed_unipotent`.
-/

public section

open Topology WithConv
open scoped TauCeti.PointTopology

namespace TauCeti.Cocharacter

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  [TopologicalSpace A] (l : H →ₐc[R] LaurentPolynomial R)

variable (A) in
/-- The coefficients of `λ(T) g λ(T)⁻¹` depend continuously on the point `g`. -/
theorem continuous_coeff_conjugate (h : H) (n : ℤ) :
    Continuous fun g : WithConv (H →ₐ[R] A) ↦ ((conjugate A l g).ofConv h).coeff n := by
  simp_rw [coeff_conjugate]
  exact PointTopology.continuous_eval_ofConv _

variable [T1Space A]

/-- The dynamic parabolic `P(λ)(A)` is closed in `G(A)`. -/
theorem isClosed_parabolic : IsClosed (parabolic A l : Set (WithConv (H →ₐ[R] A))) := by
  have h : (parabolic A l : Set (WithConv (H →ₐ[R] A))) =
      ⋂ (h : H) (n : ℤ) (_ : n < 0), {g | ((conjugate A l g).ofConv h).coeff n = 0} := by
    ext g
    simp [mem_parabolic_iff_forall_coeff_conjugate_eq_zero]
  rw [h]
  exact isClosed_iInter fun h ↦ isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_coeff_conjugate A l h n)

/-- The dynamic Levi subgroup `Z(λ)(A)` is closed in `G(A)`. -/
theorem isClosed_levi : IsClosed (levi A l : Set (WithConv (H →ₐ[R] A))) := by
  have h : (levi A l : Set (WithConv (H →ₐ[R] A))) =
      ⋂ (h : H) (n : ℤ) (_ : n ≠ 0), {g | ((conjugate A l g).ofConv h).coeff n = 0} := by
    ext g
    simp [mem_levi_iff_forall_coeff_conjugate_eq_zero]
  rw [h]
  exact isClosed_iInter fun h ↦ isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_coeff_conjugate A l h n)

/-- The dynamic unipotent subgroup `U(λ)(A)` is closed in `G(A)`. -/
theorem isClosed_unipotent : IsClosed (unipotent A l : Set (WithConv (H →ₐ[R] A))) := by
  have h : (unipotent A l : Set (WithConv (H →ₐ[R] A))) = (parabolic A l : Set _) ∩
      ⋂ h : H, {g | ((conjugate A l g).ofConv h).coeff 0 =
        algebraMap R A (Coalgebra.counit h)} := by
    ext g
    simp only [SetLike.mem_coe, mem_unipotent_iff, limit_eq_one_iff_coeff_conjugate,
      exists_prop, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact (isClosed_parabolic l).inter <| isClosed_iInter fun h ↦
    isClosed_singleton.preimage (continuous_coeff_conjugate A l h 0)

end TauCeti.Cocharacter
