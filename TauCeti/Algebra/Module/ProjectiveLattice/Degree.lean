/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.Algebra.Module.ProjectiveLattice.Quotient

/-!
# The degree of a finite projective lattice

Let `B` be a commutative ring, `K` a `B`-algebra and `ι` a finite type. The *degree* of a finite
projective `B`-lattice `Λ` in `K^ι` (`TauCeti.ProjectiveLattice.degree`) is the index of `Λ` in the
standard lattice, that is, the integer

`length (B^ι ⧸ (Λ ∩ B^ι)) - length (Λ ⧸ (Λ ∩ B^ι))`.

It is meaningful when `K` is a localization of `B` and `B` is a Noetherian ring of dimension at most
one, since the two lengths are then finite. For `Λ ⊆ B^ι` it is the length of `B^ι ⧸ Λ`. For such
`B` and `K` the degree is strictly decreasing in `Λ`, and when moreover `B` is a domain and `K` its
fraction field it is the order of vanishing of the determinant: `degree (g • B^ι) = ord (det g)` for
`g ∈ GL ι K`.

## Main definitions

* `TauCeti.ProjectiveLattice.degree`: the degree of a lattice in `K^ι`.

## Main results

* `TauCeti.ProjectiveLattice.lengthIndex_toSubmodule`: the index of two lattices is the difference
  of their degrees.
* `TauCeti.ProjectiveLattice.degree_strictAnti`: over a Noetherian ring of dimension at most one
  with a localization `K`, a proper sublattice has larger degree.
* `TauCeti.ProjectiveLattice.degree_GL_smul_eq_log_ordFrac_det_add`: over the fraction field,
  `degree (g • Λ) = ord (det g) + degree Λ`.
* `TauCeti.ProjectiveLattice.degree_GL_smul_eq_degree_scalar_det_smul_add`: the same formula with
  `ord (det g)` expressed as the degree of the lattice `det g • B` in `K`.
-/

public section

open Matrix Module

namespace TauCeti.ProjectiveLattice

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  {ι : Type*} [Finite ι]

/-- The **degree** of a finite projective lattice `Λ` in `K^ι`: the index of `Λ` in the standard
lattice, `length (B^ι ⧸ (Λ ∩ B^ι)) - length (Λ ⧸ (Λ ∩ B^ι))`. The two lengths are read in `ℕ`, an
infinite length as `0`. When `K` is a localization of `B` and `B` is Noetherian of dimension at most
one, they are finite (`TauCeti.ProjectiveLattice.isFiniteLength_relQuotient`), and the degree is
positive for proper sublattices of the standard lattice
(`TauCeti.ProjectiveLattice.degree_strictAnti`). -/
noncomputable def degree (Λ : ProjectiveLattice B K (ι → K)) : ℤ :=
  (standard B K ι).toSubmodule.lengthIndex Λ.toSubmodule

theorem degree_def (Λ : ProjectiveLattice B K (ι → K)) :
    Λ.degree = (standard B K ι).toSubmodule.lengthIndex Λ.toSubmodule :=
  (rfl)

/-- The standard lattice has degree zero. -/
@[simp]
theorem degree_standard : (standard B K ι).degree = 0 :=
  Submodule.lengthIndex_self _

/-- The degree of a lattice contained in the standard lattice is the length of the quotient. -/
theorem degree_of_le_standard {Λ : ProjectiveLattice B K (ι → K)} (h : Λ ≤ standard B K ι) :
    Λ.degree = (Module.length B (RelQuotient (standard B K ι) Λ)).toNat :=
  Submodule.lengthIndex_of_le (toSubmodule_le_toSubmodule.mpr h)

section KrullDimLE

variable [IsNoetherianRing B] [Ring.KrullDimLE 1 B] (S : Submonoid B) [IsLocalization S K]
include S

/-- The index of two lattices is the difference of their degrees. -/
theorem lengthIndex_toSubmodule (Λ Λ' : ProjectiveLattice B K (ι → K)) :
    Λ.toSubmodule.lengthIndex Λ'.toSubmodule = Λ'.degree - Λ.degree := by
  rw [eq_sub_iff_add_eq', degree_def, degree_def]
  exact (commensurable S _ _).lengthIndex_add_lengthIndex (commensurable S _ _)

/-- For lattices `Λ ≤ Λ'`, the length of `Λ' ⧸ Λ` is the difference of the degrees. -/
theorem length_relQuotient_eq_degree_sub {Λ Λ' : ProjectiveLattice B K (ι → K)} (h : Λ ≤ Λ') :
    ((Module.length B (RelQuotient Λ' Λ)).toNat : ℤ) = Λ.degree - Λ'.degree := by
  rw [← lengthIndex_toSubmodule S, Submodule.lengthIndex_of_le (toSubmodule_le_toSubmodule.mpr h)]

/-- The degree is strictly decreasing: a proper sublattice has larger degree. -/
theorem degree_strictAnti : StrictAnti (degree : ProjectiveLattice B K (ι → K) → ℤ) := by
  intro Λ Λ' h
  rw [← sub_pos, ← length_relQuotient_eq_degree_sub S h.le, Nat.cast_pos]
  refine ENat.toNat_pos ?_ (length_ne_top_iff.mpr (isFiniteLength_relQuotient S Λ' Λ))
  rw [ne_eq, length_eq_zero_iff, subsingleton_relQuotient_iff]
  exact h.not_ge

end KrullDimLE

section Translate

variable [IsNoetherianRing B] [Ring.KrullDimLE 1 B] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The degree of a translate `g • Λ` is that of `Λ` shifted by the degree of the translate
`g • B^ι` of the standard lattice. -/
theorem degree_GL_smul (S : Submonoid B) [IsLocalization S K] (g : GL ι K)
    (Λ : ProjectiveLattice B K (ι → K)) :
    (g • Λ).degree = (g • standard B K ι).degree + Λ.degree := by
  rw [← sub_eq_iff_eq_add', ← lengthIndex_toSubmodule S, toSubmodule_GL_smul, toSubmodule_GL_smul,
    Submodule.lengthIndex_map, degree_def]
  exact mulVec_injective_of_isUnit g.isUnit

/-- **The degree of a translate.** Over the fraction field `K` of a Noetherian domain `B` of
dimension at most one, `degree (g • Λ) = ord (det g) + degree Λ` for `g ∈ GL ι K`, with
`ord = log ∘ Ring.ordFrac B`. -/
theorem degree_GL_smul_eq_log_ordFrac_det_add {K : Type*} [Field K] [Algebra B K]
    [IsFractionRing B K] [Nontrivial B] (g : GL ι K) (Λ : ProjectiveLattice B K (ι → K)) :
    (g • Λ).degree = WithZero.log (Ring.ordFrac B (g.det : K)) + Λ.degree := by
  have := isFullLattice (nonZeroDivisors B) Λ
  rw [← sub_eq_iff_eq_add, ← lengthIndex_toSubmodule (nonZeroDivisors B), toSubmodule_GL_smul,
    Submodule.lengthIndex_map_right_self_eq_log_ordFrac_det K, det_mulVecLin,
    GeneralLinearGroup.val_det_apply]
  · rw [det_mulVecLin]
    exact g.det.ne_zero

/-- **The degree of a translate depends only on the determinant.** Over the fraction field `K` of a
Noetherian domain `B` of dimension at most one, `degree (g • Λ) = degree (det g • B) + degree Λ`,
where `det g • B` is a translate of the standard lattice of `K`. -/
theorem degree_GL_smul_eq_degree_scalar_det_smul_add [IsDomain B] [IsFractionRing B K] (g : GL ι K)
    (Λ : ProjectiveLattice B K (ι → K)) :
    (g • Λ).degree =
      (GeneralLinearGroup.scalar (Fin 1) g.det • standard B K (Fin 1)).degree + Λ.degree := by
  let := IsFractionRing.toField B (K := K)
  rw [degree_GL_smul_eq_log_ordFrac_det_add, degree_GL_smul_eq_log_ordFrac_det_add,
    degree_standard, add_zero, GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]

end Translate

end TauCeti.ProjectiveLattice
