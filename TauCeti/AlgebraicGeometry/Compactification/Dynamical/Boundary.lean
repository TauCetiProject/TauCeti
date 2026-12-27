/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Compactification.Dynamical.Identity
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Power

/-!
# Boundaries of strict and compact dynamical compactifications

Three cases that show what strict and compact dynamics require of the boundaries `D⁺` and `D⁻`.

* The interior is the whole compactified space exactly when both boundaries are empty. Then `X` is
  proper over `S`, and the dynamics is strict and compact.
* If the two projections agree, strict dynamics forces the inverse image of a boundary to be empty
  as soon as it is an effective Cartier divisor, since the powers of the ideal sheaf of a nonempty
  effective Cartier divisor are strictly decreasing. In particular, the identity correspondence with
  effective Cartier boundaries is strict exactly when both are empty.
* If `Cbar` is irreducible and both projections are surjective, compact dynamics forces each
  boundary to be empty or the whole compactified space, since a nonempty open subset of `Cbar` is
  dense.

## Main results

* `TauCeti.DynamicalCompactification.opensRange_space_j_eq_top_iff`,
  `TauCeti.DynamicalCompactification.isProper_of_eq_top`,
  `TauCeti.DynamicalCompactification.isStrictDynamical_of_eq_top`,
  `TauCeti.DynamicalCompactification.isCompactDynamical_of_eq_top`: the case of empty boundaries.
* `TauCeti.DynamicalCompactification.IsStrictDynamical.comap_positive_eq_top`,
  `TauCeti.DynamicalCompactification.IsStrictDynamical.comap_negative_eq_top`,
  `TauCeti.DynamicalCompactification.isStrictDynamical_identity_iff`: the case of equal projections.
* `TauCeti.DynamicalCompactification.IsCompactDynamical.support_positive_eq_bot_or_eq_top`,
  `TauCeti.DynamicalCompactification.IsCompactDynamical.support_negative_eq_bot_or_eq_top`: the case
  of an irreducible `Cbar`.
-/

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.DynamicalCompactification

variable {C X S : Scheme.{u}} {f : X ⟶ S} {p₁ p₂ : C ⟶ X} {hp : p₁ ≫ f = p₂ ≫ f}
  {A : DynamicalCompactification p₁ p₂ hp}

section Empty

/-- The interior is the whole compactified space exactly when both boundaries are empty. -/
theorem opensRange_space_j_eq_top_iff :
    A.space.j.opensRange = ⊤ ↔ A.positive = ⊤ ∧ A.negative = ⊤ := by
  -- Both sides say that the support of `A.positive * A.negative` is empty.
  rw [← support_eq_bot_iff, ← support_eq_bot_iff, ← sup_eq_bot_iff, ← support_mul, ← A.boundary]
  simp only [SetLike.ext'_iff, TopologicalSpace.Closeds.coe_compl, TopologicalSpace.Opens.coe_top,
    Set.compl_univ_iff, TopologicalSpace.Closeds.coe_eq_empty]

/-- If both boundaries are empty, `X` is its own compactification, so it is proper over `S`. -/
theorem isProper_of_eq_top (hpos : A.positive = ⊤) (hneg : A.negative = ⊤) : IsProper f := by
  have := isIso_of_isOpenImmersion_of_opensRange_eq_top A.space.j
    (opensRange_space_j_eq_top_iff.mpr ⟨hpos, hneg⟩)
  rw [← A.space.obj.ι_π]
  infer_instance

/-- If both boundaries are empty, the dynamics is strict. -/
theorem isStrictDynamical_of_eq_top (hpos : A.positive = ⊤) (hneg : A.negative = ⊤) :
    A.IsStrictDynamical := by
  have htop (n : ℕ) : (⊤ : A.ambient.IdealSheafData) ^ n = ⊤ := by
    rw [← one_eq_top, one_pow]
  exact A.isStrictDynamical_iff.mpr ⟨1, 2, one_pos, one_lt_two, by simp [hpos, hneg, htop]⟩

/-- If both boundaries are empty, the dynamics is compact. -/
theorem isCompactDynamical_of_eq_top (hpos : A.positive = ⊤) (hneg : A.negative = ⊤) :
    A.IsCompactDynamical :=
  A.isCompactDynamical_iff.mpr (by simp [hpos, hneg])

end Empty

section EqualProjections

/-- If the two projections of a strict dynamical compactification agree and the inverse image of
the positive boundary is an effective Cartier divisor, this inverse image is empty. -/
theorem IsStrictDynamical.comap_positive_eq_top (hA : A.IsStrictDynamical) (h : A.fst = A.snd)
    (hpos : (A.positive.comap A.fst).IsEffectiveCartier) : A.positive.comap A.fst = ⊤ := by
  obtain ⟨a, b, -, hab, hle, -⟩ := A.isStrictDynamical_iff.mp hA
  rw [← h] at hle
  by_contra hne
  exact (hpos.pow_right_strictAnti hne hab).not_ge hle

/-- If the two projections of a strict dynamical compactification agree and the inverse image of
the negative boundary is an effective Cartier divisor, this inverse image is empty. -/
theorem IsStrictDynamical.comap_negative_eq_top (hA : A.IsStrictDynamical) (h : A.fst = A.snd)
    (hneg : (A.negative.comap A.fst).IsEffectiveCartier) : A.negative.comap A.fst = ⊤ := by
  have := (A.isStrictDynamical_transpose_iff.mpr hA).comap_positive_eq_top
    (by rw [transpose_fst, transpose_snd, h]) (by rwa [transpose_positive, transpose_fst, ← h])
  rwa [transpose_positive, transpose_fst, ← h] at this

/-- The identity correspondence, with effective Cartier boundaries, is strictly dynamical exactly
when both boundaries are empty. -/
theorem isStrictDynamical_identity_iff {K : Compactification f} {I J : K.Xbar.IdealSheafData}
    {h : (I * J).support.compl = K.j.opensRange} (hI : I.IsEffectiveCartier)
    (hJ : J.IsEffectiveCartier) :
    (identity K I J h).IsStrictDynamical ↔ I = ⊤ ∧ J = ⊤ := by
  refine ⟨fun hA ↦ ⟨?_, ?_⟩, fun hIJ ↦ isStrictDynamical_of_eq_top hIJ.1 hIJ.2⟩
  · simpa using hA.comap_positive_eq_top (by simp) (by simpa using hI)
  · simpa using hA.comap_negative_eq_top (by simp) (by simpa using hJ)

end EqualProjections

section Irreducible

variable [PreirreducibleSpace A.ambient] [Surjective A.fst] [Surjective A.snd]

/-- If the ambient scheme of a compact dynamical compactification is irreducible and both
projections are surjective, the positive boundary is empty or the whole compactified space. -/
theorem IsCompactDynamical.support_positive_eq_bot_or_eq_top (hA : A.IsCompactDynamical) :
    A.positive.support = ⊥ ∨ A.positive.support = ⊤ := by
  have hle := (A.isCompactDynamical_iff.mp hA).1
  rw [support_comap, support_comap] at hle
  refine or_iff_not_imp_left.mpr fun hne ↦ ?_
  obtain ⟨x, hx⟩ : (A.positive.support : Set A.space.Xbar).Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun h ↦ hne (SetLike.coe_injective h)
  obtain ⟨y, rfl⟩ := A.snd.surjective x
  -- The interior of the inverse image under the first projection is nonempty, hence dense.
  have hdense : Dense (A.fst ⁻¹' A.positive.support) :=
    (isOpen_interior.dense ⟨y, hle hx⟩).mono interior_subset
  have hclosed := A.positive.support.isClosed.preimage A.fst.continuous
  refine SetLike.coe_injective (Set.eq_univ_of_forall fun z ↦ ?_)
  obtain ⟨w, rfl⟩ := A.fst.surjective z
  exact (hclosed.closure_eq.symm.trans hdense.closure_eq).ge (Set.mem_univ w)

/-- If the ambient scheme of a compact dynamical compactification is irreducible and both
projections are surjective, the negative boundary is empty or the whole compactified space. -/
theorem IsCompactDynamical.support_negative_eq_bot_or_eq_top (hA : A.IsCompactDynamical) :
    A.negative.support = ⊥ ∨ A.negative.support = ⊤ := by
  have : PreirreducibleSpace A.transpose.ambient := ‹PreirreducibleSpace A.ambient›
  have : Surjective A.transpose.fst := by rwa [transpose_fst]
  have : Surjective A.transpose.snd := by rwa [transpose_snd]
  exact (A.isCompactDynamical_transpose_iff.mpr hA).support_positive_eq_bot_or_eq_top

end Irreducible

end TauCeti.DynamicalCompactification
