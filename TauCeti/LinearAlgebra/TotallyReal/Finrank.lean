/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.Algebra.Module.LinearMap.Basic
public import TauCeti.LinearAlgebra.TotallyReal.Basic

/-!
# The dimension of a totally real subspace

A totally real subspace `L` for a linear endomorphism `J` is disjoint from its `J`-image, and a
maximal totally real subspace is complementary to it (`TauCeti.LinearAlgebra.TotallyReal.Basic`).
When `J` is injective on `L`, `L` and `J(L)` have the same dimension, so these two conditions
become dimension statements: a totally real subspace has at most half the dimension of the
ambient space, and a maximal totally real subspace has *exactly* half
(`TauCeti.IsTotallyReal.isMaximalTotallyReal_iff_two_mul_finrank_eq`).

This is the linear-algebra half of the statement that the totally real tori `T_α`, `T_β` in the
symmetric product `Sym^g(Σ)` of a Heegaard surface are `g`-dimensional in the `2g`-dimensional
`Sym^g(Σ)` (Ozsváth--Szabó, [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), Section 2);
the corresponding half-dimensionality of Lagrangian subspaces is the same count. Nothing here
needs a symplectic form or an almost complex structure: only injectivity of `J` on `L` is used,
which is automatic when `J² = -1`.

## Main declarations

* `TauCeti.IsTotallyReal.two_mul_finrank_le`: a totally real subspace satisfies
  `2 * finrank R L ≤ finrank R E`.
* `TauCeti.IsMaximalTotallyReal.two_mul_finrank_eq`: a maximal totally real subspace satisfies
  `2 * finrank R L = finrank R E`, hence `TauCeti.IsMaximalTotallyReal.finrank_eq_half` and
  `TauCeti.IsMaximalTotallyReal.even_finrank`.
* `TauCeti.IsTotallyReal.isMaximalTotallyReal_iff_two_mul_finrank_eq`: a totally real subspace is
  maximal totally real exactly when it has half the ambient dimension.
* `TauCeti.isMaximalTotallyReal_span_singleton`: if `J² = -1`, every line of a two-dimensional
  space over an ordered field is maximal totally real.
-/

public section

namespace TauCeti

open Module

variable {R E : Type*}

section DivisionRing

variable [DivisionRing R] [AddCommGroup E] [Module R E] [FiniteDimensional R E]
variable {J : E →ₗ[R] E} {L : Submodule R E}

namespace IsTotallyReal

/-- A totally real subspace has at most half the dimension of the ambient space. -/
theorem two_mul_finrank_le (hL : IsTotallyReal J L) (hJ : Function.Injective (J.domRestrict L)) :
    2 * finrank R L ≤ finrank R E := by
  have h := Submodule.finrank_add_finrank_le_of_disjoint hL.disjoint
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hJ] at h
  omega

/-- A totally real subspace of exactly half the ambient dimension is maximal totally real: the
dimension count forces the sum `L ⊔ J(L)` to be everything. -/
theorem isMaximalTotallyReal (hL : IsTotallyReal J L) (hJ : Function.Injective (J.domRestrict L))
    (hdim : 2 * finrank R L = finrank R E) : IsMaximalTotallyReal J L := by
  rw [isMaximalTotallyReal_iff]
  refine (Submodule.isCompl_iff_disjoint L (L.map J) ?_).2 hL.disjoint
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hJ]
  omega

end IsTotallyReal

namespace IsMaximalTotallyReal

omit [FiniteDimensional R E] in
/-- A maximal totally real subspace has exactly half the dimension of the ambient space. (An
infinite-dimensional space has both dimensions `0`, since `L` and `J L` span it.) -/
theorem two_mul_finrank_eq (hL : IsMaximalTotallyReal J L)
    (hJ : Function.Injective (J.domRestrict L)) :
    2 * finrank R L = finrank R E := by
  by_cases hE : Module.Finite R E
  · have h : finrank R L + finrank R (L.map J) = finrank R E :=
      Submodule.finrank_add_eq_of_isCompl hL.isCompl
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hJ] at h
    omega
  · have hL0 : finrank R L = 0 := by
      by_contra hne
      have : Module.Finite R L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hne)
      have : Module.Finite R (L ⊔ L.map J : Submodule R E) := inferInstance
      rw [hL.isCompl.sup_eq_top] at this
      exact hE (Module.Finite.equiv (Submodule.topEquiv (R := R) (M := E)))
    rw [Module.finrank_of_not_finite hE, hL0]

omit [FiniteDimensional R E] in
/-- The ambient space of a maximal totally real subspace is even-dimensional. -/
theorem even_finrank (hL : IsMaximalTotallyReal J L) (hJ : Function.Injective (J.domRestrict L)) :
    Even (finrank R E) := by
  rw [← hL.two_mul_finrank_eq hJ]
  exact even_two_mul _

omit [FiniteDimensional R E] in
/-- A maximal totally real subspace is half-dimensional. -/
theorem finrank_eq_half (hL : IsMaximalTotallyReal J L)
    (hJ : Function.Injective (J.domRestrict L)) :
    finrank R L = finrank R E / 2 := by
  have h := hL.two_mul_finrank_eq hJ
  omega

omit [FiniteDimensional R E] in
/-- A map from a space of half the ambient dimension onto a maximal totally real subspace is
injective. -/
theorem injective_of_two_mul_finrank_eq {F : Type*} [AddCommGroup F] [Module R F]
    [FiniteDimensional R F] {A : F →ₗ[R] E} (hL : IsMaximalTotallyReal J (LinearMap.range A))
    (hJ : Function.Injective (J.domRestrict (LinearMap.range A)))
    (hdim : 2 * finrank R F = finrank R E) : Function.Injective A := by
  have h := hL.two_mul_finrank_eq hJ
  have hA := A.finrank_range_add_finrank_ker
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.mp (by omega)

end IsMaximalTotallyReal

/-- A totally real subspace is maximal totally real exactly when it is half-dimensional. -/
theorem IsTotallyReal.isMaximalTotallyReal_iff_two_mul_finrank_eq (hL : IsTotallyReal J L)
    (hJ : Function.Injective (J.domRestrict L)) :
    IsMaximalTotallyReal J L ↔ 2 * finrank R L = finrank R E :=
  ⟨fun h => h.two_mul_finrank_eq hJ, fun h => hL.isMaximalTotallyReal hJ h⟩

end DivisionRing

section OrderedField

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup E] [Module R E]
  {J : E →ₗ[R] E}

/-- Over an ordered field, if `J² = -1`, every line is totally real for `J`: no multiple of a
nonzero vector `v` is `J v`, since `J` has no eigenvalue. -/
theorem isTotallyReal_span_singleton (hJ : J.comp J = -LinearMap.id) (v : E) :
    IsTotallyReal J (R ∙ v) := by
  rw [isTotallyReal_iff, Submodule.map_span, Set.image_singleton,
    Submodule.disjoint_span_singleton]
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  have hJJ : J (J v) = -v := congrArg (fun f : E →ₗ[R] E ↦ f v) hJ
  have hv : (c * c + 1) • v = 0 := by
    rw [add_smul, one_smul, mul_smul, hc, ← map_smul, hc, hJJ, neg_add_cancel]
  have hv' : v = 0 := (smul_eq_zero.1 hv).resolve_left (by nlinarith [sq_nonneg c])
  rw [← hc, hv', smul_zero]

/-- Over an ordered field, in a two-dimensional space every line is maximal totally real for `J`
with `J² = -1`. -/
theorem isMaximalTotallyReal_span_singleton (hJ : J.comp J = -LinearMap.id)
    (hE : finrank R E = 2) {v : E} (hv : v ≠ 0) :
    IsMaximalTotallyReal J (R ∙ v) := by
  have := Module.finite_of_finrank_pos (by omega : 0 < finrank R E)
  refine (isTotallyReal_span_singleton hJ v).isMaximalTotallyReal
    ((LinearMap.injective_of_comp_eq_neg_id hJ).comp Subtype.val_injective) ?_
  rw [finrank_span_singleton hv, hE]

end OrderedField

end TauCeti
