/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.ClosedOrbit
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.GeneralLinear
import TauCeti.Topology.Algebra.Group.FiniteType
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Reduction theory and class number for reductive subgroups of `GLₙ`

Write `𝔸` for the adeles of `ℚ` and `𝔸_f` for the finite adeles. Let `G` be a reductive group over
`ℚ` with a closed immersion into `GLₙ`, and suppose that `a G(ℝ) a⁻¹` is stable under transposition
for some `a` in `GLₙ(ℝ)`. This file proves that `G(𝔸) = G(ℚ) Ω`, where `Ω` is the intersection of
`G(𝔸)` with finitely many translates `c (Σₙ(u, t) a × GLₙ(ℤ̂))`, `c ∈ GLₙ(ℚ)`, of an adelic Siegel
domain of `GLₙ`, for `u ≥ 1 / 2` and `0 < t ≤ 1 / √2`; that `γ Ω` meets `Ω` for only finitely many
`γ` in `G(ℚ)`; and that the finite components of the elements of `Ω` lie in a compact set. It
follows that `G(𝔸_f) = G(ℚ) K` for a compact set `K`, and that `G(ℚ)\G(𝔸_f)/U` is finite for every
open subgroup `U`.

`TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.ClosedOrbit` proves this for the
stabilizer of a rational vector with closed orbit in a representation of `GLₙ`. Every reductive
subgroup is such a stabilizer, by
`TauCeti.GeneralLinear.ClosedImmersion.exists_mem_range_onPoints_iff_and_isClosed_range`. More
precisely, this holds for every subgroup which is linearly reductive, that is, whose representations
are completely reducible; over `ℚ` these are the groups whose geometric identity component is
reductive (`TauCeti.linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent`). So the
results are stated for linearly reductive groups. They apply for instance to orthogonal groups,
which are not connected.

By a theorem of Mostow, a conjugating matrix `a` exists for every reductive subgroup of `GLₙ`, see
`TauCeti.GeneralLinear.ClosedImmersion.exists_forall_star_mem_map_conj_range_onPoints`. The first
theorem holds for every such `a`. The other two do not mention `a` or the closed immersion.

## Main results

* `exists_finite_range_diagonal_mul_preimage_adelicDomain_eq_univ_of_isLinearlyReductive`,
  in the namespace `TauCeti.AdelicPoints`: reduction theory for `G(𝔸)`.
* `TauCeti.AdelicPoints.exists_isCompact_range_finiteDiagonal_mul_eq_univ_of_isLinearlyReductive`:
  the equality `G(𝔸_f) = G(ℚ) K`.
* `TauCeti.AdelicPoints.finite_classSet_of_isLinearlyReductive`: finiteness of `G(ℚ)\G(𝔸_f)/U`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Theorem 4.5, p. 17, and Theorem 5.1, p. 19. The quotients there are by right
  translations, and the sets are the inverses of those used here.
* A. Borel, Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. 75 (1962),
  485–535, §§2.3 and 3.8.
-/

public section

open IsDedekindDomain Matrix NumberField Set
open TauCeti.PointTopology TauCeti.RealSiegel
open scoped Pointwise

namespace TauCeti.AdelicPoints

universe v

variable {H : Type v} [CommRing H] [HopfAlgebra ℚ H]

section RealForm

variable {e : GeneralLinear.ClosedImmersion ℚ H} {a : GL (Fin e.dim) ℝ}
  (hH : Coalgebra.IsLinearlyReductive.{0, v, 0} ℚ H)
  -- The group `a G(ℝ) a⁻¹` is stable under transposition.
  (ha : ∀ g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom,
    star g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom)

include hH ha

/-- **Reduction theory for reductive subgroups of `GLₙ`.** Let `G` be a linearly reductive group
over `ℚ` with a closed immersion into `GLₙ`, for instance a connected reductive group, and suppose
that `a G(ℝ) a⁻¹` is stable under transposition for some `a` in `GLₙ(ℝ)`. For `1 / 2 ≤ u` and
`0 < t ≤ 1 / √2` there is a finite subset `C` of `GLₙ(ℚ)` such that the set `Ω` of points of `G(𝔸)`
in the union of the sets `c (Σₙ(u, t) a × GLₙ(ℤ̂))`, for `c` in `C`, has the following properties:
`G(𝔸) = G(ℚ) Ω`, the set `γ Ω` meets `Ω` for only finitely many `γ` in `G(ℚ)`, and the finite
components of the elements of `Ω` form a set with compact closure. -/
theorem exists_finite_range_diagonal_mul_preimage_adelicDomain_eq_univ_of_isLinearlyReductive
    {u t : ℝ} (hu : 1 / 2 ≤ u) (ht₀ : 0 < t) (ht : t ≤ (√2)⁻¹) :
    ∃ C : Set (GL (Fin e.dim) ℚ), C.Finite ∧
      letI Ω : Set (AdelicPoints ℤ ℚ H) := e.onPoints (AdeleRing ℤ ℚ) ⁻¹' (⋃ c ∈ C,
        GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) c •
          adelicDomain (MulOpposite.op a • standardDomain e.dim u t))
      ((diagonal ℤ ℚ H).range : Set (AdelicPoints ℤ ℚ H)) * Ω = univ ∧
        {γ : WithConv (H →ₐ[ℚ] ℚ) | (diagonal ℤ ℚ H γ • Ω ∩ Ω).Nonempty}.Finite ∧
        IsCompact (closure (finiteProjection ℤ ℚ H '' Ω)) := by
  obtain ⟨m, φ, w, hG, hw⟩ := e.exists_mem_range_onPoints_iff_and_isClosed_range hH
  obtain ⟨C, hC, h⟩ :=
    exists_finite_range_diagonal_mul_preimage_adelicDomain_eq_univ hG hw ha hu ht
  exact ⟨C, hC, h, finite_setOf_diagonal_smul_preimage_adelicDomain_inter_nonempty e hC u ht₀ a,
    isCompact_closure_finiteProjection_image_preimage_adelicDomain e hC _⟩

end RealForm

/-! ### Compact sets of representatives and the class number -/

section ClassNumber

variable [Algebra.FiniteType ℚ H] (hH : Coalgebra.IsLinearlyReductive.{0, v, 0} ℚ H)
  (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  [Algebra.IsIntegral ℤ R]

include hH

/-- **A compact set of representatives for the finite adelic points of a reductive group.** Let `G`
be a linearly reductive group over `ℚ`, for instance a connected reductive group. Then
`G(𝔸_f) = G(ℚ) K` for a compact set `K`. The finite adeles are formed with a ring of integers `R`
of `ℚ`, which is `ℤ` or the ring `𝓞 ℚ`. -/
theorem exists_isCompact_range_finiteDiagonal_mul_eq_univ_of_isLinearlyReductive :
    ∃ K : Set (FiniteAdelicPoints R ℚ H), IsCompact K ∧
      ((finiteDiagonal R ℚ H).range : Set (FiniteAdelicPoints R ℚ H)) * K = univ := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (GeneralLinear.ClosedImmersion ℚ H))
  obtain ⟨m, φ, w, hG, hw⟩ := e.exists_mem_range_onPoints_iff_and_isClosed_range hH
  obtain ⟨a, ha⟩ := e.exists_forall_star_mem_map_conj_range_onPoints hH
  obtain ⟨K, hK, h⟩ := exists_isCompact_range_finiteDiagonal_mul_eq_univ hG hw ha
  let E := finiteAdelicPointsExtensionContinuousMulEquiv ℤ ℚ H R
  refine ⟨E '' K, hK.image E.continuous, eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨_, ⟨γ, rfl⟩, y, hy, hγy⟩ := mem_mul.1 (h.ge (mem_univ (E.symm x)))
  refine mem_mul.2 ⟨_, ⟨γ, rfl⟩, _, mem_image_of_mem _ hy, ?_⟩
  rw [← finiteAdelicPointsExtensionContinuousMulEquiv_finiteDiagonal (R := ℤ), ← map_mul, hγy,
    ContinuousMulEquiv.apply_symm_apply]

variable {R}

/-- **Finiteness of the class number of a reductive group over `ℚ`.** Let `G` be a linearly
reductive group over `ℚ`, for instance a connected reductive group. Then `G(ℚ)\G(𝔸_f)/U` is finite
for every open subgroup `U` of `G(𝔸_f)`. The finite adeles are formed with a ring of integers `R`
of `ℚ`, which is `ℤ` or the ring `𝓞 ℚ`. -/
theorem finite_classSet_of_isLinearlyReductive {U : Subgroup (FiniteAdelicPoints R ℚ H)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R ℚ H))) : Finite (ClassSet U) := by
  obtain ⟨K, hK, h⟩ := exists_isCompact_range_finiteDiagonal_mul_eq_univ_of_isLinearlyReductive hH R
  have := QuotientGroup.compactSpace_of_isCompact_subgroup_mul_eq_univ hK h
  exact Subgroup.finite_doubleCoset_of_compactSpace_quotient _ U hU

end ClassNumber

end TauCeti.AdelicPoints
