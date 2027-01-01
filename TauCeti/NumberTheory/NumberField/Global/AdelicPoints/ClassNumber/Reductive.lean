/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.ClosedOrbit
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.RealOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.GeneralLinear
import Mathlib.Analysis.Complex.Polynomial.Basic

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
subgroup is such a stabilizer. More precisely, this holds for every subgroup which is linearly
reductive, that is, whose representations are completely reducible; over `ℚ` these are the groups
whose geometric identity component is reductive
(`TauCeti.linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent`). So the results
are stated for linearly reductive groups. They apply for instance to orthogonal groups, which are
not connected.

By a theorem of Mostow, a conjugating matrix `a` exists for every reductive subgroup of `GLₙ`. This
is a hypothesis here.

## Main results

* `TauCeti.AdelicPoints.exists_mem_range_onPoints_iff_and_isClosed_range`: a linearly reductive
  subgroup of `GLₙ` over `ℚ` is the stabilizer of a rational vector with closed real orbit.
* `TauCeti.AdelicPoints.exists_finite_adelicDomain_of_isLinearlyReductive`: reduction theory
  for `G(𝔸)`.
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

open GeneralLinear (matrixHom)

universe v

variable {H : Type v} [CommRing H] [HopfAlgebra ℚ H]

/-- **Linearly reductive subgroups are stabilizers of vectors with closed real orbit.** Let `G` be a
linearly reductive group over `ℚ` with a closed immersion into `GLₙ`. There is a rational vector `w`
in a representation of `GLₙ` on some `ℚᵐ` such that the points of `G` in every commutative
`ℚ`-algebra are the matrices that fix `w`, and such that the orbit of `w` under `GLₙ(ℝ)` is
closed. -/
theorem exists_mem_range_onPoints_iff_and_isClosed_range (e : GeneralLinear.ClosedImmersion ℚ H)
    (hH : Coalgebra.IsLinearlyReductive.{0, v, 0} ℚ H) :
    ∃ (m : ℕ) (φ : GeneralLinear.coordinateHopfAlgebra ℚ m →ₐc[ℚ]
        GeneralLinear.coordinateHopfAlgebra ℚ e.dim) (w : Fin m → ℚ),
      (∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin e.dim) A),
        g ∈ range (e.onPoints A) ↔ (matrixHom φ A g : Matrix (Fin m) (Fin m) A) *ᵥ
          (algebraMap ℚ A ∘ w) = algebraMap ℚ A ∘ w) ∧
      IsClosed (range fun g ↦
        (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w)) := by
  obtain ⟨m, φ, w, hker, hcl⟩ := e.exists_ker_coord_eq_stabilizerHopfIdeal_and_isClosed_range hH
  refine ⟨m, φ, w, fun A _ _ g ↦ e.mem_range_onPoints_iff_mulVec_eq φ w hker g,
    GeneralLinear.isClosed_range_matrixHom_mulVec_of_isClosed_range_complex φ ?_⟩
  have hw : Complex.ofReal ∘ (algebraMap ℚ ℝ ∘ w) = algebraMap ℚ ℂ ∘ w := by
    ext
    simp
  rw [hw]
  exact GeneralLinear.isClosed_range_matrixHom_mulVec_of_isAlgClosed φ w hcl ℂ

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
theorem exists_finite_adelicDomain_of_isLinearlyReductive {u t : ℝ} (hu : 1 / 2 ≤ u) (ht₀ : 0 < t)
    (ht : t ≤ (√2)⁻¹) :
    ∃ C : Set (GL (Fin e.dim) ℚ), C.Finite ∧
      letI Ω : Set (AdelicPoints ℤ ℚ H) := e.onPoints (AdeleRing ℤ ℚ) ⁻¹' (⋃ c ∈ C,
        GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) c •
          adelicDomain (MulOpposite.op a • standardDomain e.dim u t))
      ((diagonal ℤ ℚ H).range : Set (AdelicPoints ℤ ℚ H)) * Ω = univ ∧
        {γ : WithConv (H →ₐ[ℚ] ℚ) | (diagonal ℤ ℚ H γ • Ω ∩ Ω).Nonempty}.Finite ∧
        IsCompact (closure (finiteProjection ℤ ℚ H '' Ω)) := by
  obtain ⟨m, φ, w, hG, hw⟩ := exists_mem_range_onPoints_iff_and_isClosed_range e hH
  obtain ⟨C, hC, h⟩ :=
    exists_finite_range_diagonal_mul_preimage_adelicDomain_eq_univ hG hw ha hu ht
  exact ⟨C, hC, h, finite_setOf_diagonal_smul_preimage_adelicDomain_inter_nonempty e hC u ht₀ a,
    isCompact_closure_finiteProjection_image_preimage_adelicDomain e hC _⟩

/-- **A compact set of representatives for the finite adelic points of a reductive group.** Let `G`
be a linearly reductive group over `ℚ` with a closed immersion into `GLₙ`, and suppose that
`a G(ℝ) a⁻¹` is stable under transposition for some `a` in `GLₙ(ℝ)`. Then `G(𝔸_f) = G(ℚ) K` for a
compact set `K`. -/
theorem exists_isCompact_range_finiteDiagonal_mul_eq_univ_of_isLinearlyReductive :
    ∃ K : Set (FiniteAdelicPoints ℤ ℚ H), IsCompact K ∧
      ((finiteDiagonal ℤ ℚ H).range : Set (FiniteAdelicPoints ℤ ℚ H)) * K = univ := by
  obtain ⟨m, φ, w, hG, hw⟩ := exists_mem_range_onPoints_iff_and_isClosed_range e hH
  exact exists_isCompact_range_finiteDiagonal_mul_eq_univ hG hw ha

/-- **Finiteness of the class number of a reductive group over `ℚ`.** Let `G` be a linearly
reductive group over `ℚ` with a closed immersion into `GLₙ`, and suppose that `a G(ℝ) a⁻¹` is stable
under transposition for some `a` in `GLₙ(ℝ)`. Then `G(ℚ)\G(𝔸_f)/U` is finite for every open subgroup
`U` of `G(𝔸_f)`. -/
theorem finite_classSet_of_isLinearlyReductive {U : Subgroup (FiniteAdelicPoints ℤ ℚ H)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints ℤ ℚ H))) : Finite (ClassSet U) := by
  obtain ⟨m, φ, w, hG, hw⟩ := exists_mem_range_onPoints_iff_and_isClosed_range e hH
  exact finite_classSet_of_isClosed_orbit hG hw ha hU

end TauCeti.AdelicPoints
