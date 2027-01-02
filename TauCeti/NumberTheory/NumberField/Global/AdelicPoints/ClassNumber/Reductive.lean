/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.ClosedOrbit
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Height
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.GeneralLinear
import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Height
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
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
theorem holds for every such `a`, and the others do not mention `a`.

The file also proves a form of reduction theory with a bound for the height: every point of `G(𝔸)`
can be moved by `G(ℚ)` to a point whose finite component lies in a fixed compact set, without
increasing the height by more than a constant factor.

## Main results

* `exists_finite_range_diagonal_mul_preimage_adelicDomain_eq_univ_of_isLinearlyReductive`,
  in the namespace `TauCeti.AdelicPoints`: reduction theory for `G(𝔸)`.
* `TauCeti.AdelicPoints.exists_isCompact_forall_exists_height_diagonal_mul_le`: reduction theory for
  `G(𝔸)` with a bound for the height.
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

/-! ### Reduction with a bound for the height -/

/-- The real component of the matrix of an adelic point depends only on the infinite component of
the point, and not on the ring of integers. -/
private theorem map_ratRealComponent_onPoints_congr {R R' : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra R ℚ] [IsFractionRing R ℚ] [CommRing R'] [IsDedekindDomain R'] [Algebra R' ℚ]
    [IsFractionRing R' ℚ] (e : GeneralLinear.ClosedImmersion ℚ H) {x : AdelicPoints R ℚ H}
    {y : AdelicPoints R' ℚ H} (h : infiniteProjection R ℚ H x = infiniteProjection R' ℚ H y) :
    GeneralLinearGroup.map AdeleRing.ratRealComponent (e.onPoints (AdeleRing R ℚ) x) =
      GeneralLinearGroup.map AdeleRing.ratRealComponent (e.onPoints (AdeleRing R' ℚ) y) := by
  ext i j
  rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply, e.onPoints_apply,
    e.onPoints_apply, AdeleRing.ratRealComponent_apply, AdeleRing.ratRealComponent_apply,
    ← infiniteProjection_apply_apply, ← infiniteProjection_apply_apply, h]

/-- **Reduction theory for reductive groups over `ℚ`, with a bound for the height.** Let `G` be a
linearly reductive group over `ℚ`, for instance a connected reductive group, with a closed immersion
into `GLₙ`. There are a compact set `S` in `G(𝔸_f)` and a constant `C` such that every `x` in `G(𝔸)`
has a translate `γ x` by some `γ` in `G(ℚ)` with finite component in `S` and height at most `C`
times that of `x`. -/
theorem exists_isCompact_forall_exists_height_diagonal_mul_le
    (e : GeneralLinear.ClosedImmersion ℚ H) (hH : Coalgebra.IsLinearlyReductive.{0, v, 0} ℚ H) :
    ∃ (S : Set (FiniteAdelicPoints (𝓞 ℚ) ℚ H)) (C : ℝ), IsCompact S ∧
      ∀ x : AdelicPoints (𝓞 ℚ) ℚ H, ∃ γ : WithConv (H →ₐ[ℚ] ℚ),
        finiteProjection (𝓞 ℚ) ℚ H (diagonal (𝓞 ℚ) ℚ H γ * x) ∈ S ∧
          height e.coord (diagonal (𝓞 ℚ) ℚ H γ * x) ≤ C * height e.coord x := by
  obtain ⟨a, ha⟩ := e.exists_forall_star_mem_map_conj_range_onPoints hH
  have ht : (0 : ℝ) < (√2)⁻¹ := by positivity
  obtain ⟨F, hF, hΩ, -, hT⟩ :=
    exists_finite_range_diagonal_mul_preimage_adelicDomain_eq_univ_of_isLinearlyReductive hH ha
      le_rfl ht le_rfl
  set T := closure (finiteProjection ℤ ℚ H '' _)
  let E := finiteAdelicPointsExtensionContinuousMulEquiv ℤ ℚ H (𝓞 ℚ)
  have hS : IsCompact (E '' T) := hT.image E.continuous
  obtain ⟨C, -, hC⟩ := exists_forall_dualAugmentedHeight_le_map_mul (1 / 2) ht a hF
    (hS.image (e.isEmbedding_onPoints (FiniteAdeleRing (𝓞 ℚ) ℚ)).continuous)
  refine ⟨E '' T, C, hS, fun x ↦ ?_⟩
  -- Form the finite adeles with `ℤ`, and move the point `y` given by `x` into `Ω`.
  let y : AdelicPoints ℤ ℚ H := (prodContinuousMulEquiv ℤ ℚ H).symm
    (infiniteProjection (𝓞 ℚ) ℚ H x, E.symm (finiteProjection (𝓞 ℚ) ℚ H x))
  obtain ⟨hy₁, hy₂⟩ : infiniteProjection ℤ ℚ H y = infiniteProjection (𝓞 ℚ) ℚ H x ∧
      finiteProjection ℤ ℚ H y = E.symm (finiteProjection (𝓞 ℚ) ℚ H x) := by
    rw [← Prod.mk_inj, ← prodContinuousMulEquiv_apply, ContinuousMulEquiv.apply_symm_apply]
  obtain ⟨_, ⟨δ, rfl⟩, z, hz, hδz⟩ := mem_mul.1 (hΩ.ge (mem_univ y))
  obtain rfl : z = diagonal ℤ ℚ H δ⁻¹ * y := by rw [← hδz, map_inv, inv_mul_cancel_left]
  have hfin : finiteProjection (𝓞 ℚ) ℚ H (diagonal (𝓞 ℚ) ℚ H δ⁻¹ * x) ∈ E '' T := by
    refine ⟨_, subset_closure (mem_image_of_mem _ hz), ?_⟩
    rw [map_mul, map_mul, map_mul, finiteProjection_diagonal, finiteProjection_diagonal,
      finiteAdelicPointsExtensionContinuousMulEquiv_finiteDiagonal, hy₂,
      ContinuousMulEquiv.apply_symm_apply]
  refine ⟨δ⁻¹, hfin, ?_⟩
  have hreal := map_ratRealComponent_onPoints_congr e
    (x := diagonal (𝓞 ℚ) ℚ H δ⁻¹ * x) (y := diagonal ℤ ℚ H δ⁻¹ * y) (by
      rw [map_mul, map_mul, infiniteProjection_diagonal, infiniteProjection_diagonal,
        hy₁])
  obtain ⟨c, hc, hz⟩ := mem_iUnion₂.1 hz
  rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul, ← map_inv,
    map_algebraMap_mul_mem_adelicDomain_iff, ← hreal, map_inv] at hz
  have h := hC (e.onPoints _ (diagonal (𝓞 ℚ) ℚ H δ⁻¹ * x))
    ⟨c, hc, by rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul]; exact hz.1⟩
    (by rw [map_snd_onPoints]; exact mem_image_of_mem _ hfin) (e.onPoints ℚ δ)
  have hx : GeneralLinearGroup.map (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ)) (e.onPoints ℚ δ) *
      e.onPoints _ (diagonal (𝓞 ℚ) ℚ H δ⁻¹ * x) = e.onPoints _ x := by
    rw [← Algebra.toRingHom_ofId, ← e.onPoints_mapValue, ← diagonal_def, ← map_mul, map_inv,
      mul_inv_cancel_left]
  rwa [hx, e.onPoints_eq, e.onPoints_eq, ← height_def, ← height_def] at h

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
