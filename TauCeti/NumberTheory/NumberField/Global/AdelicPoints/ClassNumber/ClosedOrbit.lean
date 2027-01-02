/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Stabilizer
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SiegelProperty
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution.ClosedOrbit
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Translate
import TauCeti.Topology.Algebra.Group.FiniteType
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Reduction theory and class number for the stabilizer of a vector with closed orbit

Write `𝔸` for the adeles of `ℚ` and `𝔸_f` for the finite adeles. Let `G` be an affine group over `ℚ`
with a closed immersion into `GLₙ`. Suppose that `G` is the scheme-theoretic stabilizer of a vector
`w` in a representation of `GLₙ` on `ℚᵐ`, and that the orbit of `w` under `GLₙ(ℝ)` is closed. Then
`a G(ℝ) a⁻¹` is stable under transposition for some `a` in `GLₙ(ℝ)`, see
`TauCeti.GeneralLinear.exists_forall_star_mem_map_conj`.

For every such `a` this file proves that `G(𝔸) = G(ℚ) Ω`, where `Ω` is the intersection of `G(𝔸)`
with finitely many translates `c (Σₙ(u, t) a × GLₙ(ℤ̂))`, `c ∈ GLₙ(ℚ)`, of an adelic Siegel domain of
`GLₙ`, for `u ≥ 1 / 2` and `t ≤ 1 / √2`. For every closed subgroup `G` of `GLₙ` the finite
components of the elements of `Ω` lie in a compact set
(`TauCeti.AdelicPoints.isCompact_closure_finiteProjection_image_preimage_adelicDomain`), and if
`t > 0` then `γ Ω` meets `Ω` for only finitely many `γ` in `G(ℚ)`
(`TauCeti.AdelicPoints.finite_setOf_diagonal_smul_preimage_adelicDomain_inter_nonempty`). It follows
that `G(𝔸_f) = G(ℚ) K` for a compact set `K`, and that `G(ℚ)\G(𝔸_f)/U` is finite for every open
subgroup `U`.

Every reductive subgroup `G` of `GLₙ` is such a stabilizer, by a theorem of Borel and
Harish-Chandra; see `TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Reductive`.
This is a hypothesis here, and `G` is not assumed to be reductive.

## Main results

* `TauCeti.AdelicPoints.exists_finite_range_diagonal_mul_preimage_adelicDomain_eq_univ`: the
  equality `G(𝔸) = G(ℚ) Ω`.
* `TauCeti.AdelicPoints.exists_isCompact_range_finiteDiagonal_mul_eq_univ`: the equality
  `G(𝔸_f) = G(ℚ) K`.
* `TauCeti.AdelicPoints.finite_classSet_of_isClosed_orbit`: finiteness of `G(ℚ)\G(𝔸_f)/U`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Theorem 4.5, p. 17, and Theorem 5.1, p. 19. The quotients there are by right
  translations, and the sets are the inverses of those used here.
-/

public section

open IsDedekindDomain Matrix NumberField Set
open TauCeti.PointTopology TauCeti.RealSiegel
open scoped Pointwise

namespace TauCeti.AdelicPoints

open GeneralLinear (matrixHom)

variable {H : Type*} [Semiring H] [HopfAlgebra ℚ H] {e : GeneralLinear.ClosedImmersion ℚ H} {m : ℕ}
  {φ : GeneralLinear.coordinateHopfAlgebra ℚ m →ₐc[ℚ] GeneralLinear.coordinateHopfAlgebra ℚ e.dim}
  {w : Fin m → ℚ}
  -- `G` is the stabilizer of `w`: its points in every `ℚ`-algebra are the matrices that fix `w`.
  (hG : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin e.dim) A),
    g ∈ range (e.onPoints A) ↔
      (matrixHom φ A g : Matrix (Fin m) (Fin m) A) *ᵥ (algebraMap ℚ A ∘ w) = algebraMap ℚ A ∘ w)
  -- The orbit of `w` under `GLₙ(ℝ)` is closed.
  (hw : IsClosed (range fun g ↦
    (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w)))

include hG hw

/-- **Reduction theory for the stabilizer of a vector with closed orbit.** Let `G = Spec H` be an
affine group over `ℚ` with a closed immersion into `GLₙ`. Suppose that `G` is the scheme-theoretic
stabilizer of a vector `w` in a representation of `GLₙ` on `ℚᵐ`, that the orbit of `w` under
`GLₙ(ℝ)` is closed, and that `a G(ℝ) a⁻¹` is stable under transposition for some `a` in `GLₙ(ℝ)`.
For `1 / 2 ≤ u` and `t ≤ 1 / √2` there is a finite subset `C` of `GLₙ(ℚ)` such that
`G(𝔸) = G(ℚ) Ω`, where `Ω` consists of the points of `G(𝔸)` in the union of the sets
`c (Σₙ(u, t) a × GLₙ(ℤ̂))` for `c` in `C`. -/
theorem exists_finite_range_diagonal_mul_preimage_adelicDomain_eq_univ {a : GL (Fin e.dim) ℝ}
    (ha : ∀ g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom,
      star g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom)
    {u t : ℝ} (hu : 1 / 2 ≤ u) (ht : t ≤ (√2)⁻¹) :
    ∃ C : Set (GL (Fin e.dim) ℚ), C.Finite ∧
      ((diagonal ℤ ℚ H).range : Set (AdelicPoints ℤ ℚ H)) *
        e.onPoints (AdeleRing ℤ ℚ) ⁻¹' (⋃ c ∈ C,
          GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) c •
            adelicDomain (MulOpposite.op a • standardDomain e.dim u t)) = univ := by
  -- The group `a G(ℝ) a⁻¹` is the stabilizer of `a • w`.
  have hfix (g : GL (Fin e.dim) ℝ) :
      g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom ↔
        (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ
          (matrixHom φ ℝ a : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w) =
            (matrixHom φ ℝ a : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w) :=
    (matrixHom φ ℝ).mem_map_conj_iff_mulVec_eq
      (fun g ↦ by rw [← SetLike.mem_coe, MonoidHom.coe_range, hG]) a g
  obtain ⟨C, hC, h⟩ := exists_finite_forall_exists_map_mul_mem_smul_adelicDomain hu ht hw
    fun g hg ↦ by
      rw [GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv]
      exact (hfix _).1 (Subgroup.inverseTranspose_mem_of_star_mem ha (inv_mem ((hfix g).2 hg)))
  refine ⟨C, hC, eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨γ, hγ, c, hc, hx⟩ := h _ ((hG _ _).1 ⟨x, rfl⟩)
  obtain ⟨γ, rfl⟩ := (hG ℚ γ).2 (by simpa using hγ)
  refine mem_mul.2 ⟨_, ⟨γ⁻¹, rfl⟩, diagonal ℤ ℚ H γ * x, mem_preimage.2
    (mem_iUnion₂.2 ⟨c, hc, ?_⟩), by simp⟩
  rwa [map_mul, diagonal_def, e.onPoints_mapValue, Algebra.toRingHom_ofId]

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  [Algebra.IsIntegral ℤ R]

/-- **A compact set of representatives for the finite adelic points.** Let `G` be an affine group
over `ℚ` with a closed immersion into `GLₙ`. Suppose that `G` is the stabilizer of a vector with
closed orbit in a representation of `GLₙ`. Then `G(𝔸_f) = G(ℚ) K` for a compact set `K`. The finite
adeles are formed with a ring of integers `R` of `ℚ`, which is `ℤ` or the ring `𝓞 ℚ`. -/
theorem exists_isCompact_range_finiteDiagonal_mul_eq_univ :
    ∃ K : Set (FiniteAdelicPoints R ℚ H), IsCompact K ∧
      ((finiteDiagonal R ℚ H).range : Set (FiniteAdelicPoints R ℚ H)) * K = univ := by
  obtain ⟨a, ha⟩ := GeneralLinear.exists_forall_star_mem_map_conj φ (S := (e.onPoints ℝ).range)
    (fun g ↦ by rw [← SetLike.mem_coe, MonoidHom.coe_range, hG]) hw
  obtain ⟨C, hC, h⟩ := exists_finite_range_diagonal_mul_preimage_adelicDomain_eq_univ hG hw ha
    le_rfl le_rfl
  let E := finiteAdelicPointsExtensionContinuousMulEquiv ℤ ℚ H R
  refine ⟨E '' _, (isCompact_closure_finiteProjection_image_preimage_adelicDomain e hC
    (MulOpposite.op a • standardDomain e.dim (1 / 2) (√2)⁻¹)).image E.continuous,
    eq_univ_of_forall fun z ↦ ?_⟩
  obtain ⟨_, ⟨γ, rfl⟩, y, hy, hγy⟩ := mem_mul.1 (h.ge (mem_univ (finiteEmbed ℤ ℚ H (E.symm z))))
  refine mem_mul.2 ⟨_, ⟨γ, rfl⟩, _,
    mem_image_of_mem _ (subset_closure (mem_image_of_mem _ hy)), ?_⟩
  rw [← finiteAdelicPointsExtensionContinuousMulEquiv_finiteDiagonal (R := ℤ), ← map_mul,
    ← finiteProjection_diagonal, ← map_mul, hγy, finiteProjection_finiteEmbed,
    ContinuousMulEquiv.apply_symm_apply]

variable {R}

/-- **Finiteness of the class number for the stabilizer of a vector with closed orbit.** Let `G` be
an affine group over `ℚ` with a closed immersion into `GLₙ`. Suppose that `G` is the stabilizer of a
vector with closed orbit in a representation of `GLₙ`. Then `G(ℚ)\G(𝔸_f)/U` is finite for every
open subgroup `U` of `G(𝔸_f)`. The finite adeles are formed with a ring of integers `R` of `ℚ`,
which is `ℤ` or the ring `𝓞 ℚ`. -/
theorem finite_classSet_of_isClosed_orbit {U : Subgroup (FiniteAdelicPoints R ℚ H)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R ℚ H))) : Finite (ClassSet U) := by
  obtain ⟨K, hK, h⟩ := exists_isCompact_range_finiteDiagonal_mul_eq_univ hG hw R
  have := QuotientGroup.compactSpace_of_isCompact_subgroup_mul_eq_univ hK h
  exact Subgroup.finite_doubleCoset_of_compactSpace_quotient _ U hU

end TauCeti.AdelicPoints
