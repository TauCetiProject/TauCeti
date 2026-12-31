/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Stabilizer
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SiegelProperty
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Group.FiniteType
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Reduction theory and class number for the stabilizer of a vector with closed orbit

Write `𝔸` for the adeles of `ℚ` and `𝔸_f` for the finite adeles. Let `G` be an affine group over `ℚ`
with a closed immersion into `GLₙ`. Suppose that

* `G` is the scheme-theoretic stabilizer of a vector `w` in a representation of `GLₙ` on `ℚᵐ`, and
  the orbit of `w` under `GLₙ(ℝ)` is closed;
* `a G(ℝ) a⁻¹` is stable under transposition for some `a` in `GLₙ(ℝ)`.

This file proves that `G(𝔸) = G(ℚ) Ω`, where `Ω` is the intersection of `G(𝔸)` with finitely many
translates `c (Σₙ(u, t) a × GLₙ(ℤ̂))`, `c ∈ GLₙ(ℚ)`, of an adelic Siegel domain of `GLₙ`. The finite
components of the elements of `Ω` lie in a compact set, and if `t > 0` then `γ Ω` meets `Ω` for only
finitely many `γ` in `G(ℚ)`; these two statements hold for every closed subgroup `G` of `GLₙ`. It
follows that `G(𝔸_f) = G(ℚ) K` for a compact set `K`, and that `G(ℚ)\G(𝔸_f)/U` is finite for every
open subgroup `U`.

By theorems of Borel and Harish-Chandra and of Mostow, every reductive subgroup `G` of `GLₙ`
satisfies the two conditions. They are hypotheses here, and `G` is not assumed to be reductive.

## Main results

* `TauCeti.AdelicPoints.exists_finite_range_diagonal_mul_preimage_adelicDomain_eq_univ`: the
  equality `G(𝔸) = G(ℚ) Ω`.
* `TauCeti.AdelicPoints.isCompact_closure_finiteProjection_image_preimage_adelicDomain`: the finite
  components of the elements of `Ω` form a set with compact closure.
* `TauCeti.AdelicPoints.finite_setOf_diagonal_smul_preimage_adelicDomain_inter_nonempty`: finiteness
  of the set of `γ` in `G(ℚ)` for which `γ Ω` meets `Ω`.
* `TauCeti.AdelicPoints.exists_isCompact_range_finiteDiagonal_mul_eq_univ`: the equality
  `G(𝔸_f) = G(ℚ) K`.
* `TauCeti.AdelicPoints.finite_classSet_of_isClosed_orbit`: finiteness of `G(ℚ)\G(𝔸_f)/U`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Theorem 4.5, p. 17, and Theorem 5.1, p. 19. The quotients there are by right
  translations, and the sets are the inverses of those used here.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField Set
open TauCeti.PointTopology TauCeti.RealSiegel
open scoped Pointwise

namespace TauCeti.AdelicPoints

open GeneralLinear (matrixHom)

variable {H : Type*} [CommRing H] [HopfAlgebra ℚ H] (e : GeneralLinear.ClosedImmersion ℚ H)

/-- **The finite projection of an adelic Siegel domain is relatively compact.** Let `G = Spec H` be
an affine group over `ℚ` with a closed immersion into `GLₙ`, let `𝔖` be a set in `GLₙ(ℝ)`, and let
`C` be a finite subset of `GLₙ(ℚ)`. The finite components of the points of `G(𝔸)` that lie in the
union of the sets `c (𝔖 × GLₙ(ℤ̂))`, for `c` in `C`, form a set with compact closure. -/
theorem isCompact_closure_finiteProjection_image_preimage_adelicDomain
    {C : Set (GL (Fin e.dim) ℚ)} (hC : C.Finite) (𝔖 : Set (GL (Fin e.dim) ℝ)) :
    IsCompact (closure (finiteProjection ℤ ℚ H '' (e.onPoints (AdeleRing ℤ ℚ) ⁻¹'
      ⋃ c ∈ C, GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) c • adelicDomain 𝔖))) := by
  have := (e.isEmbedding_onPoints (FiniteAdeleRing ℤ ℚ)).t2Space
  refine IsCompact.closure_of_subset ((e.isClosedEmbedding_onPoints
    (FiniteAdeleRing ℤ ℚ)).isCompact_preimage (hC.isCompact_biUnion fun c _ ↦
      (isCompact_range_integralGL (R := ℤ) ℚ (Fin e.dim)).smul
        (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) c))) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, y, hy, hyx⟩ := mem_iUnion₂.1 hx
  refine mem_iUnion₂.2 ⟨c, hc, _, (mem_adelicDomain_iff.1 hy).2, ?_⟩
  rw [← map_snd_onPoints, ← hyx]
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, map_mul, ← GeneralLinearGroup.map_comp_apply,
    ← GeneralLinearGroup.map_comp, Subsingleton.elim (RingHom.comp _ _)
      (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))]

/-- **The Siegel property for the part of `G(𝔸)` in an adelic Siegel domain.** Let `G = Spec H` be
an affine group over `ℚ` with a closed immersion into `GLₙ`, let `C` be a finite subset of
`GLₙ(ℚ)`, and let `Ω` consist of the points of `G(𝔸)` in the union of the sets
`c (Σₙ(u, t) a × GLₙ(ℤ̂))` for `c` in `C`, with `0 < t`. Then `γ Ω` meets `Ω` for only finitely many
`γ` in `G(ℚ)`. -/
theorem finite_setOf_diagonal_smul_preimage_adelicDomain_inter_nonempty
    {C : Set (GL (Fin e.dim) ℚ)} (hC : C.Finite) (u : ℝ) {t : ℝ} (ht : 0 < t)
    (a : GL (Fin e.dim) ℝ) :
    {γ : WithConv (H →ₐ[ℚ] ℚ) | (diagonal ℤ ℚ H γ • (e.onPoints (AdeleRing ℤ ℚ) ⁻¹' ⋃ c ∈ C,
        GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) c •
          adelicDomain (MulOpposite.op a • standardDomain e.dim u t)) ∩
      e.onPoints (AdeleRing ℤ ℚ) ⁻¹' ⋃ c ∈ C,
        GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) c •
          adelicDomain (MulOpposite.op a • standardDomain e.dim u t)).Nonempty}.Finite := by
  refine finite_setOf_diagonal_smul_inter_nonempty e
    (isCompact_closure_finiteProjection_image_preimage_adelicDomain e hC _)
    (fun x hx ↦ subset_closure (mem_image_of_mem _ hx)) hC u ht a fun x hx ↦ ?_
  obtain ⟨c, hc, y, hy, hyx⟩ := mem_iUnion₂.1 hx
  obtain ⟨⟨s, hs, hsy⟩, -⟩ := mem_adelicDomain_iff.1 hy
  refine ⟨c, hc, s, hs, ?_⟩
  dsimp only at hyx hsy ⊢
  rw [← hyx, smul_eq_mul, smul_eq_mul, map_mul, ← hsy, op_smul_eq_mul, mul_assoc,
    mul_inv_cancel_right, ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
    Subsingleton.elim (RingHom.comp _ _) (Rat.castHom ℝ)]

section ClosedOrbit

variable {e} {m : ℕ}
  {φ : GeneralLinear.coordinateHopfAlgebra ℚ m →ₐc[ℚ] GeneralLinear.coordinateHopfAlgebra ℚ e.dim}
  {w : Fin m → ℚ} {a : GL (Fin e.dim) ℝ}
  -- `G` is the stabilizer of `w`: its points in every `ℚ`-algebra are the matrices that fix `w`.
  (hG : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin e.dim) A),
    g ∈ (e.onPoints A).range ↔
      (matrixHom φ A g : Matrix (Fin m) (Fin m) A) *ᵥ (algebraMap ℚ A ∘ w) = algebraMap ℚ A ∘ w)
  -- The orbit of `w` under `GLₙ(ℝ)` is closed.
  (hw : IsClosed (range fun g ↦
    (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w)))
  -- The group `a G(ℝ) a⁻¹` is stable under transposition.
  (ha : ∀ g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom,
    star g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom)

include hG hw ha

/-- **Reduction theory for the stabilizer of a vector with closed orbit.** Let `G = Spec H` be an
affine group over `ℚ` with a closed immersion into `GLₙ`. Suppose that `G` is the scheme-theoretic
stabilizer of a vector `w` in a representation of `GLₙ` on `ℚᵐ`, that the orbit of `w` under
`GLₙ(ℝ)` is closed, and that `a G(ℝ) a⁻¹` is stable under transposition for some `a` in `GLₙ(ℝ)`.
For `1 / 2 ≤ u` and `t ≤ 1 / √2` there is a finite subset `C` of `GLₙ(ℚ)` such that
`G(𝔸) = G(ℚ) Ω`, where `Ω` consists of the points of `G(𝔸)` in the union of the sets
`c (Σₙ(u, t) a × GLₙ(ℤ̂))` for `c` in `C`. -/
theorem exists_finite_range_diagonal_mul_preimage_adelicDomain_eq_univ {u t : ℝ} (hu : 1 / 2 ≤ u)
    (ht : t ≤ (√2)⁻¹) :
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
            (matrixHom φ ℝ a : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w) := by
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, hG, map_mul, map_mul, map_inv,
      Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact ⟨fun h ↦ by
        rw [← GeneralLinearGroup.mulVec_inv_mulVec (matrixHom φ ℝ a) (_ *ᵥ _), h],
      fun h ↦ by rw [h, GeneralLinearGroup.inv_mulVec_mulVec]⟩
  obtain ⟨C, hC, h⟩ := exists_finite_forall_exists_map_mul_mem_smul_adelicDomain hu ht hw
    fun g hg ↦ by
      rw [GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv]
      exact (hfix _).1 (Subgroup.inverseTranspose_mem_of_star_mem ha (inv_mem ((hfix g).2 hg)))
  refine ⟨C, hC, eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨γ, hγ, c, hc, hx⟩ := h _ ((hG _ _).1 ⟨x, rfl⟩)
  obtain ⟨γ, rfl⟩ := (hG ℚ γ).2 (by simpa using hγ)
  refine mem_mul.2 ⟨_, ⟨γ⁻¹, rfl⟩, diagonal ℤ ℚ H γ * x, mem_iUnion₂.2 ⟨c, hc, ?_⟩, by simp⟩
  rw [map_mul, diagonal_def, e.onPoints_mapValue]
  exact hx

/-- **A compact set of representatives for the finite adelic points.** Let `G` be an affine group
over `ℚ` with a closed immersion into `GLₙ`. Suppose that `G` is the stabilizer of a vector with
closed orbit in a representation of `GLₙ`, and that `a G(ℝ) a⁻¹` is stable under transposition for
some `a` in `GLₙ(ℝ)`. Then `G(𝔸_f) = G(ℚ) K` for a compact set `K`. -/
theorem exists_isCompact_range_finiteDiagonal_mul_eq_univ :
    ∃ K : Set (FiniteAdelicPoints ℤ ℚ H), IsCompact K ∧
      ((finiteDiagonal ℤ ℚ H).range : Set (FiniteAdelicPoints ℤ ℚ H)) * K = univ := by
  obtain ⟨C, hC, h⟩ := exists_finite_range_diagonal_mul_preimage_adelicDomain_eq_univ hG hw ha
    le_rfl le_rfl
  refine ⟨_, isCompact_closure_finiteProjection_image_preimage_adelicDomain e hC
    (MulOpposite.op a • standardDomain e.dim (1 / 2) (√2)⁻¹), eq_univ_of_forall fun z ↦ ?_⟩
  obtain ⟨_, ⟨γ, rfl⟩, y, hy, hγy⟩ := mem_mul.1 (h.ge (mem_univ (finiteEmbed ℤ ℚ H z)))
  refine mem_mul.2 ⟨_, ⟨γ, rfl⟩, _, subset_closure (mem_image_of_mem _ hy), ?_⟩
  rw [← finiteProjection_diagonal, ← map_mul, hγy, finiteProjection_finiteEmbed]

/-- **Finiteness of the class number for the stabilizer of a vector with closed orbit.** Let `G` be
an affine group over `ℚ` with a closed immersion into `GLₙ`. Suppose that `G` is the stabilizer of a
vector with closed orbit in a representation of `GLₙ`, and that `a G(ℝ) a⁻¹` is stable under
transposition for some `a` in `GLₙ(ℝ)`. Then `G(ℚ)\G(𝔸_f)/U` is finite for every open subgroup `U`
of `G(𝔸_f)`. -/
theorem finite_classSet_of_isClosed_orbit {U : Subgroup (FiniteAdelicPoints ℤ ℚ H)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints ℤ ℚ H))) : Finite (ClassSet U) := by
  obtain ⟨K, hK, h⟩ := exists_isCompact_range_finiteDiagonal_mul_eq_univ hG hw ha
  have : CompactSpace (FiniteAdelicPoints ℤ ℚ H ⧸ (finiteDiagonal ℤ ℚ H).range) :=
    QuotientGroup.compactSpace_of_isCompact_mul_eq_univ hK.inv <| by
      simpa only [_root_.mul_inv_rev, inv_coe_set, inv_univ] using congrArg (·⁻¹) h
  exact Subgroup.finite_doubleCoset_of_compactSpace_quotient _ U hU

end ClosedOrbit

end TauCeti.AdelicPoints
