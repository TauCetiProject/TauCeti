/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.RepresentationTheory.InvariantForm

/-!
# Momentum maps with values in the Lie algebra

A momentum map takes values in the dual `𝔤*` of a Lie algebra. A nondegenerate bilinear form `B`
on a finite-dimensional `𝔤` identifies `𝔤` with `𝔤*` by `B♭ : X ↦ B X`
(`LinearMap.BilinForm.toDual`), and through it a map `μ : M → 𝔤*` becomes the map

`μ_B = B♭⁻¹ ∘ μ : M → 𝔤`, characterized by `B (μ_B x) = μ x`

(`TauCeti.lieAlgebraMomentMap`, `TauCeti.apply_lieAlgebraMomentMap`,
`TauCeti.lieAlgebraMomentMap_eq_iff`). Conversely a map
`Φ : M → 𝔤` is `μ_B` for `μ = B♭ ∘ Φ`, the map `x ↦ B (Φ x)`. Scaling `B` by `c ≠ 0` scales
`μ_B` by `c⁻¹`, so `μ_B` depends on `B` and not only on its line.

When `𝔤` is the Lie algebra of a Lie group `G` and `B` is invariant under the adjoint
representation `Ad`, the identification `B♭` intertwines `Ad` with the coadjoint representation
`Ad*` (`TauCeti.Representation.IsInvariantForm.toDual_symm_dual_apply`). So `μ_B` is equivariant
for `Ad` exactly where `μ` is equivariant for `Ad*`: for `g ∈ G` and `x ∈ M`,
`μ_B (g • x) = Ad_g (μ_B x)` holds exactly when `μ (g • x) = Ad*_g (μ x)`
(`TauCeti.lieAlgebraMomentMap_smul_eq_adjointRepresentation_iff`). For a coadjoint-equivariant
momentum map (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), `μ_B` is therefore
`Ad`-equivariant.

Such a form exists in two classical cases. On a compact Lie group an `Ad`-invariant inner product
is obtained by averaging (`TauCeti.Lie.exists_bilinForm_isInvariantForm_adjointRepresentation`);
this covers tori, on which the Killing form vanishes. On a finite-dimensional semisimple Lie
algebra over a field of characteristic zero the Killing form is nondegenerate (Cartan's criterion)
and invariant under every automorphism. For the rotation group `SO(3)` acting on
`T*ℝ³`, the dot product read through the hat map `u ↦ (v ↦ u ⨯₃ v)` is invariant, and `μ_B` is
the angular momentum `q ⨯₃ p`
(`TauCeti.CotangentBundle.lieAlgebraMomentMap_momentMap_specialOrthogonalGroup`).

## Main definitions

* `TauCeti.lieAlgebraMomentMap B hB μ`: the map `μ_B = B♭⁻¹ ∘ μ : M → 𝔤`.

## Main results

* `TauCeti.apply_lieAlgebraMomentMap`: `B (μ_B x) = μ x`.
* `TauCeti.lieAlgebraMomentMap_eq_iff`: `μ_B x = X` exactly when `μ x = B X`.
* `TauCeti.lieAlgebraMomentMap_smul_eq_adjointRepresentation_iff`: for an `Ad`-invariant `B`,
  `μ_B (g • x) = Ad_g (μ_B x)` exactly when `μ (g • x) = Ad*_g (μ x)`.

## References

* V. Guillemin, S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984, Section 26.
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Chapter 14 (coadjoint orbits).
-/

public section

noncomputable section

namespace TauCeti

section Field

variable {K M 𝔤 : Type*} [Field K] [AddCommGroup 𝔤] [Module K 𝔤] [FiniteDimensional K 𝔤]

variable (B : LinearMap.BilinForm K 𝔤) (hB : B.Nondegenerate) in
/-- The **momentum map with values in the Lie algebra** `μ_B = B♭⁻¹ ∘ μ : M → 𝔤` of a map
`μ : M → 𝔤*`, through a nondegenerate bilinear form `B` on `𝔤`: `μ_B x` is the element `X` of
`𝔤` with `B X = μ x` (`TauCeti.lieAlgebraMomentMap_eq_iff`). -/
def lieAlgebraMomentMap (μ : M → Module.Dual K 𝔤) (x : M) : 𝔤 :=
  (B.toDual hB).symm (μ x)

variable {B : LinearMap.BilinForm K 𝔤} {hB : B.Nondegenerate}

theorem lieAlgebraMomentMap_apply (μ : M → Module.Dual K 𝔤) (x : M) :
    lieAlgebraMomentMap B hB μ x = (B.toDual hB).symm (μ x) :=
  (rfl)

/-- **The covector of `μ_B x` is `μ x`**: `B (μ_B x) = μ x`. -/
@[simp]
theorem apply_lieAlgebraMomentMap (μ : M → Module.Dual K 𝔤) (x : M) :
    B (lieAlgebraMomentMap B hB μ x) = μ x :=
  LinearMap.ext fun Y ↦ by
    rw [lieAlgebraMomentMap_apply, LinearMap.BilinForm.apply_toDual_symm_apply]

/-- **The value of `μ_B` is the element whose covector is the value of `μ`**: `μ_B x = X` exactly
when `μ x = B X`. -/
theorem lieAlgebraMomentMap_eq_iff {μ : M → Module.Dual K 𝔤} {x : M} {X : 𝔤} :
    lieAlgebraMomentMap B hB μ x = X ↔ μ x = B X := by
  refine ⟨fun h ↦ by rw [← h, apply_lieAlgebraMomentMap], fun h ↦ ?_⟩
  rw [lieAlgebraMomentMap_apply, h, LinearEquiv.symm_apply_eq]
  exact LinearMap.ext fun Y ↦ (LinearMap.BilinForm.toDual_def hB).symm

end Field

section Group

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
  {M : Type*} [MulAction G M] {B : LinearMap.BilinForm 𝕜 (GroupLieAlgebra I G)}
  {hB : B.Nondegenerate} {μ : M → Module.Dual 𝕜 (GroupLieAlgebra I G)}

/-- **Equivariance through an invariant form.** For a nondegenerate form `B` invariant under the
adjoint representation, `μ_B (g • x) = Ad_g (μ_B x)` holds exactly when
`μ (g • x) = Ad*_g (μ x)`: the identification `B♭` intertwines `Ad` with the coadjoint
representation `Ad*`. -/
theorem lieAlgebraMomentMap_smul_eq_adjointRepresentation_iff
    (hBG : Representation.IsInvariantForm (Lie.adjointRepresentation 𝕜 I G) B) {g : G} {x : M} :
    lieAlgebraMomentMap B hB μ (g • x) =
        Lie.adjointRepresentation 𝕜 I G g (lieAlgebraMomentMap B hB μ x) ↔
      μ (g • x) = Lie.coadjointRepresentation 𝕜 I G g (μ x) := by
  rw [lieAlgebraMomentMap_apply, lieAlgebraMomentMap_apply,
    ← hBG.toDual_symm_dual_apply hB, ← Lie.coadjointRepresentation_def,
    (B.toDual hB).symm.injective.eq_iff]

end Group

end TauCeti
