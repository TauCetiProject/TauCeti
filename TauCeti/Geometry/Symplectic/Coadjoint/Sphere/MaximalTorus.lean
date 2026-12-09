/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere.DoubleCover
public import TauCeti.RepresentationTheory.SU2.Weyl.Basic
import TauCeti.RepresentationTheory.SU2.TorusConjugacy

/-!
# The flag manifold `SU(2) ⧸ T` is the two-sphere

Let `T = {diag(z, z⁻¹)}` be the diagonal maximal torus of `SU(2)` (`TauCeti.SU2.torus`) and
`φ = TauCeti.SU2.toSO3 : SU(2) → SO(3)` the double cover. This file checks, for `SU(2)`, the three
inputs of the topological route to conjugacy into a maximal torus: the torus is its own
centralizer, the flag manifold `SU(2) ⧸ T` has nonzero Euler characteristic, and left translations
of `SU(2) ⧸ T` have fixed points.

* **`SU(2) ⧸ T` is the unit sphere `S² ⊂ ℝ³`.** The map `[g] ↦ φ(g) e₃` is a homeomorphism
  `SU(2) ⧸ T ≃ₜ S²` (`TauCeti.SU2.quotientTorusHomeomorphSphere`), equivariant along `φ`
  (`TauCeti.SU2.quotientTorusHomeomorphSphere_smul`). It is the coadjoint orbit of
  `ν_(e₃) ∘ dφ` read as a sphere (`TauCeti.SU2.coadjointOrbitSphereDiffeomorph`), whose coadjoint
  stabilizer is `T` (`TauCeti.SU2.stabilizer_comp_groupLieAlgebraMap_toSO3_smul_single_two`), so
  `SU(2) ⧸ T` is a coadjoint orbit of `SU(2)`.
* **`χ(SU(2) ⧸ T) = 2 = |W|`.** The flag manifold has finite CW type, and its Euler characteristic
  is that of `S²` (`TauCeti.SU2.eulerChar_quotient_torus`), which is the order of the Weyl group
  `W = N(T) / T` of `SU(2)` (`TauCeti.SU2.eulerChar_quotient_torus_eq_natCard_weylGroup`,
  from `TauCeti.SU2.card_weylGroup`).
* **Every left translation of `SU(2) ⧸ T` has a fixed point.** The coset `[g]` is fixed by left
  translation by `k` exactly when `g⁻¹ k g ∈ T`, so a fixed point is a conjugation of `k` into
  `T`, and every `k` has one (`TauCeti.SU2.exists_smul_eq_self_quotient_torus`, from the torus
  conjugacy `TauCeti.SU2.exists_conj_mem_torus`).

The torus is its own centralizer, `Z_{SU(2)}(T) = T` (`TauCeti.SU2.centralizer_torus`), so the
covering `SU(2) ⧸ T → SU(2) ⧸ Z_{SU(2)}(T)` has one sheet. Since `SU(2)` is path connected, left
translation by `k` is homotopic to the identity, so its Lefschetz number is `χ(SU(2) ⧸ T) = 2 ≠ 0`
and the Lefschetz fixed point theorem predicts a fixed point. Here the fixed point is found
directly, by unitary diagonalisation.

## Main definitions

* `TauCeti.SU2.quotientTorusHomeomorphSphere`: the homeomorphism `[g] ↦ φ(g) e₃` from
  `SU(2) ⧸ T` onto `S²`.

## Main results

* `TauCeti.SU2.quotientTorusHomeomorphSphere_mk`, `TauCeti.SU2.quotientTorusHomeomorphSphere_smul`:
  its values and its equivariance along the double cover.
* `TauCeti.SU2.eulerChar_quotient_torus`: `χ(SU(2) ⧸ T) = 2`.
* `TauCeti.SU2.eulerChar_quotient_torus_eq_natCard_weylGroup`: `χ(SU(2) ⧸ T) = |W|`.
* `TauCeti.SU2.exists_smul_eq_self_quotient_torus`: every left translation of `SU(2) ⧸ T` has a
  fixed point.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* T. Bröcker, T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, Section 1 (conjugacy into a maximal torus by the
  Lefschetz fixed point theorem).
-/

public section

noncomputable section

open Matrix Metric WithLp

namespace TauCeti.SU2

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : ℝ³) 1

/-- The unit vector `e₃` of `ℝ³`, the axis of the rotations in the image of the torus. -/
private def axis : S² :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

private theorem ofLp_axis : ofLp (axis : ℝ³) = Pi.single 2 1 :=
  PiLp.ofLp_single 2 2 1

/-- The coadjoint stabilizer of `ν_(e₃) ∘ dφ` is the maximal torus. -/
private theorem stabilizer_axis_eq_torus :
    Representation.stabilizer
        (Lie.coadjointRepresentation ℝ (Matrix.specialUnitaryGroup.model (Fin 2) ℂ) SU2)
        ((specialOrthogonalThreeDualEquiv ((1 : ℝ) • ofLp (axis : ℝ³))).comp
          (MonoidHom.groupLieAlgebraMap toSO3 (Matrix.specialUnitaryGroup.model (Fin 2) ℂ)
            (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)).toLinearMap) = torus := by
  rw [ofLp_axis]
  exact stabilizer_comp_groupLieAlgebraMap_toSO3_smul_single_two one_ne_zero

/-- The quotients of `SU(2)` by the maximal torus and by the coadjoint stabilizer of
`ν_(e₃) ∘ dφ`, which are equal subgroups, are homeomorphic through the identity on cosets. -/
private def quotientTorusHomeomorphQuotientStabilizer :
    SU2 ⧸ torus ≃ₜ SU2 ⧸ Representation.stabilizer
        (Lie.coadjointRepresentation ℝ (Matrix.specialUnitaryGroup.model (Fin 2) ℂ) SU2)
        ((specialOrthogonalThreeDualEquiv ((1 : ℝ) • ofLp (axis : ℝ³))).comp
          (MonoidHom.groupLieAlgebraMap toSO3 (Matrix.specialUnitaryGroup.model (Fin 2) ℂ)
            (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)).toLinearMap) where
  toEquiv := Subgroup.quotientEquivOfEq stabilizer_axis_eq_torus.symm
  continuous_toFun := continuous_id.quotient_map' fun _ _ h ↦ stabilizer_axis_eq_torus.symm ▸ h
  continuous_invFun := continuous_id.quotient_map' fun _ _ h ↦ stabilizer_axis_eq_torus ▸ h

private theorem quotientTorusHomeomorphQuotientStabilizer_mk (g : SU2) :
    quotientTorusHomeomorphQuotientStabilizer (g : SU2 ⧸ torus) = g :=
  rfl

/-- **The flag manifold of `SU(2)` is the two-sphere**: the homeomorphism `[g] ↦ φ(g) e₃` from
`SU(2) ⧸ T` onto the unit sphere `S²` of `ℝ³`, where `φ = TauCeti.SU2.toSO3` is the double cover
`SU(2) → SO(3)` and `T` the diagonal maximal torus. It is the coadjoint orbit of `ν_(e₃) ∘ dφ`
read as a sphere (`TauCeti.SU2.coadjointOrbitSphereDiffeomorph`), whose coadjoint stabilizer is
`T`. -/
def quotientTorusHomeomorphSphere : SU2 ⧸ torus ≃ₜ S² :=
  quotientTorusHomeomorphQuotientStabilizer.trans
    (coadjointOrbitSphereDiffeomorph one_ne_zero axis).toHomeomorph

/-- The homeomorphism `SU(2) ⧸ T ≃ₜ S²` sends the coset of `g` to the rotated point `φ(g) • e₃`. -/
private theorem quotientTorusHomeomorphSphere_mk_eq_smul (g : SU2) :
    quotientTorusHomeomorphSphere (g : SU2 ⧸ torus) = toSO3 g • axis := by
  -- Rewriting with the equation lemma of `quotientTorusHomeomorphSphere` times out on the large
  -- stabilizer type in its middle, so the composite is unfolded by `change` instead.
  change (coadjointOrbitSphereDiffeomorph one_ne_zero axis).toHomeomorph
    (quotientTorusHomeomorphQuotientStabilizer g) = _
  rw [quotientTorusHomeomorphQuotientStabilizer_mk, Diffeomorph.coe_toHomeomorph,
    coadjointOrbitSphereDiffeomorph_mk]

/-- The homeomorphism `SU(2) ⧸ T ≃ₜ S²` sends the coset of `g` to the point `φ(g) e₃` of the
sphere. -/
@[simp]
theorem quotientTorusHomeomorphSphere_mk (g : SU2) :
    (quotientTorusHomeomorphSphere (g : SU2 ⧸ torus) : ℝ³) =
      toLp 2 ((toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1) := by
  rw [quotientTorusHomeomorphSphere_mk_eq_smul, coe_specialUnitaryGroup_smul_unitSphere,
    ofLp_axis]

/-- **The homeomorphism `SU(2) ⧸ T ≃ₜ S²` is equivariant along the double cover**: it sends the
left translate `k • y` to the rotated point `φ(k) • Φ y`. -/
theorem quotientTorusHomeomorphSphere_smul (k : SU2) (y : SU2 ⧸ torus) :
    quotientTorusHomeomorphSphere (k • y) = toSO3 k • quotientTorusHomeomorphSphere y := by
  induction y using QuotientGroup.induction_on with | H g =>
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, quotientTorusHomeomorphSphere_mk_eq_smul,
    quotientTorusHomeomorphSphere_mk_eq_smul, map_mul, mul_smul]

/-- The flag manifold `SU(2) ⧸ T` has finite CW type, being homeomorphic to `S²`. -/
instance : FiniteCWType (SU2 ⧸ torus) :=
  quotientTorusHomeomorphSphere.finiteCWType

/-- **The Euler characteristic of the flag manifold of `SU(2)` is `2`**, that of the two-sphere
`SU(2) ⧸ T ≃ₜ S²`. -/
theorem eulerChar_quotient_torus : eulerChar (SU2 ⧸ torus) = 2 := by
  rw [quotientTorusHomeomorphSphere.eulerChar_eq,
    eulerChar_sphere (n := 2) (by rw [finrank_euclideanSpace_fin])]
  norm_num

/-- **`χ(SU(2) ⧸ T) = |W|`**: the Euler characteristic `2` of the flag manifold of `SU(2)` is the
order of its Weyl group `W = N(T) / T`. In particular it is not zero. -/
theorem eulerChar_quotient_torus_eq_natCard_weylGroup :
    eulerChar (SU2 ⧸ torus) = Nat.card weylGroup := by
  rw [eulerChar_quotient_torus, card_weylGroup, Nat.cast_ofNat]

/-- **Every left translation of `SU(2) ⧸ T` has a fixed point**: for every `k ∈ SU(2)` there is a
coset `[g]` with `k [g] = [g]`, that is, with `g⁻¹ k g ∈ T`. This is the torus conjugacy
`TauCeti.SU2.exists_conj_mem_torus` read on the flag manifold. -/
theorem exists_smul_eq_self_quotient_torus (k : SU2) : ∃ y : SU2 ⧸ torus, k • y = y := by
  obtain ⟨u, hu⟩ := exists_conj_mem_torus k
  refine ⟨(u⁻¹ : SU2), ?_⟩
  rwa [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq, inv_inv, ← mul_assoc]

end TauCeti.SU2
