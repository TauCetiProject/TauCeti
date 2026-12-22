/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Endomorphism
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Torsion

/-!
# Galois conjugates of complex multiplications

Let `E` be a complex elliptic Weierstrass curve and `σ` a ring endomorphism of `ℂ`; it need not
be continuous. A period multiplier `α` of `E` acts on `E` by the algebraic endomorphism
`[α] = WeierstrassCurve.periodLatticeEquivHom E α`, the unique one pulling the invariant
differential back to `α` times itself. Carrying the coefficients of `[α]` along `σ` gives an
endomorphism of the conjugate curve `E.map σ` which pulls the invariant differential back to
`σ(α)` times itself. So `σ(α)` is a period multiplier of `E.map σ`, although the period lattice
of `E.map σ` is in general unrelated to that of `E`, and

`[α]^σ = [σ(α)]`

(`WeierstrassCurve.periodLatticeEquivHom_map`).

When `E` is the base change `W⁄ℂ` of a curve `W` over a field `k` with `k → ℂ`, and `σ` fixes
`k`, the conjugate curve is `E` itself. If moreover `σ(α) = α`, the action `P ↦ σ(P)` of `σ` on
the complex points of `E` commutes with `[α]`:

`[α](σ(P)) = σ([α](P))`

(`WeierstrassCurve.pointMap_periodLatticeEquivHom_map`), and in particular the Galois action on
the `n`-torsion `E[n]` commutes with the action of `[α]`
(`WeierstrassCurve.commute_torsionGaloisRepresentation_torsionLinearMap`). For a curve with
complex multiplication by an order `O` of an imaginary quadratic field `K ⊆ ℂ`, defined over a
field `k`, every automorphism of `ℂ` fixing `K` and `k` therefore acts on `E[n]` by an
`O`-linear map. This is the input of the main theorem of complex multiplication on torsion
points: when `E[n]` is free of rank one over `O / n O`, such a map is multiplication by a unit of
`O / n O`.

## Main results

* `WeierstrassCurve.map_mem_leftOrder_periodLattice_map`: the conjugate of a period multiplier
  is a period multiplier of the conjugate curve.
* `WeierstrassCurve.periodLatticeEquivHom_map`: `[α]^σ = [σ(α)]`.
* `WeierstrassCurve.pointMap_periodLatticeEquivHom_map`: Galois equivariance of `[α]` on points
  when `σ` fixes the field of definition and `α`.
* `WeierstrassCurve.commute_torsionGaloisRepresentation_torsionLinearMap`: the same on torsion.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §II.2 (the formula `[α]^σ = [σ(α)]`) and §II.5 (Galois action
  on torsion points).
-/

public noncomputable section

open TauCeti.Isogeny WeierstrassCurve.Affine

namespace WeierstrassCurve

section Conjugate

variable (E : WeierstrassCurve ℂ) [E.IsElliptic] (σ : ℂ →+* ℂ)

/-- The base change along `σ` of the endomorphism `[α]` of a period multiplier `α` acts on
invariant differentials of `E.map σ` by `σ α`. -/
private theorem pullbackDifferential_periodLatticeEquivHom_map_invariantDifferential
    (α : E.periodLattice.leftOrder) :
    ((E.periodLatticeEquivHom α).map σ).pullbackDifferential
        (invariantDifferential (E.map σ).toAffine) =
      σ α • invariantDifferential (E.map σ).toAffine :=
  (E.periodLatticeEquivHom α).map_pullbackDifferential_invariantDifferential_eq_smul σ
    (E.pullbackDifferential_periodLatticeEquivHom_invariantDifferential α)

/-- **Conjugate period multipliers.** If `α` is a period multiplier of a complex elliptic curve
`E`, then `σ α` is a period multiplier of the conjugate curve `E.map σ`, for every ring
endomorphism `σ` of `ℂ`. The period lattices of `E` and `E.map σ` need not be related; the
multiplier is transported through the algebraic endomorphism `[α]`. -/
theorem map_mem_leftOrder_periodLattice_map {α : ℂ} (hα : α ∈ E.periodLattice.leftOrder) :
    σ α ∈ (E.map σ).periodLattice.leftOrder :=
  ((E.map σ).mem_leftOrder_periodLattice_iff (σ α)).mpr
    ⟨(E.periodLatticeEquivHom ⟨α, hα⟩).map σ,
      E.pullbackDifferential_periodLatticeEquivHom_map_invariantDifferential σ ⟨α, hα⟩⟩

/-- **Galois conjugation of complex multiplications**, `[α]^σ = [σ α]`: carrying the coefficients
of the endomorphism of a period multiplier `α` of `E` along a ring endomorphism `σ` of `ℂ` gives
the endomorphism of the period multiplier `σ α` of `E.map σ`. -/
theorem periodLatticeEquivHom_map (α : E.periodLattice.leftOrder) :
    (E.periodLatticeEquivHom α).map σ =
      (E.map σ).periodLatticeEquivHom
        ⟨σ α, E.map_mem_leftOrder_periodLattice_map σ α.property⟩ := by
  apply (E.map σ).endomorphism_ext
  rw [(E.map σ).pullbackDifferential_periodLatticeEquivHom_invariantDifferential]
  exact E.pullbackDifferential_periodLatticeEquivHom_map_invariantDifferential σ α

end Conjugate

/-- Two curves that are equal carry the same endomorphism of a period multiplier. -/
private theorem heq_periodLatticeEquivHom {E₁ E₂ : WeierstrassCurve ℂ} [E₁.IsElliptic]
    [E₂.IsElliptic] (e : E₁ = E₂) {α : E₁.periodLattice.leftOrder}
    {β : E₂.periodLattice.leftOrder} (hαβ : (α : ℂ) = β) :
    HEq (E₁.periodLatticeEquivHom α) (E₂.periodLatticeEquivHom β) := by
  subst e
  rw [Subtype.ext hαβ]

/-- **Galois equivariance of complex multiplications on points.** Let `W` be an elliptic curve
over a field `k` with an algebra structure `k → ℂ`, let `σ` be a ring endomorphism of `ℂ` fixing
`k`, and let `α` be a period multiplier of `W⁄ℂ` with `σ α = α`. Then the endomorphism `[α]` of
`W⁄ℂ` commutes with the action `P ↦ σ(P)` of `σ` on the complex points of `W`. -/
theorem pointMap_periodLatticeEquivHom_map {k : Type*} [Field k] [Algebra k ℂ]
    (W : WeierstrassCurve k) [W.IsElliptic] (σ : ℂ →ₐ[k] ℂ)
    (α : (W⁄ℂ).periodLattice.leftOrder) (hα : σ α = α) (P : (W⁄ℂ).toAffine.Point) :
    ((W⁄ℂ).periodLatticeEquivHom α).pointMap (Point.map σ P) =
      Point.map σ (((W⁄ℂ).periodLatticeEquivHom α).pointMap P) := by
  -- Read `Point.map σ` as the transport along `σ` into `(W⁄ℂ).map σ = W⁄ℂ`, where the base change
  -- of `[α]` is `[σ α] = [α]`.
  rw [Point.map_eq_cast_mapAlong σ P, Point.map_eq_cast_mapAlong σ]
  refine (Hom.pointMap_cast (W.map_baseChange σ) (W.map_baseChange σ)
    (h := ((W⁄ℂ).periodLatticeEquivHom α).map (σ : ℂ →+* ℂ)) ?_ _).trans ?_
  · rw [periodLatticeEquivHom_map]
    exact heq_periodLatticeEquivHom (W.map_baseChange σ) hα
  · rw [Hom.pointMap_map]

/-- **Galois equivariance of complex multiplications on torsion.** Let `W` be an elliptic curve
over a field `k` with `k → ℂ`, let `σ` be an automorphism of `ℂ` fixing `k`, and let `α` be a period
multiplier of `W⁄ℂ` with `σ α = α`. Then the action of `σ` on the `n`-torsion `E[n]` of `W⁄ℂ`
(`WeierstrassCurve.torsionGaloisRepresentation`) commutes with the action of `[α]`. -/
theorem commute_torsionGaloisRepresentation_torsionLinearMap {k : Type*} [Field k]
    [Algebra k ℂ] (W : WeierstrassCurve k) [W.IsElliptic] (n : ℕ) (σ : ℂ ≃ₐ[k] ℂ)
    (α : (W⁄ℂ).periodLattice.leftOrder) (hα : σ α = α) :
    Commute (W.torsionGaloisRepresentation ℂ n σ)
      (((W⁄ℂ).periodLatticeEquivHom α).torsionLinearMap n) :=
  LinearMap.ext fun P ↦ Subtype.ext <| by
    simp only [mul_apply_eq_comp, coe_torsionGaloisRepresentation_apply,
      Hom.torsionLinearMap_apply]
    exact (pointMap_periodLatticeEquivHom_map W σ.toAlgHom α hα P).symm

end WeierstrassCurve
